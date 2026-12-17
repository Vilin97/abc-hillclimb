"""Compare an isolated submission against a trusted Lean statement."""

import argparse
import io
from pathlib import Path
from threading import Timer
import os
import re
import shutil
import subprocess
import tarfile
import tempfile
import uuid

from board import Bound

CHECKOUT = Path(__file__).resolve().parents[1]
MAX_OUTPUT = 128 * 2**20
NAMES = {"Solution.olean", "Solution.olean.private", "Solution.olean.server"}
APT_IMAGE = "ubuntu:24.04"


def require_regular(path):
    return not path.is_symlink() and path.is_file()


class Sandbox:
    def __init__(self, runtime):
        self.runtime = runtime

    def run(self, bindings, command, *, tar_target=None, timeout=240):
        name = "hillclimb-" + uuid.uuid4().hex
        if self.runtime == "docker":
            argv = ["docker", "run", "--rm", "--name", name, "--network", "none",
                    "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
                    "--pids-limit", "128", "--memory", "8g", "--cpus", "4",
                    "--read-only", "--user", f"{os.getuid()}:{os.getgid()}",
                    "--tmpfs", "/tmp:rw,nosuid,nodev,noexec,size=256m", "--workdir", "/input"]
            for source, dest in bindings:
                argv += ["--mount", f"type=bind,src={source},dst={dest},readonly"]
            argv += [APT_IMAGE]
        else:
            argv = ["bwrap", "--unshare-all", "--die-with-parent", "--new-session", "--clearenv",
                    "--cap-drop", "ALL", "--ro-bind", "/usr", "/usr",
                    "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp", "--chdir", "/input"]
            for path in ("/lib", "/lib64", "/bin", "/sbin"):
                if Path(path).exists():
                    argv += ["--ro-bind", path, path]
            for source, dest in bindings:
                argv += ["--ro-bind", str(source), dest]
        timed_out = False
        proc = subprocess.Popen(argv + command, stdout=subprocess.PIPE if tar_target else None,
                                stderr=subprocess.DEVNULL if tar_target else None)
        def stop():
            nonlocal timed_out
            timed_out = True
            proc.kill()

        timer = Timer(timeout, stop)
        timer.start()
        try:
            if tar_target:
                with proc.stdout:
                    archive = proc.stdout.read(MAX_OUTPUT + 1)
                if len(archive) > MAX_OUTPUT:
                    return False
            code = proc.wait()
            if timed_out:
                raise RuntimeError("Sandbox exceeded the time limit")
            if code == 31:
                return False
            if code != 0:
                raise RuntimeError(f"Sandbox setup or checker failed with status {code}")
            if tar_target:
                return recover_modules(archive, tar_target)
            return True
        finally:
            timer.cancel()
            if proc.poll() is None:
                proc.kill()
                proc.wait()
            if self.runtime == "docker":
                subprocess.run(["docker", "rm", "-f", name], stdout=subprocess.DEVNULL,
                               stderr=subprocess.DEVNULL, check=False)


def recover_modules(data, target):
    try:
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as archive:
            used = set()
            for member in archive:
                if member.name not in NAMES or member.name in used or not member.isfile():
                    return False
                payload = archive.extractfile(member)
                (target / member.name).write_bytes(payload.read())
                used.add(member.name)
            return "Solution.olean" in used
    except (tarfile.TarError, OSError, OverflowError):
        return False


def check(candidate, source, sandbox, lean, comparator, search_paths, compare_timeout,
          project11=None):
    value = Bound.parse(candidate)
    bound = f"Hillclimb.tower {value.height} {value.seed}" if value.height else str(value.seed)
    statement = f"hillclimb_upper : Hillclimb.IsUpperBound ({bound})"
    print(f"Checking {statement}", flush=True)
    with tempfile.TemporaryDirectory(prefix="abc-upper-") as tmp:
        root = Path(tmp).resolve()
        trusted, challenge, incoming, compiled = [
            root / name for name in ("trusted", "challenge", "incoming", "compiled")
        ]
        for path in (trusted, challenge, incoming, compiled):
            path.mkdir()
        (trusted / "Hillclimb.lean").write_bytes((CHECKOUT / "lean/Hillclimb.lean").read_bytes())
        # The challenge always comes from the repository definition and validated bound.
        goal = f"axiom {statement}" if project11 else f"theorem {statement} := by sorry"
        (challenge / "Challenge.lean").write_text(f"import Hillclimb\n\n{goal}\n")
        env = os.environ | {"LEAN_PATH": ":".join(str(p) for p in [trusted, *search_paths])}
        for directory, module in ((trusted, "Hillclimb"), (challenge, "Challenge")):
            subprocess.run([str(lean), "-o", f"{module}.olean", f"{module}.lean"],
                           cwd=directory, env=env, check=True, timeout=120)
        if not require_regular(comparator):
            raise RuntimeError("Trusted comparator binary is missing")
        if project11:
            # Export only the trusted challenge. The submitted suffix is data for the
            # isolated checker, never an input to Lean or the runner's import path.
            with (incoming / "target.ndjson").open("wb") as target:
                subprocess.run([str(project11 / "lean4export"), "Challenge", "--", "hillclimb_upper"],
                               cwd=challenge, env=env | {"LEAN_PATH": f"{challenge}:{env['LEAN_PATH']}"},
                               stdout=target, check=True, timeout=120)
            with (incoming / "solution.ndjson").open("wb") as solution:
                for path in (project11 / "base.ndjson", source):
                    with path.open("rb") as part:
                        shutil.copyfileobj(part, solution, 1024 * 1024)
            return compare(sandbox, [(incoming, "/input"), (comparator.parent, "/judge")],
                           ["--verified", "--compare", "target.ndjson", "solution.ndjson"],
                           compare_timeout)

        (incoming / "Solution.lean").write_bytes(source.read_bytes())
        toolchain = lean.resolve().parents[1]
        search_paths = [p for p in search_paths if p != toolchain / "lib/lean"]
        cache = [(p, f"/deps/{i}") for i, p in enumerate(search_paths)]
        lean_path = ":".join(["/trusted", *(dest for _, dest in cache)])
        compile_source = ("export LEAN_PATH=\"$1\"; "
                          "/lean/bin/lean -o /tmp/Solution.olean Solution.lean >/dev/null 2>&1 || exit 31; "
                          "cd /tmp && exec tar -cf - Solution.olean*")
        common = [*cache, (toolchain, "/lean"), (trusted, "/trusted")]
        if not sandbox.run([*common, (incoming, "/input")],
                           ["/bin/sh", "-ec", compile_source, "sh", lean_path],
                           tar_target=compiled):
            return False
        # A separate sandbox receives only the validated names of generated modules.
        # Unknown or forged declarations still must pass the independent kernel.
        bindings = [*common, (compiled, "/solution"), (challenge, "/input"),
                    (comparator.parent, "/judge")]
        base_path = lean_path + ":/lean/lib/lean"
        return compare(sandbox, bindings, ["--olean", f"--trusted-search-path=/input:{base_path}",
                       f"--search-path=/solution:{base_path}", "--compare", "Challenge", "Solution"],
                       compare_timeout)


def compare(sandbox, bindings, arguments, timeout):
    # Invalid proofs produce nonzero from the checker. Reserve 31 for that
    # outcome and leave the runner infrastructure status distinguishable.
    wrapped = '/judge/con-leche "$@" || { case "$?" in 1|2) exit 31;; *) exit 3;; esac; }'
    return sandbox.run(bindings, ["/bin/sh", "-ec", wrapped, "sh", "--jobs=4", *arguments],
                       timeout=timeout)


def arguments():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--comparator", type=Path, required=True)
    parser.add_argument("--runtime", choices=("bwrap", "docker"), default="docker")
    parser.add_argument("--lean-path", required=True)
    parser.add_argument("--bound", required=True)
    parser.add_argument("--compare-timeout", type=int, default=240)
    parser.add_argument("--project11", type=Path, help="Prepared Project 11 export directory")
    parser.add_argument("source", type=Path)
    return parser.parse_args()


if __name__ == "__main__":
    import json

    args = arguments()
    paths = [Path(p).resolve() for p in args.lean_path.split(":") if p and Path(p).is_dir()]
    result = check(json.loads(args.bound), args.source, Sandbox(args.runtime), args.lean.resolve(),
                   args.comparator.resolve(), paths, args.compare_timeout,
                   args.project11.resolve() if args.project11 else None)
    print("Verified" if result else "Proof rejected")
    raise SystemExit(0 if result else 31)
