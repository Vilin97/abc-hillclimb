"""Check both intake formats without contacting GitHub or starting a judge."""
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock, patch

import intake
import verify_lean
from linked_submission import Snapshot


class ProofIntake(unittest.TestCase):
    def prepare(self, environment, payload, digest=None):
        link = "https://github.com/owner/repo/tree/" + "a" * 40 + "/entry"
        issue = {"body": link, "number": 123, "user": {"login": "contributor"}}
        manifest = {"kind": "upper", "environment": environment,
                    "bound": {"height": 3, "seed": "92"},
                    "proof_sha256": digest or hashlib.sha256(payload).hexdigest()}
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "output"
            with (patch.dict(os.environ, RUNNER_TEMP=tmp, GITHUB_OUTPUT=str(out)),
                  patch.object(intake, "gh", return_value=json.dumps(issue)),
                  patch.object(intake, "verdict", return_value="accepted"),
                  patch.object(Snapshot, "raw", side_effect=[json.dumps(manifest).encode(), payload]) as raw):
                intake.prepare("owner/test", 123)
            outputs = dict(line.split("=", 1) for line in out.read_text().splitlines())
            saved = {p.name: p.read_bytes() for p in Path(tmp).iterdir() if p != out}
            self.assertEqual(outputs["needs_lean"], "true" if saved else "false")
            return raw.call_args.args, saved, json.loads(outputs["candidate"])

    def test_selects_fixed_file_and_preserves_bytes(self):
        for env, name in [("project11-export", "proof.ndjson"), ("mathlib", "Submission.lean"),
                          ("openai-effective-abc", "Submission.lean")]:
            with self.subTest(environment=env):
                payload = b"example\r\n"
                request, saved, candidate = self.prepare(env, payload)
                self.assertEqual(request, (name, 950_000))
                self.assertEqual(saved, {name: payload})
                self.assertEqual(candidate["environment"], env)
                self.assertNotIn("rejection", candidate)

    def test_wrong_digest(self):
        _, saved, candidate = self.prepare("project11-export", b"changed", "0" * 64)
        self.assertFalse(saved)
        self.assertIn("proof_sha256", candidate["rejection"])

    def test_only_pinned_manifests(self):
        manifest = {"kind": "upper", "environment": "project11-export", "bound": "123"}
        body = "```json\n" + json.dumps(manifest) + "\n```"
        issue = {"body": body, "number": 1, "user": {"login": "contributor"}}
        candidate, content = intake.parse_issue(issue, "owner/test")
        self.assertIsNone(content)
        self.assertIn("commit-pinned", candidate["rejection"])

    def test_isolated_export_check(self):
        # Inspect the input mount before check() removes its temporary files.
        def reject(bindings, command, timeout):
            root = {mount: path for path, mount in bindings}["/input"]
            self.assertEqual((root / "solution.ndjson").read_bytes(), b"base\nsuffix\n")
            self.assertEqual((root / "target.ndjson").read_bytes(), b"local target")
            self.assertEqual(command[-4:], ["--verified", "--compare", "target.ndjson", "solution.ndjson"])
            return False

        def run(argv, *, cwd, stdout=None, **kwargs):
            if stdout is not None:
                self.assertEqual(argv[1:], ["Challenge", "--", "hillclimb_upper"])
                self.assertIn("axiom hillclimb_upper : Hillclimb.IsUpperBound (Hillclimb.tower 3 91)",
                              (cwd / "Challenge.lean").read_text())
                stdout.write(b"local target")

        with tempfile.TemporaryDirectory() as tmp, patch("verify_lean.subprocess.run", side_effect=run):
            root = Path(tmp)
            (root / "base.ndjson").write_bytes(b"base\n")
            (root / "proof.ndjson").write_bytes(b"suffix\n")
            (root / "con-leche").touch()
            sandbox = Mock()
            sandbox.run.side_effect = reject
            ok = verify_lean.check({"height": 3, "seed": "91"}, root / "proof.ndjson", sandbox,
                                   root / "lean", root / "con-leche", [], 900, project11=root)
            sandbox.run.assert_called_once()
            self.assertFalse(ok)


if __name__ == "__main__":
    unittest.main()
