"""Validate an issue snapshot and publish a verified record on a GitHub runner."""

import base64
import binascii
import hashlib
import json
from datetime import datetime, timezone
from math import gcd, isqrt, prod
from pathlib import Path
import os
import re
import subprocess
import sys
import time

from board import Bound, compare, standings, ROOT
from linked_submission import BadLink, Snapshot, issue_snapshot

DIGITS = 1000
TRIAL_LIMIT = 50_000
ALLOWED_LOGIN = re.compile(r"[a-zA-Z0-9][a-zA-Z0-9-]{0,38}")


class Invalid(ValueError):
    pass


def need(condition, message):
    if not condition:
        raise Invalid(message)


def number(value):
    need(isinstance(value, str) and re.fullmatch(rf"[1-9][0-9]{{0,{DIGITS - 1}}}", value),
         f"Use positive decimal strings with at most {DIGITS} digits.")
    return int(value)


def factors_of(n):
    factors = []
    for p in range(2, min(TRIAL_LIMIT, isqrt(n)) + 1):
        if p * p > n:
            break
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            factors.append((p, e))
    if n > 1:
        need(n <= TRIAL_LIMIT ** 2 or isqrt(n) <= TRIAL_LIMIT,
             "Supply the complete factorization of each term and Lucas witnesses for large primes.")
        factors.append((n, 1))
    return factors


def is_small_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def split_factors(rows, target):
    need(isinstance(rows, list) and len(rows) <= target.bit_length(), "Invalid factor list.")
    result, used = [], set()
    for row in rows:
        need(isinstance(row, list) and len(row) == 2, "Use [prime, exponent] pairs.")
        p, e = number(row[0]), row[1]
        need(2 <= p <= target and type(e) is int and 0 < e <= target.bit_length() and p not in used,
             "Factor bases and exponents must be in range, with distinct bases.")
        need((p.bit_length() - 1) * e < target.bit_length(), "A listed power is too large.")
        power = p ** e
        need(target % power == 0, "A listed power does not divide the claimed product.")
        target //= power
        used.add(p)
        result.append((p, e))
    need(target == 1, "The factorization is incomplete.")
    return sorted(result)


def prime(p, witnesses, verified):
    if p in verified:
        return
    if p <= TRIAL_LIMIT ** 2:
        need(is_small_prime(p), "A claimed prime is composite.")
    else:
        cert = witnesses.get(str(p))
        need(isinstance(cert, dict), "A large prime is missing its Lucas certificate.")
        f = split_factors(cert.get("factors"), p - 1)
        w = number(cert.get("witness"))
        need(w < p and pow(w, p - 1, p) == 1, "Invalid Lucas witness.")
        for q, _ in f:
            prime(q, witnesses, verified)
            need(gcd(pow(w, (p - 1) // q, p) - 1, p) == 1, "Invalid Lucas witness order.")
    verified.add(p)


def lower(payload):
    a, b, c = (number(payload.get(k)) for k in "abc")
    need(a + b == c, "a + b does not equal c.")
    need(gcd(a, b) == 1, "a and b must be coprime.")
    provided = payload.get("factorizations")
    witnesses = payload.get("primality", {})
    need(isinstance(witnesses, dict), "Use an object for primality witnesses.")
    if provided is None:
        factors = [factors_of(n) for n in (a, b, c)]
    else:
        need(isinstance(provided, list) and len(provided) == 3,
             "Provide the three factorizations in a, b, c order.")
        factors = [split_factors(f, n) for f, n in zip(provided, (a, b, c))]
    distinct = {p for factors_of_term in factors for p, _ in factors_of_term}
    verified = set()
    for p in distinct:
        prime(p, witnesses, verified)
    radical = prod(distinct)
    need(c * c >= radical ** 3, "The triple does not reach quality 1.5.")
    record = {"triple": [str(a), str(b), str(c)], "radical": str(radical),
              "factorizations": [[(str(p), e) for p, e in fs] for fs in factors],
              "primality": {str(p): witnesses[str(p)] for p in sorted(verified)
                            if p > TRIAL_LIMIT ** 2}}
    return str(c), record


def block(text, language):
    matches = re.findall(rf"(?m)^`{{3}}{language}[ \t]*\r?\n([\s\S]*?)^\x60{{3}}[ \t]*\r?$", text)
    need(len(matches) == 1, f"Include one fenced {language} block.")
    return matches[0]


def parse_issue(issue, repository):
    body = issue.get("body") or ""
    login = issue["user"]["login"]
    need(ALLOWED_LOGIN.fullmatch(login), "The submission needs a GitHub user account.")
    author = f"@{login}"
    issue_number = issue["number"]
    digest = hashlib.sha256(body.encode()).hexdigest()
    entry = {"issue": issue_number, "credit": author,
             "evidence": f"https://github.com/{repository}/issues/{issue_number}",
             "body_sha256": digest}
    try:
        snapshot = issue_snapshot(body)
        if snapshot is not None:
            payload, digest = snapshot.manifest()
            entry |= {"submission_url": snapshot.manifest_url(), "manifest_sha256": digest}
        else:
            need(issue_number <= 4 or repository != "Vilin97/abc-hillclimb",
                 "Include a public GitHub submission folder or manifest link pinned to a full commit SHA.")
            payload = json.loads(block(body, "json"))
        need(isinstance(payload, dict), "Submit a JSON object.")
        side = payload.get("kind")
        if side == "lower":
            value, evidence = lower(payload)
            return entry | {"side": side, "value": value, "certificate": evidence}, None
        if side == "upper":
            value = payload.get("bound")
            if isinstance(value, dict):
                h = value.get("height")
                need(type(h) is int and 0 <= h <= 64, "Tower height must be 0 through 64.")
                number(value.get("seed"))
                value = {"height": h, "seed": value["seed"]}
            else:
                number(value)
            environment = payload.get("environment", "mathlib")
            need(environment in ("mathlib", "openai-effective-abc", "project11-export"),
                 "Use the mathlib, openai-effective-abc or project11-export proof environment.")
            need(environment != "project11-export" or snapshot is not None,
                 "Project 11 requires a commit-pinned manifest and proof.ndjson.")
            candidate = entry | {"side": side, "value": value, "environment": environment}
            if snapshot is not None:
                digest = payload.get("proof_sha256")
                need(isinstance(digest, str) and re.fullmatch("[0-9a-f]{64}", digest),
                     "Include the lowercase SHA256 of the proof file in the manifest.")
                return candidate | {"proof_sha256": digest}, None
            if "source" in payload:
                ref = payload["source"]
                need(isinstance(ref, dict) and set(ref) == {"commit", "sha256"},
                     "Use a source object containing commit and sha256.")
                need(isinstance(ref["commit"], str) and re.fullmatch("[0-9a-f]{40}", ref["commit"]),
                     "Pin the proof file to a full Git commit.")
                need(isinstance(ref["sha256"], str) and re.fullmatch("[0-9a-f]{64}", ref["sha256"]),
                     "Supply the proof file's lowercase SHA256.")
                return candidate | {"source": ref}, None
            source = block(body, "lean")
            need(len(source.encode()) <= 60_000, "Inline Lean source must fit in 60 KB.")
            return candidate, source
        raise Invalid("Use kind lower or upper.")
    except (Invalid, BadLink, json.JSONDecodeError, RecursionError) as error:
        return entry | {"rejection": str(error) if isinstance(error, (Invalid, BadLink))
                        else "Invalid JSON or certificate nesting."}, None


def gh(*args):
    return subprocess.check_output(["gh", *args], text=True)


def git(*args):
    return subprocess.run(["git", *args], check=True, cwd=ROOT,
                          stdout=subprocess.DEVNULL)


def verdict(candidate, ledger):
    if any(r.get("issue") == candidate["issue"] for r in ledger["records"]):
        return "already accepted"
    if "rejection" in candidate:
        return candidate["rejection"]
    _, _, current = standings(ledger)
    side, value = candidate["side"], Bound.parse(candidate["value"])
    order = compare(value, current[side])
    if side == "lower" and order != 1:
        return "The proposed c does not exceed the current lower bound."
    if side == "upper" and order != -1:
        return "The proposed upper bound does not improve the current upper bound."
    if (side == "lower" and compare(value, current["upper"]) > 0
            or side == "upper" and compare(value, current["lower"]) < 0):
        return "The claim conflicts with the opposite certified bound. A maintainer must investigate."
    return "accepted"


def read_source(repository, ref):
    # Resolve only one content-addressed file in this repository. The issue
    # cannot supply an arbitrary URL, filename, command or mutable ref.
    path = f"proofs/{ref['sha256']}.lean"
    try:
        raw = gh("api", "--method", "GET", f"repos/{repository}/contents/{path}",
                 "-f", f"ref={ref['commit']}")
        row = json.loads(raw)
        need(row.get("type") == "file" and row.get("path") == path
             and row.get("encoding") == "base64"
             and type(row.get("size")) is int and 0 < row["size"] <= 950_000,
             "The pinned source must be a .lean file of at most 950 KB.")
        body = base64.b64decode("".join(row["content"].splitlines()), validate=True)
        need(len(body) == row["size"] and hashlib.sha256(body).hexdigest() == ref["sha256"],
             "The pinned source digest does not match.")
        return body.decode("utf-8")
    except (subprocess.CalledProcessError, KeyError, UnicodeDecodeError, binascii.Error) as error:
        raise Invalid("Could not read the pinned proof file in this repository.") from error


def prepare(repository, n):
    issue = json.loads(gh("api", f"repos/{repository}/issues/{n}"))
    candidate, proof = parse_issue(issue, repository)
    decision = verdict(candidate, json.loads((ROOT / "history.json").read_text()))
    if decision != "accepted":
        candidate["rejection"] = decision
        proof = None
    if decision == "accepted" and "proof_sha256" in candidate:
        try:
            snapshot = Snapshot.from_url(candidate["submission_url"])
            proof = snapshot.proof(candidate["proof_sha256"],
                                   export=candidate["environment"] == "project11-export")
        except BadLink as error:
            candidate["rejection"] = str(error)
    if decision == "accepted" and "source" in candidate:
        try:
            proof = read_source(repository, candidate["source"])
        except Invalid as error:
            candidate["rejection"] = str(error)
    if proof is not None:
        # This path belongs to the runner. Neither its name nor its directory comes from the issue.
        name = "proof.ndjson" if candidate["environment"] == "project11-export" else "Submission.lean"
        Path(os.environ["RUNNER_TEMP"], name).write_bytes(proof.encode("utf-8"))
    with open(os.environ["GITHUB_OUTPUT"], "a") as f:
        f.write("candidate=" + json.dumps(candidate, ensure_ascii=True, separators=(",", ":")) + "\n")
        f.write(f"needs_lean={str(proof is not None).lower()}\n")


def current_revision(repository, number, digest):
    issue = json.loads(gh("api", f"repos/{repository}/issues/{number}"))
    return hashlib.sha256((issue.get("body") or "").encode()).hexdigest() == digest


def publish(repository, candidate, lean_result):
    n = candidate["issue"]
    if candidate.get("side") == "upper" and "rejection" not in candidate and lean_result != "passed":
        if lean_result != "rejected":
            if not current_revision(repository, n, candidate["body_sha256"]):
                print("Superseded by an edited issue. The edit has its own run.")
                return
            run_url = f"https://github.com/{repository}/actions/runs/{os.environ['GITHUB_RUN_ID']}"
            comment(repository, n, candidate["body_sha256"],
                    f"The [Lean checker run]({run_url}) did not finish. The issue is open for retry.")
            raise SystemExit("Lean checker did not finish")
        candidate["rejection"] = "Lean did not validate a proof of the submitted bound. See the Actions run."
    for retry in range(8):
        git("fetch", "origin", "main")
        # This reset runs only in the disposable runner checkout.
        git("reset", "--hard", "origin/main")
        ledger = json.loads((ROOT / "history.json").read_text())
        result = verdict(candidate, ledger)
        if result == "already accepted":
            accepted = next(row for row in ledger["records"] if row.get("issue") == n)
            comment(repository, n, accepted["body_sha256"], accepted_text(accepted))
            close_issue(repository, n, "completed")
            return
        if not current_revision(repository, n, candidate["body_sha256"]):
            print("Superseded by an edited issue. The edit has its own run.")
            return
        if result != "accepted":
            comment(repository, n, candidate["body_sha256"], f"**Not accepted.** {result}")
            close_issue(repository, n, "not_planned")
            return
        when = max(ledger["as_of"], datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
        candidate["time"] = when
        ledger["as_of"] = when
        ledger["records"].append(candidate)
        (ROOT / "history.json").write_text(json.dumps(ledger, indent=2) + "\n")
        subprocess.run([sys.executable, str(ROOT / "scripts/board.py")], check=True, cwd=ROOT)
        git("add", "--", "history.json", "README.md", "bounds.svg")
        git("commit", "-m", f"Accept {candidate['side']} bound from issue #{n}")
        attempt = subprocess.run(["git", "push", "origin", "HEAD:main"], cwd=ROOT)
        if attempt.returncode == 0:
            comment(repository, n, candidate["body_sha256"], accepted_text(candidate))
            close_issue(repository, n, "completed")
            return
        time.sleep(min(2 ** retry, 15))
    raise SystemExit("Could not publish after eight attempts")


def close_issue(repository, number, reason):
    gh("api", "--method", "PATCH", f"repos/{repository}/issues/{number}",
       "-f", "state=closed", "-f", f"state_reason={reason}")


def accepted_text(row):
    return f"**Accepted.** The new {row['side']} bound is `{Bound.parse(row['value']).label()}`."


def comment(repository, n, digest, message):
    endpoint = f"repos/{repository}/issues/{n}/comments"
    marker = "<!-- abc-hillclimb:" + hashlib.sha256(f"{digest}:{message}".encode()).hexdigest() + " -->"
    pages = json.loads(gh("api", endpoint, "--paginate", "--slurp"))
    if not any(marker in c["body"] and c["user"]["login"] == "github-actions[bot]"
               for page in pages for c in page):
        gh("api", "--method", "POST", endpoint, "-f", f"body={message}\n\n{marker}")


if __name__ == "__main__":
    repository = os.environ["GITHUB_REPOSITORY"]
    if sys.argv[1] == "prepare":
        prepare(repository, int(os.environ["ISSUE_NUMBER"]))
    elif sys.argv[1] == "publish":
        publish(repository, json.loads(os.environ["CANDIDATE"]), os.environ["LEAN_RESULT"])
    else:
        raise SystemExit("Use prepare or publish")
