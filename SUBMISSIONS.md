# Submission formats

Open an issue with a link to a **public GitHub folder or submission.json**
at a full 40-character commit SHA. For example, replace the uppercase
placeholders in `https://github.com/OWNER/REPO/tree/FULL_COMMIT_SHA/FOLDER`.
To obtain a permanent link from GitHub, open the file and press **y** before
copying the URL. Use a new commit and edit the issue to make a correction.

The issue contains the link. The checker fetches only `submission.json`
and, for an upper bound, the sibling `Submission.lean` or [Project 11 proof
extension](#project-11-exports). The submitter's build files and dependencies
are ignored. The verifier records the source
commit and content digests. The bot replies and closes checked issues.
The approach follows [LeanEval's pinned source snapshot workflow](https://lean-lang.org/eval/submit/).

## Lower bound

Save the following shape as `submission.json` in your public snapshot.

```json
{
  "kind": "lower",
  "a": "27988912741646175895027712",
  "b": "187591496752050873621328125",
  "c": "215580409493697049516355837"
}
```

The checker uses exact integer arithmetic. It verifies positivity, the sum,
coprimality and the threshold `c² ≥ rad(abc)³`. The value of `c` must strictly
exceed the current accepted lower bound.

If trial division through 50,000 cannot complete the factorizations, supply
`factorizations` as three lists of `["prime", exponent]` pairs in a, b, c
order. For a prime above 2,500,000,000, include `primality` records keyed by
decimal prime. Each record supplies the complete `factors` of `p − 1` in the
same format and a decimal-string `witness` of order `p − 1` modulo `p`.
Repeat recursively for any large primes in those factorizations.
The published ledger retains the verified factorization and certificate.
Inputs allow up to 1,000 decimal digits per integer field.

## Upper bound

Put `{"kind":"upper","bound":"123456789"}` in `submission.json` for an explicit integer. Use `{"kind":"upper","bound":{"height":4,"seed":"9600003"}}`
for a power tower. The arguments are height first and seed second.
Include the lowercase `proof_sha256` in either case. For source submissions use
`sha256sum Submission.lean`. For [Project 11 exports](#project-11-exports) use
`sha256sum proof.ndjson`.

In `Submission.lean`, import `Hillclimb` and prove the following
theorem for the exact bound you submitted. Replace the proof placeholder
with a complete Lean proof.

```lean
import Hillclimb

theorem hillclimb_upper :
    Hillclimb.IsUpperBound (Hillclimb.tower 4 9600003) := by
  -- Supply the proof here.
  sorry
```

The statement is defined in [Hillclimb.lean](lean/Hillclimb.lean). It covers
**all** coprime positive triples at the 1.5 quality threshold. A proof that
only excludes a finite interval does not qualify for the upper leaderboard.
Standard upper submissions use Lean 4.36.0, the pinned Mathlib revision, and
standard Lean axioms. The hosted checker supports the import closures of
`Mathlib.Data.Nat.Squarefree` and `Mathlib.Tactic`.

The checker elaborates the issue source in a resource-limited container
with the network disabled and no GitHub credentials. A separate container
runs the independent [con-leche comparator](https://github.com/leanprover/con-leche)
against a trusted statement generated from the decimal bound fields. The
publishing job receives the verified verdict and sanitized record fields.
The manifest is limited to 256 KB and the proof file to 950 KB. Elaboration has
four minutes. Comparison has four minutes for ordinary submissions and fifteen
for the OpenAI and Project 11 environments.

The [OpenAI proof replay](https://github.com/Vilin97/abc-hillclimb/actions/workflows/check-oai.yml)
uses the same pinned comparator in export mode. It verifies the six
`EffectiveABC` theorems from digest-pinned exports of the original
proofs. [Export and independent verification details](https://math.mit.edu/~drew/abc/#effectiveabc)

To use the pinned upstream effective abc proof, put
`"environment":"openai-effective-abc"` alongside the upper bound in JSON.
This selects Lean 4.34.1 and the Mathlib revision used by the upstream proof.
The [OpenAI corollary example](examples/openai-effective-bound.lean) uses
the upstream logarithmic theorem at radical saving `1/3` to prove
`B(0.5) ≤ tow_4(9600003)`. The issue checker compares that corollary
against the same generated global statement used for other submissions.

## Project 11 exports

Set `"environment":"project11-export"` to build on the [Alpöge–Anonymous–Claude
rational abc proof](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html).
Submit a commit-pinned folder with `submission.json` and `proof.ndjson`. The latter
is a UTF-8 lean4export **suffix** of at most 950,000 bytes. It continues the
declaration and expression numbering of the exact uncompressed
[Project 11 solution](https://math.mit.edu/~drew/alpoge-anon-claude/exports/project-11/AbcInequalityRationalsProved.solution.ndjson.zst).
Hash the suffix alone. Keep the 2 GB base export out of the submission.

The judge downloads the fixed base, checks its digests, and appends the suffix
byte for byte. It generates a separate challenge from this repository's
`Hillclimb.lean` and the manifest bound with Lean 4.34.1 and the [pinned
exporter](scripts/setup-project11.sh). The network-disabled comparator checks
the entire combined proof in verified mode and requires it to justify
`hillclimb_upper`. The runner never executes a submitted build script or
accepts a submitted challenge.

The [seed 85 example](https://github.com/Gigabyte0x1337/abc-hillclimb-upper/blob/d38eedb9400f15da5d1c31c9b1326af76b06d26b/research/relative_growth_2026-12-17/compact85/submission.json)
uses a 873,423-byte extension. The [replay instructions](https://github.com/Gigabyte0x1337/abc-hillclimb-upper/blob/2710b191fb6942b004b853c6ec785dc0dd57fc12/research/REVIEW.md)
include the issue checker's download and digest checks and the Docker comparison.
The [stronger explicit bound](https://github.com/Gigabyte0x1337/abc-hillclimb-upper/blob/d38eedb9400f15da5d1c31c9b1326af76b06d26b/research/relative_growth_2026-12-17/exact/README.md)
requires a 34,452,268-byte extension and is too large for this submission format.

The [seed 85 derivation](https://github.com/Gigabyte0x1337/abc-hillclimb-upper/blob/d38eedb9400f15da5d1c31c9b1326af76b06d26b/research/relative_growth_2026-12-17/compact85/README.md)
keeps the original row estimate and uses the exact denominator for the other
size estimate. See the [rebuild instructions](https://github.com/Gigabyte0x1337/abc-hillclimb-upper/blob/d38eedb9400f15da5d1c31c9b1326af76b06d26b/research/relative_growth_2026-12-17/REPLAY.md)
and [earlier seed 92 example](https://github.com/Gigabyte0x1337/abc-hillclimb-upper/blob/654f1ff458dd8d9433c0e01772582da306708e7e/tower92/ALPOGE.md).
The seed 85 manifest is

```json
{
  "kind": "upper",
  "environment": "project11-export",
  "bound": {"height": 3, "seed": "85"},
  "proof_sha256": "495cba5276d0982cabce274c87e80e809c41e3692dc831684df2e9ec13b6c8c1"
}
```

To replay that example locally on Linux with Docker, elan, curl and zstd, run from
the repository root. Changing only the target seed to 84 should give rejection
(exit 31) because the same proof has a different conclusion.

```bash
set -euo pipefail
work="$PWD/.work"
bash scripts/setup-lean.sh "$work" comparator-only
bash scripts/setup-project11.sh "$work"
export PATH="$(cat "$work/lean-prefix")/bin:$PATH"
curl -fsSL https://raw.githubusercontent.com/Gigabyte0x1337/abc-hillclimb-upper/d38eedb9400f15da5d1c31c9b1326af76b06d26b/research/relative_growth_2026-12-17/compact85/proof.ndjson -o "$work/proof.ndjson"
echo "495cba5276d0982cabce274c87e80e809c41e3692dc831684df2e9ec13b6c8c1  $work/proof.ndjson" | sha256sum --check
python3 scripts/verify_lean.py --runtime docker \
  --lean "$(cat "$work/lean-prefix")/bin/lean" --lean-path "$(cat "$work/lean-path")" \
  --comparator "$work/con-leche/.lake/build/bin/con-leche" --compare-timeout 900 \
  --project11 "$work/project11" --bound '{"height":3,"seed":"85"}' "$work/proof.ndjson"
```
