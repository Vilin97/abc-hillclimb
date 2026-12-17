#!/usr/bin/env bash
set -euo pipefail

# Only the trusted challenge needs to be built. The independent comparator
# checks the complete Project 11 proof together with the submitted extension.
work="$(realpath "$1")"
project="$work/project11"
mathlib=d13f23b723b8a846827a245b89c10fc7d3f11612
exporter=076e8e57707e813375e8f9da8bf989799ace9680
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
elan toolchain install "$ELAN_TOOLCHAIN"
mkdir -p "$project"
cd "$project"

# Use Mathlib's own locked manifest and avoid downloading either full history.
checkout_pinned() {
    local dir="$1" url="$2" rev="$3"
    if [ ! -d "$dir/.git" ]; then
        git init -q "$dir"
        git -C "$dir" remote add origin "$url"
    fi
    git -C "$dir" fetch --depth 1 "$url" "$rev"
    git -C "$dir" checkout -q --detach FETCH_HEAD
    test "$(git -C "$dir" rev-parse HEAD)" = "$rev"
}

checkout_pinned mathlib https://github.com/leanprover-community/mathlib4.git "$mathlib"
(
    cd mathlib
    lake exe cache get Mathlib.Data.Nat.Squarefree
    lake env printenv LEAN_PATH > "$work/lean-path"
    lean --print-prefix > "$work/lean-prefix"
)

checkout_pinned exporter https://github.com/leanprover/lean4export.git "$exporter"
(cd exporter && lake -Kjobs=4 build lean4export)
ln -sf exporter/.lake/build/bin/lean4export lean4export

if [ ! -f base.ndjson.zst ]; then
    curl --fail --location --silent --show-error --retry 3 \
        "https://math.mit.edu/~drew/alpoge-anon-claude/exports/project-11/AbcInequalityRationalsProved.solution.ndjson.zst" \
        -o base.ndjson.zst
fi
sha256sum --check <<'HASHES'
bb2e4ed71c50572e2ea02d0b06533f5767103ce78b1f33e972eb407874f9c4e1  base.ndjson.zst
HASHES
zstd -dc base.ndjson.zst > base.ndjson
sha256sum --check <<'HASHES'
ff171433d3f76546656ddf368168fb4e3dfb924f64850b4b9a9d4ae53bb7b24d  base.ndjson
HASHES
