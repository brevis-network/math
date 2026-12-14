#!/usr/bin/env bash
# Run at the project root after fetching the Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"

if test -f verification/sources.sha256; then
  sha256sum --check --quiet verification/sources.sha256
fi

export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
export LC_ALL=C
scratch="$(mktemp -d)"
cleanup_binarylog_verification() {
  rm -r -- "$scratch"
}
trap cleanup_binarylog_verification EXIT

lean --version
lake build BinaryLog
lake env lean -DwarningAsError=true Audit.lean | tee "$scratch/axioms.txt"
lake env lean -DwarningAsError=true Route.lean
lake env lean -DwarningAsError=true Examples.lean
echo "Arithmetic and group checks passed."

{
  echo BinaryLog
  find BinaryLog -type f -name '*.lean' -print | sed 's/\.lean$//; s,/,.,g'
} | sort >"$scratch/expected.txt"
awk '/^BinaryLog(\.| )/ {print $1}' "$scratch/axioms.txt" | sort >"$scratch/audited.txt"
diff -u "$scratch/expected.txt" "$scratch/audited.txt"

LEAN_NUM_THREADS=1 lake env leanchecker --verbose BinaryLog | tee "$scratch/replay.txt"
awk '/^replaying / {print $2}' "$scratch/replay.txt" | sort >"$scratch/replayed.txt"
diff -u "$scratch/expected.txt" "$scratch/replayed.txt"
echo "The axiom audit and kernel replay cover all project library modules."
