#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if test -f verification/kummer/sources.sha256; then
  sha256sum --check --quiet verification/kummer/sources.sha256
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
export LC_ALL=C
scratch="$(mktemp -d)"
cleanup_kummer_verification() {
  rm -r -- "$scratch"
}
trap cleanup_kummer_verification EXIT
lean --version
lake build BinaryKummer
lake env lean -DwarningAsError=true AuditKummer.lean | tee "$scratch/axioms.txt"
lake env lean -DwarningAsError=true RouteKummer.lean
{
  echo BinaryKummer
  find BinaryKummer -type f -name '*.lean' -print | sed 's/\.lean$//; s,/,.,g'
} | sort >"$scratch/expected.txt"
awk '/^BinaryKummer(\.| )/ {print $1}' "$scratch/axioms.txt" | sort >"$scratch/audited.txt"
diff -u "$scratch/expected.txt" "$scratch/audited.txt"
LEAN_NUM_THREADS=1 lake env leanchecker --verbose BinaryKummer | tee "$scratch/replay.txt"
awk '/^replaying BinaryKummer(\.|$)/ {print $2}' "$scratch/replay.txt" | sort >"$scratch/replayed.txt"
diff -u "$scratch/expected.txt" "$scratch/replayed.txt"
echo "The axiom audit and kernel replay cover all BinaryKummer modules."
