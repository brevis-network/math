#!/usr/bin/env bash
# Run from a checkout with the pinned mathlib dependency installed.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  Hecke|Hermite|Two|Circle|Secant|CM|PT) suffix="$1" ;;
  *) echo 'Usage: bash verify-component.sh Hecke|Hermite|Two|Circle|Secant|CM|PT' >&2; exit 2 ;;
esac
library="Binary$suffix"
dir="verification/${suffix,,}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
export LC_ALL=C
scratch="$(mktemp -d)"
cleanup_component_verification() {
  rm -r -- "$scratch"
}
trap cleanup_component_verification EXIT
sha256sum --check --quiet "$dir/sources.sha256"
lean --version
lake build "$library"
lake env lean -DwarningAsError=true "Audit$suffix.lean" | tee "$scratch/axioms.txt"
lake env lean -DwarningAsError=true "Route$suffix.lean"
if [[ "$suffix" = Circle || "$suffix" = Secant || "$suffix" = PT ]]; then
  lake env lean -DwarningAsError=true "Examples$suffix.lean"
fi
{
  echo "$library"
  find "$library" -type f -name '*.lean' -print | sed 's/\.lean$//; s,/,.,g'
} | sort >"$scratch/expected.txt"
awk -v p="$library" '$1 == p || index($1,p ".")==1 {print $1}' "$scratch/axioms.txt" | sort >"$scratch/audited.txt"
diff -u "$scratch/expected.txt" "$scratch/audited.txt"
LEAN_NUM_THREADS=1 lake env leanchecker --verbose "$library" | tee "$scratch/replay.txt"
awk -v p="$library" '$1=="replaying" && ($2==p || index($2,p ".")==1) {print $2}' "$scratch/replay.txt" | sort >"$scratch/replayed.txt"
diff -u "$scratch/expected.txt" "$scratch/replayed.txt"
echo "The axiom audit and kernel replay cover all $library modules."
