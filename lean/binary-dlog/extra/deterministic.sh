#!/usr/bin/env bash
# Check the independent algebra and cost calculations for the deterministic methods.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
dest="$(mktemp -d)"
remove_deterministic_objects() {
    rm -r -- "$dest"
}
trap remove_deterministic_objects EXIT
cd "$root/formal"
export LEAN_NUM_THREADS=2
lib="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$dest:$lib"
mods=(DiagonalShift Stationary Adaptive Resolvent RankLoss Condenser Budget)
lean --version
for mod in "${mods[@]}"; do
    (cd ../extra && sha256sum "$mod.lean")
    lean -DwarningAsError=true -R ../extra -o "$dest/$mod.olean" "../extra/$mod.lean"
done
leanchecker --verbose "${mods[@]}"
printf 'All seven modules replayed successfully.\n'
