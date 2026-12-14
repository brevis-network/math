#!/usr/bin/env bash
# From formal/ after building BinaryPT.Solve, run lake env bash ../checks/abstract.sh
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
scratch="$(mktemp -d /tmp/binary-dlp-abstract.XXXXXXXX)"
cleanup_abstract_check() {
  rm -r -- "$scratch"
}
trap cleanup_abstract_check EXIT
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
lean --version
sha256sum BinaryPT/{PublicStatement,Solve}.lean
(cd "$here" && sha256sum Standalone.lean Coverage.lean AbstractField.lean AbstractApply.lean)
for module in Standalone Coverage AbstractField AbstractApply; do
  printf 'Checking %s.lean\n' "$module"
  lean -DwarningAsError=true -R "$here" -o "$scratch/$module.olean" "$here/$module.lean"
done
printf '%s\n' 'Abstract field checks passed.'
