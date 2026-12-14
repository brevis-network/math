#!/usr/bin/env bash
# Run from formal/ under Lake's environment after building BinaryPT.Solve.
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
scratch="$(mktemp -d)"
cleanup_critic_public() {
  rm -r -- "$scratch"
}
trap cleanup_critic_public EXIT
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
lean --version
sha256sum BinaryPT/{PublicStatement,PublicArithmetic,TapeRelabel,Solve}.lean
lean -DwarningAsError=true -R "$here" -o "$scratch/Standalone.olean" "$here/Standalone.lean"
lean -DwarningAsError=true "$here/Coverage.lean"
lean -DwarningAsError=true "$here/Apply.lean"
lean -DwarningAsError=true "$here/Reachable.lean"
printf '%s\n' 'Public statement checks passed.'
