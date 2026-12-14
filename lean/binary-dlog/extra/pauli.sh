#!/usr/bin/env bash
# Build the independent signed-line proofs in the existing mathlib environment.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
base="${PAULI_OUTPUT:-/tmp/bpt-pauli}"
if (( $# == 0 )); then
  out="$(mktemp -d)"
  remove_pauli_check() {
    rm -r -- "$out"
  }
  trap remove_pauli_check EXIT
  set -- PauliBasic PauliIntersection PauliTwo PauliDefect PauliCycle PauliNumeric \
    PauliBound PauliWalsh PauliProjection PauliSampling Pauli PauliAudit
else
  mkdir -p "$base"
  out="$(cd "$base" && pwd)"
fi
cd "${PAULI_FORMAL:-$root/formal}"
mathlib_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$mathlib_path"
export LEAN_NUM_THREADS=2
if [[ "$1" == check ]]; then
  shift
  exec lean -DwarningAsError=true -R "$root/extra" "$@"
fi
lean --version
(cd "$root/extra" && sha256sum Pauli*.lean)
for name in "$@"; do
  name=${name##*/}
  name=${name%.lean}
  [[ "$name" =~ ^Pauli[A-Za-z0-9_]*$ ]] || { echo "Unexpected file $name" >&2; exit 1; }
  printf 'Checking %s\n' "$name"
  lean -DwarningAsError=true -R "$root/extra" -o "$out/$name.olean" "$root/extra/$name.lean"
done
