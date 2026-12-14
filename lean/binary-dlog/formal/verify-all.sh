#!/usr/bin/env bash
# Verify the nine libraries from the basic decoder to the single-tape theorem.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"

# Pin the source tree before any lengthy processing.
for source in verification/sources.sha256 verification/{kummer,hecke,hermite,two,circle,secant,cm,pt}/sources.sha256; do
  sha256sum --check --quiet "$source"
done

sha256sum --check --quiet verification/additional.sha256

bash verify.sh
bash verify-kummer.sh
for library in Hecke Hermite Two Circle Secant CM PT; do
  bash verify-component.sh "$library"
done
lake env lean -DwarningAsError=true AuditAll.lean
lake env lean -DwarningAsError=true Run.lean
lake env lean -DwarningAsError=true ExamplesPublic.lean
echo 'All nine libraries passed the declaration, route and replay checks.'
