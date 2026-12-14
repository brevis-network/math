#!/usr/bin/env bash
# Accept exactly one of the two recorded, checked pairs of exports.
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
folder="$(cd -- "$1" && pwd)"
spec="${2:-$here}"
for name in exports clean-exports; do
    if [[ ! -f "$spec/$name.sha256" ]]; then continue; fi
    if (cd "$folder" && sha256sum --status --check "$spec/$name.sha256"); then
        printf 'The pair matches %s.sha256.\n' "$name"
        exit 0
    fi
done
printf 'This pair differs from both recorded builds. Check both files and compare the declarations.\n' >&2
exit 1
