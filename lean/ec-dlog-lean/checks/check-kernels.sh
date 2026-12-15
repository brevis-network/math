#!/usr/bin/env bash
# Usage: bash check-kernels.sh DIRECTORY CHECKER_BIN [nanoda con-leche ...]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
checkers=$(realpath "$2")
cd "$1"
shift 2
if [[ $# == 0 ]]; then set -- nanoda con-leche; fi
ulimit -s 131072
export LEAN_NUM_THREADS=1
export RAYON_NUM_THREADS=1
export OMP_NUM_THREADS=1
sha256sum -c logs/exports.sha256
for name in "$@"; do
    case "$name" in
        nanoda)
            exe="$checkers/nanoda_bin"
            config="$here/nanoda.json"
            if [[ -f logs/compare.log ]] && grep -q '^Direct binding' logs/compare.log; then
                config="$here/nanoda-linked.json"
            fi
            args=("$config") ;;
        con-leche|con-ron)
            exe="$checkers/$name"
            args=(--verified --jobs=1 --progress=5000 artifacts/solve.ndjson) ;;
        leanchecker|leanchecker-paranoid)
            exe="$checkers/$name"
            args=(--from-export artifacts/solve.ndjson) ;;
        *) echo "Unknown checker $name" >&2; exit 2 ;;
    esac
    sha256sum "$exe" | sed 's#  .*/#  #' > "logs/$name.sha256"
    python3 -BS "$here/watch.py" "$name" "$exe" "${args[@]}" \
        > "logs/$name.log" 2>&1 || { tail -n 30 "logs/$name.log"; exit 1; }
    case "$name" in
        nanoda) grep -Eq '^Checked [0-9]+ declarations with no errors' "logs/$name.log" ;;
        con-leche|con-ron)
            grep -Eq 'accepted [0-9]+ declarations [(]--verified[)]' "logs/$name.log" ;;
    esac
    tail -n 5 "logs/$name.log"
    tail -n 5 "logs/$name.resources"
done
