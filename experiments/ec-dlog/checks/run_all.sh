#!/usr/bin/env bash
# All inputs are fixed algebraic examples. Use a private Sage startup directory.
set -euo pipefail
cd "$(dirname "$0")/.."
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
export DOT_SAGE="$scratch/sage"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python3 --version
python3 -c 'import mpmath; print("mpmath", mpmath.__version__)'
sage --version
sage_checks=(net_identities components tate_identities rank_four joint_identity witness_product certified_scalar
             moment_identities integral_tate short_multiplier)
python_checks=(series_arithmetic gaussian_identities balanced_identities ball_identities
               cone_identities damped_identities residue_shell sector_identity
               stream_projection window_identity cyclotomic harmonic_products)
for module in "${sage_checks[@]}"; do
    echo "=== $module ==="
    sage -python "checks/$module.py"
done
for module in "${python_checks[@]}"; do
    echo "=== $module ==="
    python3 "checks/$module.py"
done
echo "PASS: $((${#sage_checks[@]} + ${#python_checks[@]})) fixed-sample checks"
