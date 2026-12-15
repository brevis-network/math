#!/usr/bin/env bash
# Usage from the root directory: bash research/verify.sh [path/to/Lake/packages]
# The original 145-file manifest is checked separately from the new material.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
temp=$(mktemp -d)
trap 'rm -rf -- "$temp"' EXIT
mkdir -p "$temp/ECIdentity" "$temp/sage"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" DOT_SAGE="$temp/sage"
export PYTHONDONTWRITEBYTECODE=1
sha256sum --check --quiet verification/SHA256SUMS
echo "Checked original manifest with $(wc -l < verification/SHA256SUMS) entries."
python3 -B verification/check_bundle.py
for file in test_windows test_ternary_cone test_ternary_lift test_supersingular test_modular_generators test_shift_norm test_graph_interpolation test_odd_incidence test_linear_shift test_effective_transfer test_principal_readout test_local_product test_trace_difference test_cauchy_probes test_uncolored test_elliptic_moments test_prime_power_jets test_hankel_covers test_signed_covers test_minor_ratios test_projective_moments test_reciprocal_rank test_self_tate test_translated_points test_addition_moments test_scaled_covers test_wide_phases test_ordinary_orbits test_orbit_search test_trace_three test_miller_moments test_sliced_pairings test_shell_cutoff test_positive_windows test_frobenius_residue test_cyclotomic_blocks test_smooth_part test_short_intervals test_frobenius_digits test_relation_oracle test_hermitian_lifting test_ulmer_sections test_projective_orbits test_reciprocal_orbits test_affine_cubic test_quadratic_cubic test_ball_selection test_cross_ratio test_pencil_search test_trace_pencil test_pencil_minor test_exterior_labels test_pair_sampling test_hasse_products test_dense_blocks test_hasse_threshold test_primitive_shells test_affine_strips test_overlap_fibres test_overlap_seeds test_dense_fibres test_four_sevenths test_short_characters test_large_pairings test_divisor_probes test_periodic_probes test_cubic_convolution test_polar_support test_carry_feedback test_isolated_probes test_theta_projection test_short_sections test_cm_orders test_cm_extension test_cm_ascent test_cm_cyclotomic test_centered_cone test_reflection_orbits test_triangular_slices test_cm_formal test_cm_image test_cm_blocks test_common_energy test_diagonal_cones test_shell_geometry test_shell_orders test_shell_divisors test_kernel_oracle test_kernel_at_infinity test_orthogonal_trace test_kernel_general test_kernel_primary test_order_reflection test_glued_quotient test_joint_membership; do
    case "$file" in
        test_ternary_lift|test_supersingular|test_modular_generators|test_shift_norm|test_graph_interpolation|test_odd_incidence|test_linear_shift|test_effective_transfer|test_principal_readout|test_local_product|test_trace_difference|test_cauchy_probes|test_elliptic_moments|test_prime_power_jets|test_hankel_covers|test_signed_covers|test_minor_ratios|test_projective_moments|test_reciprocal_rank|test_self_tate|test_translated_points|test_addition_moments|test_scaled_covers|test_ordinary_orbits|test_orbit_search|test_trace_three|test_miller_moments|test_sliced_pairings|test_shell_cutoff|test_frobenius_residue|test_cyclotomic_blocks|test_smooth_part|test_frobenius_digits|test_hermitian_lifting|test_ulmer_sections|test_projective_orbits|test_reciprocal_orbits|test_affine_cubic|test_quadratic_cubic|test_cross_ratio|test_pencil_search|test_trace_pencil|test_pencil_minor|test_exterior_labels|test_pair_sampling|test_hasse_threshold|test_overlap_fibres|test_dense_fibres|test_short_characters|test_large_pairings|test_theta_projection|test_cm_orders|test_cm_extension|test_cm_ascent|test_cm_cyclotomic|test_cm_formal|test_cm_image|test_cm_blocks|test_shell_orders|test_shell_divisors|test_kernel_oracle|test_kernel_at_infinity|test_orthogonal_trace|test_kernel_general|test_kernel_primary|test_order_reflection|test_glued_quotient|test_joint_membership) sage -python "research/$file.py" > "$temp/$file.log" ;;
        *) python3 -B "research/$file.py" > "$temp/$file.log" ;;
    esac
    diff -u "research/$file.log" "$temp/$file.log"
    echo "Reproduced $file.log"
done
if [[ "$#" == 1 ]]; then
    packages=$(realpath "$1")
    rev=$(git -C "$packages/mathlib" rev-parse HEAD)
    [[ "$rev" == "$(sed -n 's/^rev = "\(.*\)"$/\1/p' formal/lakefile.toml)" ]]
    paths=$(printf '%s:' "$packages"/*/.lake/build/lib/lean)
else
    paths=$(cd formal && lake env printenv LEAN_PATH)
fi
export LEAN_PATH="$temp:$paths"
cd formal
lean --version
files=(ECIdentity/Rate ../roadmap/ConstantFour ../roadmap/ConstantTargets ../research/ShortWindow ../research/HalfGrid ../research/TernaryProjection ../research/WindowCost ../research/ShiftNorm ../research/CornerProjection ../research/Uncolored ../research/TraceEnergy ../research/AdditionMoment ../research/PositiveWindows ../research/FrobeniusResidue ../research/CyclotomicBlocks ../research/FrobeniusDigits ../research/HermitianLift ../research/RelationOracle ../research/ProjectiveRoots ../research/AffineCubic ../research/QuadraticCubic ../research/SubfieldSelection ../research/PairSampling ../research/HasseThreshold ../research/PrimitiveShells ../research/AffineStrips ../research/OverlapFibres ../research/DenseFibres ../research/FourSevenths ../research/ShortCharacters ../research/LargePairings ../research/DivisorProbes ../research/IsolatedProbes ../research/ThetaProjection ../research/CMRelations ../research/CenteredCone ../research/CMArithmetic ../research/CommonEnergy ../research/ShellRank ../research/KernelTrace ../research/GluedQuotient)
for file in "${files[@]}"; do
    name=${file##*/}
    cp "$file.lean" "$temp/ECIdentity/$name.lean"
    printf 'import ECIdentity.%s\n' "$name" >> "$temp/Audit.lean"
    echo "Checking $name"
    lean -DwarningAsError=true -R "$temp" -o "$temp/ECIdentity/$name.olean" "$temp/ECIdentity/$name.lean" > "$temp/$name.log" || {
        cat "$temp/$name.log"
        exit 1
    }
    python3 - "$file" "$temp/$name.log" <<'PY'
from pathlib import Path
import re, sys
file, result = sys.argv[1:]
wanted = len(re.findall(r"(?m)^#print axioms ", Path(file + ".lean").read_text()))
def reports(name):
    return re.findall(r"(?m)^'[^']+' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)$", Path(name).read_text())
observed = reports(result)
if not wanted or len(observed) != wanted:
    raise SystemExit(f"Axiom reports {len(observed)}/{wanted}")
if Path(file + ".log").exists() and observed != reports(file + ".log"):
    raise SystemExit(f"Saved reports have changed in {file}.log")
print(f"Verified {wanted} named reports.")
PY
done
# Use the original project audit on the freshly compiled modules.
sed '1d' Audit.lean >> "$temp/Audit.lean"
lean -DwarningAsError=true -R "$temp" "$temp/Audit.lean" | tee "$temp/audit.log"
[[ $(grep -c '^Module audit ECIdentity\.' "$temp/audit.log") == ${#files[@]} ]]
cd "$root"
python3 -B - <<'PY'
from pypdf import PdfReader
p = PdfReader("output/pdf/elliptic-window-supplement.pdf")
if len(p.pages) != 18 or any(not x.extract_text().strip() for x in p.pages):
    raise SystemExit("Unexpected number of pages or empty supplement page")
print("Supplement has 18 nonempty pages.")
p = PdfReader("output/pdf/binary-supersingular-generators.pdf")
if len(p.pages) != 8 or any(not x.extract_text().strip() for x in p.pages):
    raise SystemExit("Unexpected number of pages or empty generators page")
if len(p.outline) != 10:
    raise SystemExit("Check the outline of the generators manuscript")
print("Generators note has 8 nonempty pages and 10 bookmarks.")
p = PdfReader("output/pdf/frobenius-graphs-and-supersingular.pdf")
if len(p.pages) != 18 or any(not page.extract_text().strip() for page in p.pages):
    raise SystemExit("Unexpected number of pages or empty graph note page")
toc = [item for entry in p.outline for item in (entry if isinstance(entry, list) else [entry])]
if len(toc) != 20 or any(not 0 <= p.get_destination_page_number(item) < len(p.pages) for item in toc):
    raise SystemExit("Check the outline of the graph note")
if not all(any(word in page.extract_text() for page in p.pages)
           for word in ("平面评价", "上同调", "删点生成引理")):
    raise SystemExit("Check the text layer in the graph note")
print("Frobenius graph note has 18 nonempty pages and 20 bookmarks.")
p = PdfReader("output/pdf/elliptic-subset-moments.pdf")
if len(p.pages) != 18 or any(not page.extract_text().strip() for page in p.pages):
    raise SystemExit("Unexpected number of pages or empty moments note page")
toc = [item for entry in p.outline for item in (entry if isinstance(entry, list) else [entry])]
if len(toc) != 29 or any(not 0 <= p.get_destination_page_number(item) < len(p.pages) for item in toc):
    raise SystemExit("Check the outline of the moments note")
if not all(any(word in page.extract_text() for page in p.pages)
           for word in ("数位平移", "公共因子", "TraceEnergy")):
    raise SystemExit("Check the text layer in the moments note")
print("Subset moments note has 18 nonempty pages and 29 bookmarks.")
p = PdfReader("output/pdf/ordinary-pairings-and-generators.pdf")
if len(p.pages) != 21 or any(not page.extract_text().strip() for page in p.pages):
    raise SystemExit("Unexpected number of pages or empty ordinary note page")
toc = [item for entry in p.outline for item in (entry if isinstance(entry, list) else [entry])]
if len(toc) != 30 or any(not 0 <= p.get_destination_page_number(item) < len(p.pages) for item in toc):
    raise SystemExit("Check the outline of the ordinary note")
if not all(any(word in page.extract_text() for page in p.pages)
           for word in ("自配对", "平移表", "联合轨道", "范数方程", "Jacobian")):
    raise SystemExit("Check the text layer in the ordinary note")
print("Ordinary pairing note has 21 nonempty pages and 30 bookmarks.")
p = PdfReader("output/pdf/elliptic-constants-and-frobenius.pdf")
if len(p.pages) != 29 or any(len(page.extract_text().strip()) < 720 for page in p.pages):
    raise SystemExit("Check the pages in the constants note")
toc = [x for entry in p.outline for x in (entry if isinstance(entry, list) else [entry])]
if len(toc) != 46 or any(not 0 <= p.get_destination_page_number(x) < 29 for x in toc):
    raise SystemExit("Check the outline of the constants note")
if not all(any(word in page.extract_text() for page in p.pages)
           for word in ("主常数", "例外同构类", "HermitianLift", "非奇异约化", "完整数位提升", "AffineStrips")):
    raise SystemExit("Check the text layer in the constants note")
print("Constants note has 29 nonempty pages and 46 bookmarks.")
p = PdfReader("output/pdf/elliptic-tables-and-subfields.pdf")
if len(p.pages) != 49 or any(len(page.extract_text().strip()) < 740 for page in p.pages):
    raise SystemExit("Check the pages in the tables note")
toc = [x for entry in p.outline for x in (entry if isinstance(entry, list) else [entry])]
if len(toc) != 73 or any(not 0 <= p.get_destination_page_number(x) < 49 for x in toc):
    raise SystemExit("Check the outline of the tables note")
if not all(any(word in page.extract_text() for page in p.pages)
           for word in ("有合适子域","一个出现零列的小例","超平面束","SubfieldSelection","DenseFibres","共用平方根")):
    raise SystemExit("Check the text layer in the tables note")
print("Tables note has 49 nonempty pages and 73 bookmarks.")
p = PdfReader("output/pdf/elliptic-orders-and-short-intervals.pdf")
if len(p.pages) != 35 or any(len(page.extract_text().strip()) < 720 for page in p.pages):
    raise SystemExit("Check the pages in the group orders note")
toc = [x for entry in p.outline for x in (entry if isinstance(entry, list) else [entry])]
if len(toc) != 60 or any(not 0 <= p.get_destination_page_number(x) < 35 for x in toc):
    raise SystemExit("Check the outline of the group orders note")
if not all(any(word in page.extract_text() for page in p.pages)
           for word in ("逐对分开", "无零带", "二阶矩", "PairSampling", "HasseThreshold", "提取器", "FourSevenths", "不同的光滑性上限")):
    raise SystemExit("Check the text layer in the group orders note")
print("Group orders note has 35 nonempty pages and 60 bookmarks.")
p = PdfReader("output/pdf/elliptic-pairings-and-short-characters.pdf")
if len(p.pages) != 15 or any(len(page.extract_text().strip()) < 760 for page in p.pages):
    raise SystemExit("Check the pages in the large-characteristic pairing note")
toc = [x for entry in p.outline for x in (entry if isinstance(entry, list) else [entry])]
if len(toc) != 22 or any(not 0 <= p.get_destination_page_number(x) < 15 for x in toc):
    raise SystemExit("Check the outline of the large-characteristic pairing note")
if not all(any(word in page.extract_text() for page in p.pages)
           for word in ("消去数", "非标量", "四次扭曲", "原域种子", "ShortCharacters", "LargePairings")):
    raise SystemExit("Check the text layer in the large-characteristic pairing note")
print("Large-characteristic pairing note has 15 nonempty pages and 22 bookmarks.")
p = PdfReader("output/pdf/elliptic-periodic-probes.pdf")
if len(p.pages) != 22 or any(len(page.extract_text().strip()) < 575 for page in p.pages):
    raise SystemExit("Check the pages in the periodic sum note")
toc = [x for entry in p.outline for x in (entry if isinstance(entry, list) else [entry])]
if len(toc) != 38 or any(not 0 <= p.get_destination_page_number(x) < 22 for x in toc):
    raise SystemExit("Check the outline of the periodic sum note")
if not all(any(word in page.extract_text() for page in p.pages)
           for word in ("平移投影", "ThetaProjection", "二扭点", "最小异常约数", "IsolatedProbes", "交错幂矩", "卷积三次项", "单根提升", "周期归一化", "DivisorProbes")):
    raise SystemExit("Check the text layer in the periodic sum note")
print("Periodic sum note has 22 nonempty pages and 38 bookmarks.")
p = PdfReader("output/pdf/elliptic-short-endomorphisms.pdf")
if len(p.pages) != 24 or any(len(page.extract_text().strip()) < 900 for page in p.pages):
    raise SystemExit("Check the pages in the short endomorphism note")
toc = [x for entry in p.outline for x in (entry if isinstance(entry, list) else [entry])]
if len(toc) != 45 or any(not 0 <= p.get_destination_page_number(x) < 24 for x in toc):
    raise SystemExit("Check the outline of the short endomorphism note")
if not all(any(word in page.extract_text() for page in p.pages)
           for word in ("二次扭曲与负号", "短乘积引理", "CMRelations", "一条倍乘链", "局部矩阵", "单个短关系", "CMArithmetic", "直接用", "只升到指定高度", "两个坐标是否互素")):
    raise SystemExit("Check the text layer in the short endomorphism note")
print("Short endomorphism note has 24 nonempty pages and 45 bookmarks.")
p = PdfReader("output/pdf/elliptic-cones-and-shells.pdf")
texts = [x.extract_text().strip() for x in p.pages]
if len(texts) != 24 or any(len(t)<890 for t in texts):
    raise SystemExit("Check the pages in the cones and shells note")
toc = [x for entry in p.outline for x in (entry if isinstance(entry, list) else [entry])]
if len(toc) != 46 or any(not 0 <= p.get_destination_page_number(x) < 24 for x in toc):
    raise SystemExit("Check the outline of the cones and shells note")
if not all(any(word in t for t in texts)
           for word in ("反射轨道","三角数阶","循环不变","消失阶","正规化","一般超平面","嵌套模数","CenteredCone","CommonEnergy","ShellRank")):
    raise SystemExit("Check the text layer in the cones and shells note")
print("Cones and shells note has 24 nonempty pages and 46 bookmarks.")
p = PdfReader("output/pdf/elliptic-kernel-evaluation.pdf")
texts = [x.extract_text().strip() for x in p.pages]
if len(texts) != 25 or any(len(t)<640 for t in texts):
    raise SystemExit("Check the pages in the cyclic quotient note")
toc = [x for entry in p.outline for x in (entry if isinstance(entry, list) else [entry])]
if len(toc) != 46 or any(not 0 <= p.get_destination_page_number(x) < 25 for x in toc):
    raise SystemExit("Check the outline of the cyclic quotient note")
if not all(any(word in t for t in texts)
           for word in ("循环核多项式","校准","原点端","交换子配对","特征幂阶","横向导数","KernelTrace","GluedQuotient","四扭点","共同可解性","小阶预检","次数零线丛")):
    raise SystemExit("Check the text layer in the cyclic quotient note")
print("Cyclic quotient note has 25 nonempty pages and 46 bookmarks.")
PY
echo "PASS"
