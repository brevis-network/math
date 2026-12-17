import Sqrt12.NodeInputBridge
import Sqrt12.CurveNetBridgePT
import Mathlib.Tactic

/-!
# Universal Quadratic Basis & Exact Sphere-Group Exponent Forms (`SphereGroupExp`)

Constructs the universal integral quadratic basis and the exact `QuadFormData` exponents for one
sphere chain-step group `(j, σ)` of Theorem 1.2:

1. **Universal Integral Quadratic Basis (`univBasisQF`, `quadBasisCoeffs`)**:
   - Canonical basis `univBasisQF dim = [1] ++ {z_i} ++ {C(z_i, 2)} ++ {z_i z_j (i < j)}`
     of length `r₀ = 1 + 2 * dim + dim * (dim - 1) / 2 ≤ 1 + 2 * dim + dim^2`.
   - `quad_evalZ_eq_sum_univBasis`: every `q : QuadFormData` expands identically as
     `∑ r : Fin r₀, (quadBasisCoeffs dim q)[r] * (univBasisQF dim)[r].evalZ dim z`.
   - `univBasisQF_abs_le`: every basis element is bounded in absolute value by `(max C 1)^2`
     on `[-C, C]^dim`.
   - `prod_unit_zpow_factorize`: factors any product `∏_k u_k ^ (q_k.evalZ z)` over a
     commutative ring into `∏_{r : Fin r₀} (∏_k u_k ^ c_{k,r}) ^ (B_r.evalZ z)`.
   - `shifted_node_eval_eq_shiftedGroupPoly`: proves that folding `λ_r^{c_{E,t}}` into the
     shifted node base pairs `(U_t(λ_r) * λ_r^{c_{E,t}}, U'_t(λ_r) * λ_r^{-c_{E,t}}, B_t)`
     cancels all `J₀` powers of `λ_r` identically and matches `PadicLift.shiftedGroupPoly`
     with pure `X^{E(z)}`!

2. **Exact Sphere-Group Specification & Exponent Forms (`sphereGroupSpec`, `sphereOrdVecAff`,
   `sphereQuotVecAff`, `sphereTExpForm`, `sphereUnitExpForms`)**:
   - Builds `AffForm` versions of `CurveNetBridgePT.sphereOrdVec` and `sphereQuotVec`
     with exact `evalZ` agreement.
   - Builds exact `QuadFormData` exponents for `t`, `g`, `lam`, `U i`, `X_rat i = b_col.x i * (A.x i)⁻¹`,
     and `Y_rat i j = b_col.y i j * (A.y i j)⁻¹` (`i < j`), proving exact agreement with
     `ECIdentity.Scales.thetaScale`, `quotientScale`, `mixed`, `ECIdentity.Cone.coneDegree`,
     and `ECIdentity.Sector.sectorTerm`.
   - Proves `sphereTExp_nonneg_of_secInd` (`0 ≤ E(z)` whenever `secInd z ≠ 0`)!
-/

namespace Sqrt12.SphereGroupExp

open Finset BigOperators Polynomial
open ECSolve.TraceCRT.BinaryPT
open Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.GroupLayout Sqrt12.NodeInputBridge
open Sqrt12.EllipticNetSphere Sqrt12.CurveNetBridge Sqrt12.CurveNetBridgePT
open Sqrt12.TateSphereBridge Sqrt12.PadicLift Sqrt12.ModularShell
open ECIdentity.Scales ECIdentity.Cone ECIdentity.Sector ECIdentity.Boxes

/-! ## Section 1: Universal Integral Quadratic Basis & Unit-Product Factorization -/

section UnivBasis

/-- Strictly upper-triangular pairs `(i, j)` with `i < j < dim`. -/
def upperPairs (dim : ℕ) : List (Fin dim × Fin dim) :=
  (List.finRange dim).flatMap fun i =>
    ((List.finRange dim).filter fun j => decide (i.val < j.val)).map fun j => (i, j)

lemma upperPairs_mem_lt {dim : ℕ} {p : Fin dim × Fin dim} (hp : p ∈ upperPairs dim) :
    p.1.val < p.2.val := by
  unfold upperPairs at hp
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq] at hp
  obtain ⟨i, j, hij, rfl⟩ := hp
  exact hij

lemma upperPairs_length_le (dim : ℕ) : (upperPairs dim).length ≤ dim * dim := by
  unfold upperPairs
  rw [List.length_flatMap]
  have hle : ∀ l : List (Fin dim),
      (l.map fun i => (((List.finRange dim).filter fun j => decide (i.val < j.val)).map fun j => (i, j)).length).sum ≤
        l.length * dim := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hf : (((List.finRange dim).filter fun j => decide (a.val < j.val)).map fun j => (a, j)).length ≤ dim := by
        simp only [List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
      nlinarith
  simpa [List.length_finRange] using hle (List.finRange dim)

/-- Universal integral quadratic basis on `Fin dim → ℤ`:
`[1] ++ [z_0, ..., z_{d-1}] ++ [C(z_0, 2), ..., C(z_{d-1}, 2)] ++ [z_i z_j (i < j)]`. -/
def univBasisQF (dim : ℕ) : List QuadFormData :=
  quadConst dim 1 ::
    ((List.finRange dim).map fun i => basisLinQF dim i.val) ++
    ((List.finRange dim).map fun i => basisDiagC2QF dim i.val) ++
    ((upperPairs dim).map fun p => basisCrossQF dim p.1.val p.2.val)

/-- Canonical coefficient list of `q : QuadFormData` in `univBasisQF dim`. -/
def quadBasisCoeffs (dim : ℕ) (q : QuadFormData) : List ℤ :=
  q.const ::
    ((List.finRange dim).map fun i => q.lin.getD i.val 0) ++
    ((List.finRange dim).map fun i => q.diagC2.getD i.val 0) ++
    ((upperPairs dim).map fun p => (q.cross.getD p.1.val []).getD p.2.val 0)

lemma quadBasisCoeffs_length (dim : ℕ) (q : QuadFormData) :
    (quadBasisCoeffs dim q).length = (univBasisQF dim).length := by
  unfold quadBasisCoeffs univBasisQF
  simp only [List.length_append, List.length_cons, List.length_map]

lemma univBasisQF_length_le (dim : ℕ) :
    (univBasisQF dim).length ≤ 1 + 2 * dim + dim * dim := by
  unfold univBasisQF
  simp only [List.length_append, List.length_cons, List.length_map, List.length_finRange]
  have := upperPairs_length_le dim
  omega

/-- Every `q : QuadFormData` evaluates identically to the inner product of `quadBasisCoeffs dim q`
and `univBasisQF dim`! -/
theorem quad_evalZ_eq_sum_univBasis (dim : ℕ) (q : QuadFormData) (z : Fin dim → ℤ) :
    q.evalZ dim z =
      ∑ r : Fin (univBasisQF dim).length,
        (quadBasisCoeffs dim q).getD r.val 0 * ((univBasisQF dim)[r.val]'r.isLt).evalZ dim z := by
  have hzip : (∑ r : Fin (univBasisQF dim).length,
        (quadBasisCoeffs dim q).getD r.val 0 * ((univBasisQF dim)[r.val]'r.isLt).evalZ dim z) =
      ((List.zipWith (fun c b => c * b.evalZ dim z) (quadBasisCoeffs dim q) (univBasisQF dim)).sum) := by
    have hlen : (quadBasisCoeffs dim q).length = (univBasisQF dim).length := quadBasisCoeffs_length dim q
    rw [Fin.sum_univ_def]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_zipWith, Fin.val_cast]
      have hi : i < (quadBasisCoeffs dim q).length := by
        simp only [List.length_map, List.length_finRange] at h1
        omega
      rw [List.getD_eq_getElem _ _ hi]
  rw [hzip, quadToBasisTerms_evalZ]
  unfold quadBasisCoeffs univBasisQF quadToBasisTerms upperPairs
  dsimp only
  simp only [List.cons_append]
  rw [List.zipWith_cons_cons, List.sum_cons, quadConst_evalZ, mul_one]
  congr 1
  have hlen1 : ((List.finRange dim).map fun i => q.lin.getD i.val 0).length =
      ((List.finRange dim).map fun i => basisLinQF dim i.val).length := by simp
  have hlen2 : ((List.finRange dim).map fun i => q.diagC2.getD i.val 0).length =
      ((List.finRange dim).map fun i => basisDiagC2QF dim i.val).length := by simp
  have hzw_app : ∀ (f : ℤ → QuadFormData → ℤ) (a1 a2 : List ℤ) (b1 b2 : List QuadFormData),
      a1.length = b1.length →
      List.zipWith f (a1 ++ a2) (b1 ++ b2) = List.zipWith f a1 b1 ++ List.zipWith f a2 b2 := by
    intro f a1 a2 b1 b2 hl
    induction a1 generalizing b1 with
    | nil => cases b1 <;> simp_all
    | cons x xs ih =>
      cases b1 with
      | nil => simp at hl
      | cons y ys =>
        simp only [List.cons_append, List.zipWith_cons_cons]
        exact congrArg _ (ih ys (by simpa using hl))
  simp only [List.append_assoc]
  rw [hzw_app _ _ _ _ _ hlen1, hzw_app _ _ _ _ _ hlen2]
  simp only [List.map_append, List.sum_append]
  congr 1
  · rw [List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self]
    simp [List.map_map, Function.comp_def]
  · congr 1
    · rw [List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self]
      simp [List.map_map, Function.comp_def]
    · rw [List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self]
      simp only [List.map_flatMap, List.map_map, Function.comp_def]

/-- Every element of `univBasisQF dim` satisfies `|B.evalZ dim z| ≤ (max C 1)^2` on `[-C, C]^dim`! -/
theorem univBasisQF_abs_le (dim C : ℕ) {z : Fin dim → ℤ}
    (hz : ∀ i : Fin dim, |z i| ≤ (C : ℤ))
    {b : QuadFormData} (hb : b ∈ univBasisQF dim) :
    |b.evalZ dim z| ≤ ((max C 1 : ℕ) : ℤ) ^ 2 := by
  have hC1 : (1 : ℤ) ≤ ((max C 1 : ℕ) : ℤ) := by exact_mod_cast le_max_right C 1
  unfold univBasisQF at hb
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange,
    true_and] at hb
  rcases hb with rfl | ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨p, hp, rfl⟩)
  · rw [quadConst_evalZ]; simp only [abs_one]; nlinarith
  · have h := quadToBasisTerms_basis_bound dim C (quadZero dim) hz
      (t := (0, basisLinQF dim i.val)) (by
        unfold quadToBasisTerms; simp only [List.mem_append, List.mem_map, List.mem_finRange,
          true_and, quadZero, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        left; left; refine ⟨i, ?_⟩; simp [i.isLt])
    exact h
  · have h := quadToBasisTerms_basis_bound dim C (quadZero dim) hz
      (t := (0, basisDiagC2QF dim i.val)) (by
        unfold quadToBasisTerms; simp only [List.mem_append, List.mem_map, List.mem_finRange,
          true_and, quadZero, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        left; right; refine ⟨i, ?_⟩; simp [i.isLt])
    exact h
  · have hlt : p.1.val < p.2.val := upperPairs_mem_lt hp
    have h := quadToBasisTerms_basis_bound dim C (quadZero dim) hz
      (t := (0, basisCrossQF dim p.1.val p.2.val)) (by
        unfold quadToBasisTerms; simp only [List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        right; refine ⟨p.1, p.2, hlt, ?_⟩
        simp [quadZero, List.getD_eq_getElem?_getD, p.1.isLt, p.2.isLt])
    exact h

private lemma unit_zpow_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (u : Rˣ) (f : ι → ℤ) :
    u ^ (∑ i ∈ s, f i) = ∏ i ∈ s, u ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, zpow_add, ih, Finset.prod_insert ha]

/-- **Exact Unit-Product Factorization**:
Over ANY commutative ring `R`, any product `∏_k u_k ^ (q_k.evalZ dim z)` factors identically
through the universal quadratic basis `univBasisQF dim` as
`∏_{r : Fin r₀} (∏_k u_k ^ c_{k,r}) ^ (B_r.evalZ dim z)`! -/
theorem prod_unit_zpow_factorize {R : Type*} [CommRing R] {dim : ℕ}
    (terms : List (Rˣ × QuadFormData)) (z : Fin dim → ℤ) :
    (terms.map fun t => (t.1 ^ (t.2.evalZ dim z) : Rˣ)).prod =
      ∏ r : Fin (univBasisQF dim).length,
        ((terms.map fun t => (t.1 ^ ((quadBasisCoeffs dim t.2).getD r.val 0) : Rˣ)).prod) ^
          (((univBasisQF dim)[r.val]'r.isLt).evalZ dim z) := by
  induction terms with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, ih, mul_zpow, Finset.prod_mul_distrib]
    congr 1
    rw [quad_evalZ_eq_sum_univBasis dim a.2 z, unit_zpow_sum]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [zpow_mul]

/-- **Shifted-Node Folding Identity (`shifted_node_eval_eq_shiftedGroupPoly`)**:
At any unit scalar `lam : Rˣ`, folding `lam ^ (cE r)` into the shifted polynomial evaluations
`U_r(lam) * lam ^ (cE r)` and `U'_r(lam) * lam ^ (-cE r)` cancels all `J₀` powers of `lam`
identically and equals `lam ^ (∑ r, cE r * P r).toNat * ∏ r, (U_r.eval lam)^(P r + J₀).toNat * (U'_r.eval lam)^J₀`
whenever `0 ≤ ∑ r, cE r * P r` and `∀ r, -(J₀ : ℤ) ≤ P r`! -/
theorem shifted_node_eval_eq_shiftedGroupPoly {R : Type*} [CommRing R] {r₀ J₀ : ℕ}
    (lam : Rˣ) (U U' : Fin r₀ → R[X]) (cE P : Fin r₀ → ℤ)
    (hP : ∀ r, -(J₀ : ℤ) ≤ P r) (hE : 0 ≤ ∑ r : Fin r₀, cE r * P r) :
    (∏ r : Fin r₀,
      ((U r).eval lam.val * (lam ^ cE r : Rˣ).val) ^ (P r + (J₀ : ℤ)).toNat *
      ((U' r).eval lam.val * (lam ^ (-cE r) : Rˣ).val) ^ J₀) =
    lam.val ^ (∑ r : Fin r₀, cE r * P r).toNat *
      ∏ r : Fin r₀, (U r).eval lam.val ^ (P r + (J₀ : ℤ)).toNat * (U' r).eval lam.val ^ J₀ := by
  have hterm : ∀ r : Fin r₀,
      ((U r).eval lam.val * (lam ^ cE r : Rˣ).val) ^ (P r + (J₀ : ℤ)).toNat *
      ((U' r).eval lam.val * (lam ^ (-cE r) : Rˣ).val) ^ J₀ =
      (lam ^ (cE r * P r) : Rˣ).val *
        ((U r).eval lam.val ^ (P r + (J₀ : ℤ)).toNat * (U' r).eval lam.val ^ J₀) := by
    intro r
    rw [mul_pow, mul_pow]
    have hlam : ((lam ^ cE r : Rˣ).val ^ (P r + (J₀ : ℤ)).toNat) *
        ((lam ^ (-cE r) : Rˣ).val ^ J₀) = (lam ^ (cE r * P r) : Rˣ).val := by
      have h1 : ((lam ^ cE r : Rˣ).val ^ (P r + (J₀ : ℤ)).toNat) =
          (((lam ^ cE r : Rˣ) ^ ((P r + (J₀ : ℤ)).toNat : ℤ) : Rˣ).val) := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val]
      have h2 : ((lam ^ (-cE r) : Rˣ).val ^ J₀) =
          (((lam ^ (-cE r) : Rˣ) ^ (J₀ : ℤ) : Rˣ).val) := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val]
      rw [h1, h2, ← Units.val_mul, ← zpow_mul, ← zpow_mul, ← zpow_add]
      congr 2
      have hnn : 0 ≤ P r + (J₀ : ℤ) := by linarith [hP r]
      rw [Int.toNat_of_nonneg hnn]
      ring
    calc ((U r).eval lam.val ^ (P r + (J₀ : ℤ)).toNat * (lam ^ cE r : Rˣ).val ^ (P r + (J₀ : ℤ)).toNat) *
          ((U' r).eval lam.val ^ J₀ * (lam ^ (-cE r) : Rˣ).val ^ J₀)
        = ((lam ^ cE r : Rˣ).val ^ (P r + (J₀ : ℤ)).toNat * (lam ^ (-cE r) : Rˣ).val ^ J₀) *
            ((U r).eval lam.val ^ (P r + (J₀ : ℤ)).toNat * (U' r).eval lam.val ^ J₀) := by ring
      _ = _ := by rw [hlam]
  rw [Finset.prod_congr rfl (fun r _ => hterm r), Finset.prod_mul_distrib]
  congr 1
  have hsum : (∑ r : Fin r₀, cE r * P r) = (((∑ r : Fin r₀, cE r * P r).toNat : ℕ) : ℤ) :=
    (Int.toNat_of_nonneg hE).symm
  calc (∏ r : Fin r₀, (lam ^ (cE r * P r) : Rˣ).val)
      = ((∏ r : Fin r₀, (lam ^ (cE r * P r) : Rˣ)) : Rˣ).val :=
          (map_prod (Units.coeHom R) (fun r : Fin r₀ => (lam ^ (cE r * P r) : Rˣ)) Finset.univ).symm
    _ = ((lam ^ (∑ r : Fin r₀, cE r * P r) : Rˣ).val) := by rw [unit_zpow_sum]
    _ = ((lam ^ (((∑ r : Fin r₀, cE r * P r).toNat : ℕ) : ℤ) : Rˣ).val) := by rw [← hsum]
    _ = lam.val ^ (∑ r : Fin r₀, cE r * P r).toNat := by rw [zpow_natCast, Units.val_pow_eq_pow_val]

end UnivBasis

/-! ## Section 2: Sphere-Group Affine Vectors & Exact `QuadFormData` Exponents -/

section SphereExponents

/-- Sum of a list of `AffForm`s of dimension `dim`. -/
def affSum (dim : ℕ) (xs : List AffForm) : AffForm :=
  xs.foldl (affAdd dim) (affZero dim)

lemma affSum_evalZ (dim : ℕ) (xs : List AffForm) (z : Fin dim → ℤ) :
    (affSum dim xs).evalZ dim z = (xs.map fun a => a.evalZ dim z).sum := by
  unfold affSum
  have hfold : ∀ (l : List AffForm) (init : AffForm),
      (l.foldl (affAdd dim) init).evalZ dim z =
        init.evalZ dim z + (l.map fun a => a.evalZ dim z).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, affAdd_evalZ]
      ring
  rw [hfold, affZero_evalZ, zero_add]

/-- Subtract two `QuadFormData`s: `p - q = p + (-1) * q`. -/
def quadSub (dim : ℕ) (p q : QuadFormData) : QuadFormData :=
  quadAdd dim p (quadScale dim (-1) q)

lemma quadSub_evalZ (dim : ℕ) (p q : QuadFormData) (z : Fin dim → ℤ) :
    (quadSub dim p q).evalZ dim z = p.evalZ dim z - q.evalZ dim z := by
  unfold quadSub
  rw [quadAdd_evalZ, quadScale_evalZ]
  ring

private lemma sum_fin_restrict {k₀ dim : ℕ} (hk₀ : k₀ ≤ dim) (f : Fin dim → ℤ)
    (hf : ∀ i : Fin dim, k₀ ≤ i.val → f i = 0) :
    (∑ i : Fin dim, f i) = ∑ j : Fin k₀, f ⟨j.val, by omega⟩ := by
  rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin dim => i.val < k₀) Finset.univ)]
  · refine Finset.sum_bij (fun (i : Fin dim) (hi : i ∈ Finset.univ.filter fun i : Fin dim => i.val < k₀) =>
        (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k₀))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun _ _ => rfl)
  · intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact hf i hi

/-- `AffForm` version of `CurveNetBridge.rawOrdVec` on `Fin dim → ℤ`
(depends ONLY on sphere variables `0 .. k₀ - 1`). -/
def rawOrdVecAff (dim a d g B Y k₀ : ℕ) (center : ℤ) (isLog : Bool)
    (A_q : ℕ) (c₀ : ℤ) (idx : Fin (sphereCols a d g)) : AffForm :=
  let M₁ := e1Cols a d g
  let α : Fin d → ℕ := baseNatDigits Y d A_q
  let γ : Fin (2 * a + 4) → ℤ := signedBaseDigits B (2 * a + 4) center
  if idx.val < M₁ then
    let m := idx.val
    let constPart : ℤ :=
      (if m = 0 then c₀ else 0) +
      ∑ r : Fin d, ∑ j : Fin (2 * a + 4), if g * r.val + j.val = m then (α r : ℤ) * γ j else 0
    let coeffs : List ℤ := List.ofFn fun i : Fin dim =>
      if i.val < k₀ then
        ∑ r : Fin d, if g * r.val + i.val = m then (α r : ℤ) else 0
      else 0
    ⟨constPart, coeffs⟩
  else
    let r := idx.val - M₁
    let c : ℤ := if isLog then (if h : r < d then -((α ⟨r, h⟩ : ℤ)) else 0) else 0
    affConst dim c

lemma rawOrdVecAff_evalZ {dim a d g B Y k₀ : ℕ} (hk₀ : k₀ ≤ dim) (center : ℤ) (isLog : Bool)
    (A_q : ℕ) (c₀ : ℤ) (idx : Fin (sphereCols a d g)) (z : Fin dim → ℤ) :
    (rawOrdVecAff dim a d g B Y k₀ center isLog A_q c₀ idx).evalZ dim z =
      rawOrdVec a d g B Y k₀ center isLog A_q c₀ (fun j : Fin k₀ => z ⟨j.val, by omega⟩) idx := by
  unfold rawOrdVecAff rawOrdVec
  dsimp only
  by_cases hlt : idx.val < e1Cols a d g
  · rw [if_pos hlt, if_pos hlt]
    unfold AffForm.evalZ
    dsimp only
    congr 1
    have hcoeff : ∀ i : Fin dim,
        (List.ofFn fun i : Fin dim =>
          if i.val < k₀ then ∑ r : Fin d, if g * r.val + i.val = idx.val then (baseNatDigits Y d A_q r : ℤ) else 0
          else 0).getD i.val 0 =
        if i.val < k₀ then ∑ r : Fin d, if g * r.val + i.val = idx.val then (baseNatDigits Y d A_q r : ℤ) else 0
        else 0 := fun i => by simp [List.getD_eq_getElem?_getD, i.isLt]
    simp_rw [hcoeff]
    rw [sum_fin_restrict hk₀ _ (fun i hi => by simp [show ¬ i.val < k₀ by omega])]
    have hsimp : ∀ j : Fin k₀,
        (if j.val < k₀ then ∑ r : Fin d, if g * r.val + j.val = idx.val then (baseNatDigits Y d A_q r : ℤ) else 0 else 0) *
          z ⟨j.val, by omega⟩ =
        ∑ r : Fin d, if g * r.val + j.val = idx.val then (baseNatDigits Y d A_q r : ℤ) * z ⟨j.val, by omega⟩ else 0 := by
      intro j
      rw [if_pos j.isLt, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    simp_rw [hsimp]
    rw [Finset.sum_comm]
  · rw [if_neg hlt, if_neg hlt, affConst_evalZ]

/-- `AffForm` version of `CurveNetBridge.rawQuotVec` on `Fin dim → ℤ`. -/
def rawQuotVecAff (dim a d g B k₀ : ℕ) (center : ℤ) (isLog : Bool)
    (r : Fin d) (idx : Fin (sphereCols a d g)) : AffForm :=
  let M₁ := e1Cols a d g
  let γ : Fin (2 * a + 4) → ℤ := signedBaseDigits B (2 * a + 4) center
  if idx.val < M₁ then
    let m := idx.val
    let cPart : ℤ :=
      ∑ j : Fin (2 * a + 4), if g * r.val + j.val = m then γ j else 0
    let coeffs : List ℤ := List.ofFn fun i : Fin dim =>
      if i.val < k₀ ∧ g * r.val + i.val = m then 1 else 0
    ⟨cPart, coeffs⟩
  else
    affConst dim (if isLog ∧ idx.val - M₁ = r.val then -1 else 0)

lemma rawQuotVecAff_evalZ {dim a d g B k₀ : ℕ} (hk₀ : k₀ ≤ dim) (center : ℤ) (isLog : Bool)
    (r : Fin d) (idx : Fin (sphereCols a d g)) (z : Fin dim → ℤ) :
    (rawQuotVecAff dim a d g B k₀ center isLog r idx).evalZ dim z =
      rawQuotVec a d g B k₀ center isLog r (fun j : Fin k₀ => z ⟨j.val, by omega⟩) idx := by
  unfold rawQuotVecAff rawQuotVec
  dsimp only
  by_cases hlt : idx.val < e1Cols a d g
  · rw [if_pos hlt, if_pos hlt]
    unfold AffForm.evalZ
    dsimp only
    congr 1
    have hcoeff : ∀ i : Fin dim,
        (List.ofFn fun i : Fin dim => if i.val < k₀ ∧ g * r.val + i.val = idx.val then (1 : ℤ) else 0).getD i.val 0 =
        if i.val < k₀ ∧ g * r.val + i.val = idx.val then (1 : ℤ) else 0 :=
      fun i => by simp [List.getD_eq_getElem?_getD, i.isLt]
    simp_rw [hcoeff]
    rw [sum_fin_restrict hk₀ _ (fun i hi => by simp [show ¬ i.val < k₀ by omega])]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.isLt]
  · rw [if_neg hlt, if_neg hlt, affConst_evalZ]

/-- `AffForm` version of `CurveNetBridge.compensate`. -/
def compensateAff (dim : ℕ) {s : ℕ} (sh : Fin s → ℕ) (v : Fin s → AffForm) (i : Fin s) : AffForm :=
  if i.val = 0 then
    affSub dim (v i) (affSum dim ((List.finRange s).map fun j => affScale dim (sh j : ℤ) (v j)))
  else v i

lemma compensateAff_evalZ (dim : ℕ) {s : ℕ} (sh : Fin s → ℕ) (v : Fin s → AffForm)
    (i : Fin s) (z : Fin dim → ℤ) :
    (compensateAff dim sh v i).evalZ dim z =
      compensate sh (fun k => (v k).evalZ dim z) i := by
  unfold compensateAff compensate
  split_ifs with h0
  · rw [affSub_evalZ, affSum_evalZ, List.map_map, ← Fin.sum_univ_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  · rfl

/-- `AffForm` version of `CurveNetBridgePT.sphereOrdVec`. -/
def sphereOrdVecAff (dim a d g B Y k₀ : ℕ) (sh : Fin (sphereCols a d g) → ℕ)
    (center : ℤ) (isLog : Bool) (A_q : ℕ) (c₀ : ℤ) : Fin (sphereCols a d g) → AffForm :=
  compensateAff dim sh (rawOrdVecAff dim a d g B Y k₀ center isLog A_q c₀)

lemma sphereOrdVecAff_evalZ {dim a d g B Y k₀ : ℕ} (hk₀ : k₀ ≤ dim)
    (sh : Fin (sphereCols a d g) → ℕ) (center : ℤ) (isLog : Bool) (A_q : ℕ) (c₀ : ℤ)
    (z : Fin dim → ℤ) (i : Fin (sphereCols a d g)) :
    (sphereOrdVecAff dim a d g B Y k₀ sh center isLog A_q c₀ i).evalZ dim z =
      sphereOrdVec a d g B Y k₀ sh center isLog A_q c₀ (fun j : Fin k₀ => z ⟨j.val, by omega⟩) i := by
  unfold sphereOrdVecAff sphereOrdVec
  rw [compensateAff_evalZ]
  congr 1; funext k
  exact rawOrdVecAff_evalZ hk₀ center isLog A_q c₀ k z

/-- `AffForm` version of `CurveNetBridgePT.sphereQuotVec`. -/
def sphereQuotVecAff (dim a d g B k₀ : ℕ) (sh : Fin (sphereCols a d g) → ℕ)
    (center : ℤ) (isLog : Bool) (r : Fin d) : Fin (sphereCols a d g) → AffForm :=
  compensateAff dim sh (rawQuotVecAff dim a d g B k₀ center isLog r)

lemma sphereQuotVecAff_evalZ {dim a d g B k₀ : ℕ} (hk₀ : k₀ ≤ dim)
    (sh : Fin (sphereCols a d g) → ℕ) (center : ℤ) (isLog : Bool) (r : Fin d)
    (z : Fin dim → ℤ) (i : Fin (sphereCols a d g)) :
    (sphereQuotVecAff dim a d g B k₀ sh center isLog r i).evalZ dim z =
      sphereQuotVec a d g B k₀ sh center isLog r (fun j : Fin k₀ => z ⟨j.val, by omega⟩) i := by
  unfold sphereQuotVecAff sphereQuotVec
  rw [compensateAff_evalZ]
  congr 1; funext k
  exact rawQuotVecAff_evalZ hk₀ center isLog r k z

/-! ### 2.1 `QuadFormData` Builders for `ECIdentity.Scales` (`A`, `B`, `D`) -/

/-- `QuadFormData` for `ECIdentity.Scales.A v i = 2 * v_i^2 - v_i * ∑_j v_j`. -/
def scaleAQF (dim : ℕ) {s : ℕ} (v : Fin s → AffForm) (i : Fin s) : QuadFormData :=
  let vsum := affSum dim ((List.finRange s).map v)
  quadSub dim (quadScale dim 2 (affSqToQuad dim (v i))) (affMulToQuad dim (v i) vsum)

lemma scaleAQF_evalZ (dim : ℕ) {s : ℕ} (v : Fin s → AffForm) (i : Fin s) (z : Fin dim → ℤ) :
    (scaleAQF dim v i).evalZ dim z = ECIdentity.Scales.A (fun k => (v k).evalZ dim z) i := by
  unfold scaleAQF ECIdentity.Scales.A
  rw [quadSub_evalZ, quadScale_evalZ, affSqToQuad_evalZ, affMulToQuad_evalZ, affSum_evalZ,
    List.map_map, ← Fin.sum_univ_def]
  simp

/-- `QuadFormData` for `ECIdentity.Scales.B v i j = v_i * v_j` (when `i < j`). -/
def scaleBQF (dim : ℕ) {s : ℕ} (v : Fin s → AffForm) (i j : Fin s) : QuadFormData :=
  if i < j then affMulToQuad dim (v i) (v j) else quadZero dim

lemma scaleBQF_evalZ (dim : ℕ) {s : ℕ} (v : Fin s → AffForm) (i j : Fin s) (z : Fin dim → ℤ) :
    (scaleBQF dim v i j).evalZ dim z = ECIdentity.Scales.B (fun k => (v k).evalZ dim z) i j := by
  unfold scaleBQF ECIdentity.Scales.B
  split_ifs with h
  · exact affMulToQuad_evalZ dim (v i) (v j) z
  · exact quadZero_evalZ dim z

/-- `QuadFormData` for `ECIdentity.Scales.D v = ∑_i A v i + ∑_{i < j} B v i j`. -/
def scaleDQF (dim : ℕ) {s : ℕ} (v : Fin s → AffForm) : QuadFormData :=
  quadAdd dim
    (quadSum dim ((List.finRange s).map fun i => scaleAQF dim v i))
    (quadSum dim ((upperPairs s).map fun p => scaleBQF dim v p.1 p.2))

lemma upperPairs_sum_eq {s : ℕ} (f : Fin s → Fin s → ℤ) :
    ((upperPairs s).map fun p => f p.1 p.2).sum =
      ∑ i : Fin s, ∑ j : Fin s, if i < j then f i j else 0 := by
  unfold upperPairs
  have hflat : ∀ (l : List (Fin s)) (g : Fin s → List ℤ),
      (l.flatMap g).sum = (l.map fun i => (g i).sum).sum := by
    intro l g
    induction l with
    | nil => simp
    | cons a rest ih => simp [List.flatMap_cons, List.sum_append, ih]
  rw [List.map_flatMap, hflat, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.map_map]
  simp only [Function.comp_def]
  have hfil : ∀ (l : List (Fin s)) (p : Fin s → Bool) (h : Fin s → ℤ),
      ((l.filter p).map h).sum = (l.map fun x => if p x then h x else 0).sum := by
    intro l p h
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hp : p a <;> simp [ih]
  rw [hfil (List.finRange s) (fun j => decide (i.val < j.val)) (fun j => f i j), ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : i < j
  · have : i.val < j.val := hlt
    simp [hlt, this]
  · have : ¬ i.val < j.val := hlt
    simp [hlt, this]

lemma scaleDQF_evalZ (dim : ℕ) {s : ℕ} (v : Fin s → AffForm) (z : Fin dim → ℤ) :
    (scaleDQF dim v).evalZ dim z = ECIdentity.Scales.D (fun k => (v k).evalZ dim z) := by
  unfold scaleDQF ECIdentity.Scales.D
  rw [quadAdd_evalZ, quadSum_evalZ, quadSum_evalZ, List.map_map, List.map_map]
  simp only [Function.comp_def]
  rw [← Fin.sum_univ_def, upperPairs_sum_eq (fun i j => (scaleBQF dim v i j).evalZ dim z)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => scaleAQF_evalZ dim v i z
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [scaleBQF_evalZ]
    unfold ECIdentity.Scales.B
    split_ifs <;> rfl

/-! ### 2.2 Generic Group Exponent Forms (`groupTExpQF`, `groupUnitExps`) & Exact Identity -/

/-- Exact `t`-exponent `QuadFormData` for a `GroupSpec`:
`E(z) = ∑_{μ < h₀} C(l_μ, 2) + ∑_{ν < σ.length} (C(l_ν, 2) + C(-ν_ν, 2) + ν_ν * k_ν)`. -/
def groupTExpQF (G : GroupSpec) : QuadFormData :=
  let ordTerms := (List.range G.h₀).map fun μ =>
    affChoose2ToQuad G.dim (G.coordAff μ)
  let coneTerms := (List.range G.σ.length).map fun ν =>
    let (lA, nuA, kA) := G.coneTripleAff ν
    quadAdd G.dim
      (quadAdd G.dim (affChoose2ToQuad G.dim lA) (affChoose2ToQuad G.dim (affNeg G.dim nuA)))
      (affMulToQuad G.dim nuA kA)
  quadAdd G.dim (quadSum G.dim ordTerms) (quadSum G.dim coneTerms)

lemma degree_eq_choose2 (l : ℤ) : (ECIdentity.Duplication.degree l : ℤ) = l * (l - 1) / 2 := by
  have h2 := ECIdentity.Duplication.twice_degree l
  have h2c := ECIdentity.Scales.twice_chooseTwo l
  unfold ECIdentity.Scales.chooseTwo at h2c
  omega

/-- For any `z : Fin G.dim → ℤ`, `groupTExpQF G` evaluates to the exact integer degree sum;
and whenever the sector indicator `secInd z ≠ 0`, `0 ≤ (groupTExpQF G).evalZ G.dim z` AND
its `.toNat` equals `∑_{μ < h₀} degree l_μ + ∑_{ν < σ.length} coneDegree l_ν ν_ν k_ν`! -/
theorem groupTExpQF_evalZ_and_nonneg (G : GroupSpec) (hK : 0 < G.K_deg) (z : Fin G.dim → ℤ) :
    (groupTExpQF G).evalZ G.dim z =
      (∑ μ : Fin G.h₀, (ECIdentity.Duplication.degree ((G.coordAff μ.val).evalZ G.dim z) : ℤ)) +
      (∑ ν : Fin G.σ.length,
        let (lA, nuA, kA) := G.coneTripleAff ν.val
        let l := lA.evalZ G.dim z
        let nv := nuA.evalZ G.dim z
        let k := kA.evalZ G.dim z
        (ECIdentity.Duplication.degree l : ℤ) + (ECIdentity.Duplication.degree (-nv) : ℤ) + nv * k) ∧
    ((∏ ν : Fin G.σ.length,
        let (_, nuA, kA) := G.coneTripleAff ν.val
        match G.σ[ν.val]'ν.isLt with
        | .front => if 0 ≤ kA.evalZ G.dim z then (1 : ℤ) else 0
        | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc (nuA.evalZ G.dim z) (kA.evalZ G.dim z)) ≠ 0 →
      0 ≤ (groupTExpQF G).evalZ G.dim z ∧
      ((groupTExpQF G).evalZ G.dim z).toNat =
        (∑ μ : Fin G.h₀, ECIdentity.Duplication.degree ((G.coordAff μ.val).evalZ G.dim z)) +
        (∑ ν : Fin G.σ.length,
          let (lA, nuA, kA) := G.coneTripleAff ν.val
          ECIdentity.Cone.coneDegree (lA.evalZ G.dim z) (nuA.evalZ G.dim z) (kA.evalZ G.dim z))) := by
  have hlist_range : ∀ (n : ℕ) (f : ℕ → ℤ), ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
    intro n f
    rw [Fin.sum_univ_def, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  have heval : (groupTExpQF G).evalZ G.dim z =
      (∑ μ : Fin G.h₀, (ECIdentity.Duplication.degree ((G.coordAff μ.val).evalZ G.dim z) : ℤ)) +
      (∑ ν : Fin G.σ.length,
        let (lA, nuA, kA) := G.coneTripleAff ν.val
        let l := lA.evalZ G.dim z
        let nv := nuA.evalZ G.dim z
        let k := kA.evalZ G.dim z
        (ECIdentity.Duplication.degree l : ℤ) + (ECIdentity.Duplication.degree (-nv) : ℤ) + nv * k) := by
    unfold groupTExpQF
    dsimp only
    rw [quadAdd_evalZ, quadSum_evalZ, quadSum_evalZ, List.map_map, List.map_map,
      hlist_range, hlist_range]
    congr 1
    · refine Finset.sum_congr rfl fun μ _ => ?_
      simp only [Function.comp_def, affChoose2ToQuad_evalZ, degree_eq_choose2]
    · refine Finset.sum_congr rfl fun ν _ => ?_
      dsimp only [Function.comp_def]
      rw [quadAdd_evalZ, quadAdd_evalZ, affChoose2ToQuad_evalZ, affChoose2ToQuad_evalZ,
        affMulToQuad_evalZ, degree_eq_choose2, degree_eq_choose2]
      have hneg : (affNeg G.dim (G.coneTripleAff ν.val).2.1).evalZ G.dim z =
          -((G.coneTripleAff ν.val).2.1.evalZ G.dim z) := by
        unfold affNeg AffForm.evalZ
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt, ↓reduceDIte,
          Option.getD_some, neg_mul, Finset.sum_neg_distrib]
        ring
      rw [hneg]
  refine ⟨heval, fun hsec => ?_⟩
  have hBpos : (0 : ℤ) < (G.B : ℤ) := by unfold GroupSpec.B; positivity
  have hprod_nn : ∀ ν : Fin G.σ.length,
      0 ≤ (G.coneTripleAff ν.val).2.1.evalZ G.dim z * (G.coneTripleAff ν.val).2.2.evalZ G.dim z := by
    intro ν
    have hfac_ne : (match G.σ[ν.val]'ν.isLt with
        | .front => if 0 ≤ (G.coneTripleAff ν.val).2.2.evalZ G.dim z then (1 : ℤ) else 0
        | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc
            ((G.coneTripleAff ν.val).2.1.evalZ G.dim z) ((G.coneTripleAff ν.val).2.2.evalZ G.dim z)) ≠ 0 := by
      intro h0
      exact hsec (Finset.prod_eq_zero (Finset.mem_univ ν) h0)
    cases hσ : G.σ[ν.val]'ν.isLt with
    | front =>
      have htri : (G.coneTripleAff ν.val).2.1 = affZero G.dim := by
        unfold GroupSpec.coneTripleAff
        rw [List.getElem?_eq_getElem ν.isLt, hσ]
      rw [htri, affZero_evalZ, zero_mul]
    | middle j =>
      rw [hσ] at hfac_ne
      unfold sectorIndicator at hfac_ne
      have hB1 : (1 : ℤ) ≤ (G.B : ℤ) := by omega
      have hXpos : (0 : ℤ) < (G.B : ℤ) ^ j.val := pow_pos hBpos _
      have hXY : (G.B : ℤ) ^ j.val ≤ (G.B : ℤ) ^ (j.val + 1) := by
        rw [pow_succ]; nlinarith
      have hq := ECIdentity.Sector.between_sign (by omega : (0 : ℤ) < (G.K_deg : ℤ)) hXpos hXY hfac_ne
      exact ECIdentity.Cone.product_nonnegative (hq ▸ hfac_ne)
    | back =>
      rw [hσ] at hfac_ne
      unfold sectorIndicator at hfac_ne
      have hYpos : (0 : ℤ) < (G.B : ℤ) ^ G.g := pow_pos hBpos _
      have hq := ECIdentity.Sector.back_sign (by omega : (0 : ℤ) < (G.K_deg : ℤ)) hYpos hfac_ne
      exact ECIdentity.Cone.product_nonnegative (hq ▸ hfac_ne)
  have hcast : (groupTExpQF G).evalZ G.dim z =
      (((∑ μ : Fin G.h₀, ECIdentity.Duplication.degree ((G.coordAff μ.val).evalZ G.dim z)) +
        (∑ ν : Fin G.σ.length,
          let (lA, nuA, kA) := G.coneTripleAff ν.val
          ECIdentity.Cone.coneDegree (lA.evalZ G.dim z) (nuA.evalZ G.dim z) (kA.evalZ G.dim z)) : ℕ) : ℤ) := by
    rw [heval, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    unfold ECIdentity.Cone.coneDegree
    rw [Nat.cast_add, Nat.cast_add, Int.toNat_of_nonneg (hprod_nn ν)]
  rw [hcast]
  exact ⟨Nat.cast_nonneg _, Int.toNat_natCast _⟩

/-- Exact list of unit exponent `QuadFormData`s for a `GroupSpec`, ordinary affine vectors
`ordVecs` (length `G.h₀`), and quotient pairs `quotVecs = (b_ν, v_ν)` (length `G.σ.length`).
Order of entries (length `2 + 2 * s + (upperPairs s).length`):
- `[0]`: `g`
- `[1]`: `lam` (`-G.σ.length`)
- `[2 .. 2 + s - 1]`: `U i` (`i : Fin s`)
- `[2 + s .. 2 + 2*s - 1]`: `X_rat i = b_col.x i * (A.x i)⁻¹` (`i : Fin s`)
- `[2 + 2*s ..]`: `Y_rat i j = b_col.y i j * (A.y i j)⁻¹` (`(i, j) ∈ upperPairs s`) -/
def groupUnitExpQFs {s : ℕ} (G : GroupSpec)
    (ordVecs : Fin G.h₀ → Fin s → AffForm)
    (quotVecs : Fin G.σ.length → ℕ × (Fin s → AffForm)) : List QuadFormData :=
  let q_g : QuadFormData :=
    quadAdd G.dim
      (quadSum G.dim ((List.finRange G.h₀).map fun μ =>
        quadSub G.dim (scaleDQF G.dim (ordVecs μ)) (quadConst G.dim 1)))
      (quadSum G.dim ((List.finRange G.σ.length).map fun ν =>
        let b : ℤ := ((quotVecs ν).1 : ℤ)
        quadScale G.dim (b ^ 2 - 1) (scaleDQF G.dim (quotVecs ν).2)))
  let q_lam : QuadFormData := quadConst G.dim (-(G.σ.length : ℤ))
  let q_U : List QuadFormData := (List.finRange s).map fun i =>
    quadAdd G.dim
      (quadSum G.dim ((List.finRange G.h₀).map fun μ =>
        quadAdd G.dim
          (affChoose2ToQuad G.dim (ordVecs μ i))
          (affMulToQuad G.dim (G.coordAff μ.val) (ordVecs μ i))))
      (quadSum G.dim ((List.finRange G.σ.length).map fun ν =>
        let b : ℤ := ((quotVecs ν).1 : ℤ)
        let (lA, _, kA) := G.coneTripleAff ν.val
        let argA := affAdd G.dim (affScale G.dim b lA) kA
        quadAdd G.dim
          (quadSub G.dim
            (affChoose2ToQuad G.dim (affScale G.dim b ((quotVecs ν).2 i)))
            (affChoose2ToQuad G.dim ((quotVecs ν).2 i)))
          (affMulToQuad G.dim argA ((quotVecs ν).2 i))))
  let q_Xrat : List QuadFormData := (List.finRange s).map fun i =>
    quadAdd G.dim
      (quadSum G.dim ((List.finRange G.h₀).map fun μ => scaleAQF G.dim (ordVecs μ) i))
      (quadSum G.dim ((List.finRange G.σ.length).map fun ν =>
        let b : ℤ := ((quotVecs ν).1 : ℤ)
        quadScale G.dim (b ^ 2 - 1) (scaleAQF G.dim (quotVecs ν).2 i)))
  let q_Yrat : List QuadFormData := (upperPairs s).map fun p =>
    quadAdd G.dim
      (quadSum G.dim ((List.finRange G.h₀).map fun μ => scaleBQF G.dim (ordVecs μ) p.1 p.2))
      (quadSum G.dim ((List.finRange G.σ.length).map fun ν =>
        let b : ℤ := ((quotVecs ν).1 : ℤ)
        quadScale G.dim (b ^ 2 - 1) (scaleBQF G.dim (quotVecs ν).2 p.1 p.2)))
  q_g :: q_lam :: (q_U ++ q_Xrat ++ q_Yrat)

/-- Concrete unit list matching `groupUnitExpQFs` in the exact same order! -/
def groupUnitList {R : Type*} [CommRing R] {s : ℕ}
    (g_u lam_u : Rˣ) (U_u Xr_u : Fin s → Rˣ) (Yr_u : Fin s → Fin s → Rˣ) : List Rˣ :=
  g_u :: lam_u ::
    (((List.finRange s).map U_u) ++
     ((List.finRange s).map Xr_u) ++
     ((upperPairs s).map fun p => Yr_u p.1 p.2))

lemma groupUnitExpQFs_length {s : ℕ} (G : GroupSpec)
    (ordVecs : Fin G.h₀ → Fin s → AffForm)
    (quotVecs : Fin G.σ.length → ℕ × (Fin s → AffForm)) :
    (groupUnitExpQFs G ordVecs quotVecs).length = 2 + 2 * s + (upperPairs s).length := by
  unfold groupUnitExpQFs
  simp only [List.length_cons, List.length_append, List.length_map, List.length_finRange]
  omega

lemma groupUnitList_length {R : Type*} [CommRing R] {s : ℕ}
    (g_u lam_u : Rˣ) (U_u Xr_u : Fin s → Rˣ) (Yr_u : Fin s → Fin s → Rˣ) :
    (groupUnitList g_u lam_u U_u Xr_u Yr_u).length = 2 + 2 * s + (upperPairs s).length := by
  unfold groupUnitList
  simp only [List.length_cons, List.length_append, List.length_map, List.length_finRange]
  omega

/-- **Exact Unit-Exponent Identity (`groupUnitExp_prod_eq`)**:
Over ANY commutative ring `R`, pairing `groupUnitList g lam U X_rat Y_rat` with
`groupUnitExpQFs G ordVecs quotVecs` reproduces the EXACT product of
- `thetaScale (v_μ) g U x y * b_col.J (v_μ) * (argument (v_μ) U) ^ l_μ` over `μ : Fin G.h₀`, and
- `quotientScale b_ν (v_ν) g U x y * (b_col.J (v_ν)) ^ (b_ν^2 - 1) * lam⁻¹ * (argument (v_ν) U) ^ (b_ν * l_ν + k_ν)`
  over `ν : Fin G.σ.length`!! -/
theorem groupUnitExp_prod_eq {R : Type*} [CommRing R] {s : ℕ}
    (G : GroupSpec)
    (ordVecs : Fin G.h₀ → Fin s → AffForm)
    (quotVecs : Fin G.σ.length → ℕ × (Fin s → AffForm))
    (g_u lam_u : Rˣ) (U_u Ax_u bx_u : Fin s → Rˣ) (Ay_u by_u : Fin s → Fin s → Rˣ)
    (z : Fin G.dim → ℤ) :
    let Xr_u : Fin s → Rˣ := fun i => bx_u i * (Ax_u i)⁻¹
    let Yr_u : Fin s → Fin s → Rˣ := fun i j => by_u i j * (Ay_u i j)⁻¹
    let terms := List.zip (groupUnitList g_u lam_u U_u Xr_u Yr_u) (groupUnitExpQFs G ordVecs quotVecs)
    (terms.map fun t => (t.1 ^ (t.2.evalZ G.dim z) : Rˣ)).prod =
      (∏ μ : Fin G.h₀,
        let v : Fin s → ℤ := fun i => (ordVecs μ i).evalZ G.dim z
        let l := (G.coordAff μ.val).evalZ G.dim z
        thetaScale v g_u U_u Ax_u Ay_u * mixed v bx_u by_u * argument v U_u ^ l) *
      (∏ ν : Fin G.σ.length,
        let b : ℤ := ((quotVecs ν).1 : ℤ)
        let v : Fin s → ℤ := fun i => ((quotVecs ν).2 i).evalZ G.dim z
        let argE := b * (G.coneTripleAff ν.val).1.evalZ G.dim z + (G.coneTripleAff ν.val).2.2.evalZ G.dim z
        quotientScale b v g_u U_u Ax_u Ay_u * mixed v bx_u by_u ^ (b ^ 2 - 1) *
          lam_u⁻¹ * argument v U_u ^ argE) := by
  intro Xr_u Yr_u terms
  -- Helper: zip of appended lists of equal length
  have hzip_app : ∀ (a1 a2 : List Rˣ) (b1 b2 : List QuadFormData),
      a1.length = b1.length →
      List.zip (a1 ++ a2) (b1 ++ b2) = List.zip a1 b1 ++ List.zip a2 b2 := by
    intro a1 a2 b1 b2 hl
    induction a1 generalizing b1 with
    | nil => cases b1 <;> simp_all
    | cons x xs ih =>
      cases b1 with
      | nil => simp at hl
      | cons y ys =>
        simp only [List.cons_append, List.zip_cons_cons]
        exact congrArg _ (ih ys (by simpa using hl))
  have hzip_map : ∀ {α : Type} (l : List α) (f : α → Rˣ) (g : α → QuadFormData),
      List.zip (l.map f) (l.map g) = l.map fun x => (f x, g x) := by
    intro α l f g
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  -- Expand LHS into 5 clean products: g, lam, U, Xr, Yr!
  have hlhs : (terms.map fun t => (t.1 ^ (t.2.evalZ G.dim z) : Rˣ)).prod =
      (g_u ^ ((∑ μ : Fin G.h₀, (ECIdentity.Scales.D (fun i => (ordVecs μ i).evalZ G.dim z) - 1)) +
              (∑ ν : Fin G.σ.length, (((quotVecs ν).1 : ℤ) ^ 2 - 1) *
                ECIdentity.Scales.D (fun i => ((quotVecs ν).2 i).evalZ G.dim z)))) *
      (lam_u ^ (-(G.σ.length : ℤ))) *
      ((∏ i : Fin s, U_u i ^
          ((∑ μ : Fin G.h₀,
              (chooseTwo ((ordVecs μ i).evalZ G.dim z) +
                (G.coordAff μ.val).evalZ G.dim z * (ordVecs μ i).evalZ G.dim z)) +
           (∑ ν : Fin G.σ.length,
              (chooseTwo (((quotVecs ν).1 : ℤ) * ((quotVecs ν).2 i).evalZ G.dim z) -
                chooseTwo (((quotVecs ν).2 i).evalZ G.dim z) +
                (((quotVecs ν).1 : ℤ) * (G.coneTripleAff ν.val).1.evalZ G.dim z +
                  (G.coneTripleAff ν.val).2.2.evalZ G.dim z) * ((quotVecs ν).2 i).evalZ G.dim z)))) *
       (∏ i : Fin s, Xr_u i ^
          ((∑ μ : Fin G.h₀, ECIdentity.Scales.A (fun k => (ordVecs μ k).evalZ G.dim z) i) +
           (∑ ν : Fin G.σ.length, (((quotVecs ν).1 : ℤ) ^ 2 - 1) *
              ECIdentity.Scales.A (fun k => ((quotVecs ν).2 k).evalZ G.dim z) i))) *
       (∏ i : Fin s, ∏ j : Fin s, if i < j then
          Yr_u i j ^
            ((∑ μ : Fin G.h₀, ECIdentity.Scales.B (fun k => (ordVecs μ k).evalZ G.dim z) i j) +
             (∑ ν : Fin G.σ.length, (((quotVecs ν).1 : ℤ) ^ 2 - 1) *
                ECIdentity.Scales.B (fun k => ((quotVecs ν).2 k).evalZ G.dim z) i j))
        else 1)) := by
    dsimp only [terms, groupUnitList, groupUnitExpQFs]
    rw [List.zip_cons_cons, List.zip_cons_cons, List.map_cons, List.map_cons,
      List.prod_cons, List.prod_cons]
    have hlen1 : (((List.finRange s).map U_u) ++ ((List.finRange s).map Xr_u)).length =
        (((List.finRange s).map fun i =>
          quadAdd G.dim
            (quadSum G.dim ((List.finRange G.h₀).map fun μ =>
              quadAdd G.dim
                (affChoose2ToQuad G.dim (ordVecs μ i))
                (affMulToQuad G.dim (G.coordAff μ.val) (ordVecs μ i))))
            (quadSum G.dim ((List.finRange G.σ.length).map fun ν =>
              let b : ℤ := ((quotVecs ν).1 : ℤ)
              let (lA, _, kA) := G.coneTripleAff ν.val
              let argA := affAdd G.dim (affScale G.dim b lA) kA
              quadAdd G.dim
                (quadSub G.dim
                  (affChoose2ToQuad G.dim (affScale G.dim b ((quotVecs ν).2 i)))
                  (affChoose2ToQuad G.dim ((quotVecs ν).2 i)))
                (affMulToQuad G.dim argA ((quotVecs ν).2 i))))) ++
         ((List.finRange s).map fun i =>
          quadAdd G.dim
            (quadSum G.dim ((List.finRange G.h₀).map fun μ => scaleAQF G.dim (ordVecs μ) i))
            (quadSum G.dim ((List.finRange G.σ.length).map fun ν =>
              let b : ℤ := ((quotVecs ν).1 : ℤ)
              quadScale G.dim (b ^ 2 - 1) (scaleAQF G.dim (quotVecs ν).2 i))))).length := by
      simp [List.length_append, List.length_map]
    have hlen2 : ((List.finRange s).map U_u).length =
        ((List.finRange s).map fun i =>
          quadAdd G.dim
            (quadSum G.dim ((List.finRange G.h₀).map fun μ =>
              quadAdd G.dim
                (affChoose2ToQuad G.dim (ordVecs μ i))
                (affMulToQuad G.dim (G.coordAff μ.val) (ordVecs μ i))))
            (quadSum G.dim ((List.finRange G.σ.length).map fun ν =>
              let b : ℤ := ((quotVecs ν).1 : ℤ)
              let (lA, _, kA) := G.coneTripleAff ν.val
              let argA := affAdd G.dim (affScale G.dim b lA) kA
              quadAdd G.dim
                (quadSub G.dim
                  (affChoose2ToQuad G.dim (affScale G.dim b ((quotVecs ν).2 i)))
                  (affChoose2ToQuad G.dim ((quotVecs ν).2 i)))
                (affMulToQuad G.dim argA ((quotVecs ν).2 i))))).length := by
      simp [List.length_map]
    rw [hzip_app _ _ _ _ hlen1, hzip_app _ _ _ _ hlen2,
      List.map_append, List.map_append, List.prod_append, List.prod_append,
      hzip_map, hzip_map, hzip_map, List.map_map, List.map_map, List.map_map]
    -- Helper for `Finset.prod` over `upperPairs s`
    have hupper_prod : ∀ f : Fin s → Fin s → Rˣ,
        ((upperPairs s).map fun p => f p.1 p.2).prod =
          ∏ i : Fin s, ∏ j : Fin s, if i < j then f i j else 1 := by
      intro f
      unfold upperPairs
      have hflat : ∀ (l : List (Fin s)) (g : Fin s → List Rˣ),
          (l.flatMap g).prod = (l.map fun i => (g i).prod).prod := by
        intro l g
        induction l with
        | nil => simp
        | cons a rest ih => simp [List.flatMap_cons, List.prod_append, ih]
      rw [List.map_flatMap, hflat, ← Fin.prod_univ_def]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [List.map_map]
      simp only [Function.comp_def]
      have hfil : ∀ (l : List (Fin s)) (p : Fin s → Bool) (h : Fin s → Rˣ),
          ((l.filter p).map h).prod = (l.map fun x => if p x then h x else 1).prod := by
        intro l p h
        induction l with
        | nil => simp
        | cons a rest ih =>
          simp only [List.filter_cons, List.map_cons, List.prod_cons]
          cases hp : p a <;> simp [ih]
      rw [hfil (List.finRange s) (fun j => decide (i.val < j.val)) (fun j => f i j), ← Fin.prod_univ_def]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hlt : i < j
      · have : i.val < j.val := hlt; simp [hlt, this]
      · have : ¬ i.val < j.val := hlt; simp [hlt, this]
    dsimp only
    rw [← mul_assoc]
    congr 1
    · congr 1
      · -- g exponent
        congr 1
        rw [quadAdd_evalZ, quadSum_evalZ, quadSum_evalZ, List.map_map, List.map_map,
          ← Fin.sum_univ_def, ← Fin.sum_univ_def]
        congr 1
        · refine Finset.sum_congr rfl fun μ _ => by
            simp only [Function.comp_def, quadSub_evalZ, scaleDQF_evalZ, quadConst_evalZ]
        · refine Finset.sum_congr rfl fun ν _ => by
            simp only [Function.comp_def, quadScale_evalZ, scaleDQF_evalZ]
      · -- lam exponent
        rw [quadConst_evalZ]
    · congr 1
      · congr 1
        · -- U product
          rw [← Fin.prod_univ_def]
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp only [Function.comp_def]
          congr 1
          rw [quadAdd_evalZ, quadSum_evalZ, quadSum_evalZ, List.map_map, List.map_map,
            ← Fin.sum_univ_def, ← Fin.sum_univ_def]
          congr 1
          · refine Finset.sum_congr rfl fun μ _ => by
              simp only [Function.comp_def, quadAdd_evalZ, affChoose2ToQuad_evalZ, affMulToQuad_evalZ]
              rfl
          · refine Finset.sum_congr rfl fun ν _ => by
              simp only [Function.comp_def, quadAdd_evalZ, quadSub_evalZ, affChoose2ToQuad_evalZ,
                affScale_evalZ, affMulToQuad_evalZ, affAdd_evalZ]
              rfl
        · -- Xr product
          rw [← Fin.prod_univ_def]
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp only [Function.comp_def]
          congr 1
          rw [quadAdd_evalZ, quadSum_evalZ, quadSum_evalZ, List.map_map, List.map_map,
            ← Fin.sum_univ_def, ← Fin.sum_univ_def]
          congr 1
          · refine Finset.sum_congr rfl fun μ _ => by
              simp only [Function.comp_def, scaleAQF_evalZ]
          · refine Finset.sum_congr rfl fun ν _ => by
              simp only [Function.comp_def, quadScale_evalZ, scaleAQF_evalZ]
      · -- Yr product
        simp only [Function.comp_def]
        rw [hupper_prod (fun i j => Yr_u i j ^
          (quadAdd G.dim
            (quadSum G.dim ((List.finRange G.h₀).map fun μ => scaleBQF G.dim (ordVecs μ) i j))
            (quadSum G.dim ((List.finRange G.σ.length).map fun ν =>
              quadScale G.dim (((quotVecs ν).1 : ℤ) ^ 2 - 1) (scaleBQF G.dim (quotVecs ν).2 i j)))).evalZ G.dim z)]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        split_ifs with hij
        · congr 1
          rw [quadAdd_evalZ, quadSum_evalZ, quadSum_evalZ, List.map_map, List.map_map,
            ← Fin.sum_univ_def, ← Fin.sum_univ_def]
          congr 1
          · refine Finset.sum_congr rfl fun μ _ => by
              simp only [Function.comp_def, scaleBQF_evalZ]
          · refine Finset.sum_congr rfl fun ν _ => by
              simp only [Function.comp_def, quadScale_evalZ, scaleBQF_evalZ]
        · rfl
  -- Now simplify RHS in the exact same 5-factor form and match!
  have hrhs_ord : ∀ μ : Fin G.h₀,
      let v : Fin s → ℤ := fun i => (ordVecs μ i).evalZ G.dim z
      let l := (G.coordAff μ.val).evalZ G.dim z
      thetaScale v g_u U_u Ax_u Ay_u * mixed v bx_u by_u * argument v U_u ^ l =
        g_u ^ (ECIdentity.Scales.D v - 1) *
        (∏ i : Fin s, U_u i ^ (chooseTwo (v i) + l * v i)) *
        (∏ i : Fin s, Xr_u i ^ ECIdentity.Scales.A v i) *
        (∏ i : Fin s, ∏ j : Fin s, if i < j then Yr_u i j ^ ECIdentity.Scales.B v i j else 1) := by
    intro μ v l
    unfold thetaScale argument
    have hmix : (mixed v Ax_u Ay_u)⁻¹ * mixed v bx_u by_u = mixed v Xr_u Yr_u := by
      rw [← mixed_inv, mul_comm, ← mixed_mul]
    have hmix_exp : mixed v Xr_u Yr_u =
        (∏ i : Fin s, Xr_u i ^ ECIdentity.Scales.A v i) *
        (∏ i : Fin s, ∏ j : Fin s, if i < j then Yr_u i j ^ ECIdentity.Scales.B v i j else 1) := by
      unfold mixed
      congr 1
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      by_cases h : i < j
      · simp [h]
      · simp [ECIdentity.Scales.B, h]
    have hU : (∏ i : Fin s, U_u i ^ chooseTwo (v i)) * (∏ i : Fin s, U_u i ^ v i) ^ l =
        ∏ i : Fin s, U_u i ^ (chooseTwo (v i) + l * v i) := by
      rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by rw [← zpow_mul, ← zpow_add, mul_comm (v i) l]
    calc g_u ^ (ECIdentity.Scales.D v - 1) * (∏ i : Fin s, U_u i ^ chooseTwo (v i)) *
          (mixed v Ax_u Ay_u)⁻¹ * mixed v bx_u by_u * (∏ i : Fin s, U_u i ^ v i) ^ l
        = g_u ^ (ECIdentity.Scales.D v - 1) *
          ((∏ i : Fin s, U_u i ^ chooseTwo (v i)) * (∏ i : Fin s, U_u i ^ v i) ^ l) *
          ((mixed v Ax_u Ay_u)⁻¹ * mixed v bx_u by_u) := by ac_rfl
      _ = g_u ^ (ECIdentity.Scales.D v - 1) * (∏ i : Fin s, U_u i ^ (chooseTwo (v i) + l * v i)) *
          ((∏ i : Fin s, Xr_u i ^ ECIdentity.Scales.A v i) *
           (∏ i : Fin s, ∏ j : Fin s, if i < j then Yr_u i j ^ ECIdentity.Scales.B v i j else 1)) := by
          rw [hU, hmix, hmix_exp]
      _ = _ := by ac_rfl
  have hrhs_quot : ∀ ν : Fin G.σ.length,
      let b : ℤ := ((quotVecs ν).1 : ℤ)
      let v : Fin s → ℤ := fun i => ((quotVecs ν).2 i).evalZ G.dim z
      let argE := b * (G.coneTripleAff ν.val).1.evalZ G.dim z + (G.coneTripleAff ν.val).2.2.evalZ G.dim z
      quotientScale b v g_u U_u Ax_u Ay_u * mixed v bx_u by_u ^ (b ^ 2 - 1) *
          lam_u⁻¹ * argument v U_u ^ argE =
        g_u ^ ((b ^ 2 - 1) * ECIdentity.Scales.D v) *
        lam_u⁻¹ *
        (∏ i : Fin s, U_u i ^ (chooseTwo (b * v i) - chooseTwo (v i) + argE * v i)) *
        (∏ i : Fin s, Xr_u i ^ ((b ^ 2 - 1) * ECIdentity.Scales.A v i)) *
        (∏ i : Fin s, ∏ j : Fin s, if i < j then Yr_u i j ^ ((b ^ 2 - 1) * ECIdentity.Scales.B v i j) else 1) := by
    intro ν b v argE
    unfold quotientScale argument
    have hmix : mixed v Ax_u Ay_u ^ (1 - b ^ 2) * mixed v bx_u by_u ^ (b ^ 2 - 1) =
        mixed v Xr_u Yr_u ^ (b ^ 2 - 1) := by
      rw [show (1 - b ^ 2 : ℤ) = -(b ^ 2 - 1) by ring, zpow_neg, ← inv_zpow, mul_comm,
        ← mul_zpow, ← mixed_inv, ← mixed_mul]
    have hmix_exp : mixed v Xr_u Yr_u ^ (b ^ 2 - 1) =
        (∏ i : Fin s, Xr_u i ^ ((b ^ 2 - 1) * ECIdentity.Scales.A v i)) *
        (∏ i : Fin s, ∏ j : Fin s, if i < j then Yr_u i j ^ ((b ^ 2 - 1) * ECIdentity.Scales.B v i j) else 1) := by
      unfold mixed
      rw [mul_zpow, ← Finset.prod_zpow, ← Finset.prod_zpow]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => by rw [← zpow_mul, mul_comm]
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases h : i < j
        · simp [h, ← zpow_mul, mul_comm]
        · simp [ECIdentity.Scales.B, h]
    have hU : (∏ i : Fin s, U_u i ^ (chooseTwo (b * v i) - chooseTwo (v i))) *
          (∏ i : Fin s, U_u i ^ v i) ^ argE =
        ∏ i : Fin s, U_u i ^ (chooseTwo (b * v i) - chooseTwo (v i) + argE * v i) := by
      rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by rw [← zpow_mul, ← zpow_add, mul_comm (v i) argE]
    calc g_u ^ ((b ^ 2 - 1) * ECIdentity.Scales.D v) *
          (∏ i : Fin s, U_u i ^ (chooseTwo (b * v i) - chooseTwo (v i))) *
          mixed v Ax_u Ay_u ^ (1 - b ^ 2) * mixed v bx_u by_u ^ (b ^ 2 - 1) *
          lam_u⁻¹ * (∏ i : Fin s, U_u i ^ v i) ^ argE
        = g_u ^ ((b ^ 2 - 1) * ECIdentity.Scales.D v) * lam_u⁻¹ *
          ((∏ i : Fin s, U_u i ^ (chooseTwo (b * v i) - chooseTwo (v i))) * (∏ i : Fin s, U_u i ^ v i) ^ argE) *
          (mixed v Ax_u Ay_u ^ (1 - b ^ 2) * mixed v bx_u by_u ^ (b ^ 2 - 1)) := by ac_rfl
      _ = _ := by rw [hU, hmix, hmix_exp]; ac_rfl
  rw [hlhs, Finset.prod_congr rfl (fun μ _ => hrhs_ord μ),
    Finset.prod_congr rfl (fun ν _ => hrhs_quot ν)]
  -- Commute products and combine `zpow_add` / `zpow_sum`!
  simp only [Finset.prod_mul_distrib]
  have hg_comb : g_u ^ ((∑ μ : Fin G.h₀, (ECIdentity.Scales.D (fun i => (ordVecs μ i).evalZ G.dim z) - 1)) +
        (∑ ν : Fin G.σ.length, (((quotVecs ν).1 : ℤ) ^ 2 - 1) *
          ECIdentity.Scales.D (fun i => ((quotVecs ν).2 i).evalZ G.dim z))) =
      (∏ μ : Fin G.h₀, g_u ^ (ECIdentity.Scales.D (fun i => (ordVecs μ i).evalZ G.dim z) - 1)) *
      (∏ ν : Fin G.σ.length, g_u ^ ((((quotVecs ν).1 : ℤ) ^ 2 - 1) *
        ECIdentity.Scales.D (fun i => ((quotVecs ν).2 i).evalZ G.dim z))) := by
    rw [zpow_add, unit_zpow_sum, unit_zpow_sum]
  have hlam_comb : lam_u ^ (-(G.σ.length : ℤ)) = ∏ _ν : Fin G.σ.length, lam_u⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zpow_neg, zpow_natCast, inv_pow]
  have hU_comb : (∏ i : Fin s, U_u i ^
        ((∑ μ : Fin G.h₀,
            (chooseTwo ((ordVecs μ i).evalZ G.dim z) +
              (G.coordAff μ.val).evalZ G.dim z * (ordVecs μ i).evalZ G.dim z)) +
         (∑ ν : Fin G.σ.length,
            (chooseTwo (((quotVecs ν).1 : ℤ) * ((quotVecs ν).2 i).evalZ G.dim z) -
              chooseTwo (((quotVecs ν).2 i).evalZ G.dim z) +
              (((quotVecs ν).1 : ℤ) * (G.coneTripleAff ν.val).1.evalZ G.dim z +
                (G.coneTripleAff ν.val).2.2.evalZ G.dim z) * ((quotVecs ν).2 i).evalZ G.dim z)))) =
      (∏ μ : Fin G.h₀, ∏ i : Fin s, U_u i ^
          (chooseTwo ((ordVecs μ i).evalZ G.dim z) +
            (G.coordAff μ.val).evalZ G.dim z * (ordVecs μ i).evalZ G.dim z)) *
      (∏ ν : Fin G.σ.length, ∏ i : Fin s, U_u i ^
          (chooseTwo (((quotVecs ν).1 : ℤ) * ((quotVecs ν).2 i).evalZ G.dim z) -
            chooseTwo (((quotVecs ν).2 i).evalZ G.dim z) +
            (((quotVecs ν).1 : ℤ) * (G.coneTripleAff ν.val).1.evalZ G.dim z +
              (G.coneTripleAff ν.val).2.2.evalZ G.dim z) * ((quotVecs ν).2 i).evalZ G.dim z)) := by
    have hUstep : ∀ i : Fin s,
        U_u i ^
          ((∑ μ : Fin G.h₀,
              (chooseTwo ((ordVecs μ i).evalZ G.dim z) +
                (G.coordAff μ.val).evalZ G.dim z * (ordVecs μ i).evalZ G.dim z)) +
           (∑ ν : Fin G.σ.length,
              (chooseTwo (((quotVecs ν).1 : ℤ) * ((quotVecs ν).2 i).evalZ G.dim z) -
                chooseTwo (((quotVecs ν).2 i).evalZ G.dim z) +
                (((quotVecs ν).1 : ℤ) * (G.coneTripleAff ν.val).1.evalZ G.dim z +
                  (G.coneTripleAff ν.val).2.2.evalZ G.dim z) * ((quotVecs ν).2 i).evalZ G.dim z))) =
        (∏ μ : Fin G.h₀, U_u i ^
            (chooseTwo ((ordVecs μ i).evalZ G.dim z) +
              (G.coordAff μ.val).evalZ G.dim z * (ordVecs μ i).evalZ G.dim z)) *
        (∏ ν : Fin G.σ.length, U_u i ^
            (chooseTwo (((quotVecs ν).1 : ℤ) * ((quotVecs ν).2 i).evalZ G.dim z) -
              chooseTwo (((quotVecs ν).2 i).evalZ G.dim z) +
              (((quotVecs ν).1 : ℤ) * (G.coneTripleAff ν.val).1.evalZ G.dim z +
                (G.coneTripleAff ν.val).2.2.evalZ G.dim z) * ((quotVecs ν).2 i).evalZ G.dim z)) :=
      fun i => by rw [zpow_add, unit_zpow_sum, unit_zpow_sum]
    simp_rw [hUstep, Finset.prod_mul_distrib]
    congr 1 <;> exact Finset.prod_comm
  have hX_comb : (∏ i : Fin s, Xr_u i ^
        ((∑ μ : Fin G.h₀, ECIdentity.Scales.A (fun k => (ordVecs μ k).evalZ G.dim z) i) +
         (∑ ν : Fin G.σ.length, (((quotVecs ν).1 : ℤ) ^ 2 - 1) *
            ECIdentity.Scales.A (fun k => ((quotVecs ν).2 k).evalZ G.dim z) i))) =
      (∏ μ : Fin G.h₀, ∏ i : Fin s, Xr_u i ^ ECIdentity.Scales.A (fun k => (ordVecs μ k).evalZ G.dim z) i) *
      (∏ ν : Fin G.σ.length, ∏ i : Fin s, Xr_u i ^ ((((quotVecs ν).1 : ℤ) ^ 2 - 1) *
          ECIdentity.Scales.A (fun k => ((quotVecs ν).2 k).evalZ G.dim z) i)) := by
    simp_rw [zpow_add, unit_zpow_sum, Finset.prod_mul_distrib]
    congr 1 <;> exact Finset.prod_comm
  have hY_comb : (∏ i : Fin s, ∏ j : Fin s, if i < j then
        Yr_u i j ^
          ((∑ μ : Fin G.h₀, ECIdentity.Scales.B (fun k => (ordVecs μ k).evalZ G.dim z) i j) +
           (∑ ν : Fin G.σ.length, (((quotVecs ν).1 : ℤ) ^ 2 - 1) *
              ECIdentity.Scales.B (fun k => ((quotVecs ν).2 k).evalZ G.dim z) i j))
      else 1) =
      (∏ μ : Fin G.h₀, ∏ i : Fin s, ∏ j : Fin s, if i < j then
          Yr_u i j ^ ECIdentity.Scales.B (fun k => (ordVecs μ k).evalZ G.dim z) i j else 1) *
      (∏ ν : Fin G.σ.length, ∏ i : Fin s, ∏ j : Fin s, if i < j then
          Yr_u i j ^ ((((quotVecs ν).1 : ℤ) ^ 2 - 1) *
            ECIdentity.Scales.B (fun k => ((quotVecs ν).2 k).evalZ G.dim z) i j) else 1) := by
    have hsplit : ∀ i j : Fin s,
        (if i < j then
          Yr_u i j ^
            ((∑ μ : Fin G.h₀, ECIdentity.Scales.B (fun k => (ordVecs μ k).evalZ G.dim z) i j) +
             (∑ ν : Fin G.σ.length, (((quotVecs ν).1 : ℤ) ^ 2 - 1) *
                ECIdentity.Scales.B (fun k => ((quotVecs ν).2 k).evalZ G.dim z) i j))
         else 1) =
        (∏ μ : Fin G.h₀, if i < j then
            Yr_u i j ^ ECIdentity.Scales.B (fun k => (ordVecs μ k).evalZ G.dim z) i j else 1) *
        (∏ ν : Fin G.σ.length, if i < j then
            Yr_u i j ^ ((((quotVecs ν).1 : ℤ) ^ 2 - 1) *
              ECIdentity.Scales.B (fun k => ((quotVecs ν).2 k).evalZ G.dim z) i j) else 1) := by
      intro i j
      by_cases h : i < j
      · simp only [h, ↓reduceIte, zpow_add, unit_zpow_sum]
      · simp [h]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1 <;> exact (Finset.prod_congr rfl fun _ _ => Finset.prod_comm).trans Finset.prod_comm
  rw [hg_comb, hlam_comb, hU_comb, hX_comb, hY_comb]
  ac_rfl

/-! ### 2.3 Specialization to Sphere Chain Step `j` & Slope Choice `σ` -/

/-- Canonical sorted list of `rest` indices for chain step `j`. -/
def sphereRestList (Y d M j : ℕ) : List ℕ :=
  (List.range ((oddSteps Y d 0 M).length + 1)).filter fun q =>
    decide (q ≠ j ∧ q ≠ j + 1)

lemma sphereRestList_nodup (Y d M j : ℕ) : (sphereRestList Y d M j).Nodup :=
  (List.nodup_range).filter _

lemma sphereRestList_toFinset (Y d M j : ℕ) :
    (sphereRestList Y d M j).toFinset = ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j := by
  ext q
  simp only [sphereRestList, List.mem_toFinset, List.mem_filter, List.mem_range,
    decide_eq_true_eq, ECIdentity.Telescope.rest, Finset.mem_erase, Finset.mem_range]
  tauto

lemma sphereRestList_length_le (Y d M j : ℕ)
    (hj : j < (oddSteps Y d 0 M).length) :
    (sphereRestList Y d M j).length ≤ 2 * d := by
  have hlen : (oddSteps Y d 0 M).length ≤ 2 * d := oddSteps_length Y d 0 M
  have hmem : j ∈ List.range ((oddSteps Y d 0 M).length + 1) := List.mem_range.mpr (by omega)
  have hlt : (sphereRestList Y d M j).length < (List.range ((oddSteps Y d 0 M).length + 1)).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨j, hmem, by simp⟩
  simp only [List.length_range] at hlt
  omega

/-- `GroupSpec` for sphere chain step `j : Fin (oddSteps Y d 0 M).length` and slope choice `σ`. -/
def sphereGroupSpec (d g A Y M k₀ J_sh K_deg V_top : ℕ)
    (j : Fin (oddSteps Y d 0 M).length)
    (σ : List (SectorChoice g)) : GroupSpec :=
  let step := (oddSteps Y d 0 M)[j.val]'j.isLt
  let c_j := step.1
  let h_j := step.2
  let rList := sphereRestList Y d M j.val
  { k₀ := k₀
    J_sh := J_sh
    h₀ := 1 + 2 * rList.length
    h₁ := h_j + 1
    g := g
    A := A
    K_deg := K_deg
    V_top := V_top
    σ := σ
    b_cone := c_j :: List.replicate h_j Y }

/-- Ordinary affine vectors `Fin G.h₀ → Fin s → AffForm` for sphere chain step `j`:
index `0` is `v_top = v_ord (j+1) + v_ord j`, and indices `1 + 2*r` and `1 + 2*r + 1` are `v_ord (rList[r])`. -/
def sphereStepOrdVecs (a d g A Y M k₀ J_sh K_deg V_top : ℕ)
    (sh : Fin (sphereCols a d g) → ℕ) (center : ℤ) (isLog : Bool)
    (j : Fin (oddSteps Y d 0 M).length) (σ : List (SectorChoice g)) :
    Fin (sphereGroupSpec d g A Y M k₀ J_sh K_deg V_top j σ).h₀ →
      Fin (sphereCols a d g) → AffForm :=
  let G := sphereGroupSpec d g A Y M k₀ J_sh K_deg V_top j σ
  let B := A ^ 2 + 1
  let A_end := oddChainEndpoints Y d M
  let rList := sphereRestList Y d M j.val
  let vOrd (q : ℕ) := sphereOrdVecAff G.dim a d g B Y k₀ sh center isLog (A_end q) 1
  fun μ i =>
    if μ.val = 0 then
      affAdd G.dim (vOrd (j.val + 1) i) (vOrd j.val i)
    else
      let q := rList.getD ((μ.val - 1) / 2) 0
      vOrd q i

/-- Quotient pairs `Fin G.σ.length → ℕ × (Fin s → AffForm)` for sphere chain step `j`
(when `σ.length = h_j + 1`):
index `0` is `(c_j, v_q h_j)`, and index `1 + r` (`r < h_j`) is `(Y, v_q r)`. -/
def sphereStepQuotVecs (a d g A Y M k₀ J_sh K_deg V_top : ℕ)
    (sh : Fin (sphereCols a d g) → ℕ) (center : ℤ) (isLog : Bool)
    (j : Fin (oddSteps Y d 0 M).length) (σ : List (SectorChoice g)) :
    Fin (sphereGroupSpec d g A Y M k₀ J_sh K_deg V_top j σ).σ.length →
      ℕ × (Fin (sphereCols a d g) → AffForm) :=
  let G := sphereGroupSpec d g A Y M k₀ J_sh K_deg V_top j σ
  let B := A ^ 2 + 1
  let step := (oddSteps Y d 0 M)[j.val]'j.isLt
  let c_j := step.1
  let h_j := step.2
  let vQ (r : ℕ) : Fin (sphereCols a d g) → AffForm :=
    if hr : r < d then sphereQuotVecAff G.dim a d g B k₀ sh center isLog ⟨r, hr⟩
    else fun _ => affZero G.dim
  fun ν =>
    if ν.val = 0 then (c_j, vQ h_j)
    else (Y, vQ (ν.val - 1))

end SphereExponents

end Sqrt12.SphereGroupExp

#print axioms Sqrt12.SphereGroupExp.quad_evalZ_eq_sum_univBasis
#print axioms Sqrt12.SphereGroupExp.univBasisQF_abs_le
#print axioms Sqrt12.SphereGroupExp.prod_unit_zpow_factorize
#print axioms Sqrt12.SphereGroupExp.shifted_node_eval_eq_shiftedGroupPoly
#print axioms Sqrt12.SphereGroupExp.groupTExpQF_evalZ_and_nonneg
#print axioms Sqrt12.SphereGroupExp.groupUnitExp_prod_eq
