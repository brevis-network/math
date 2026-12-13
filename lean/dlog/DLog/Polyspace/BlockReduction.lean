import DLog.Polyspace.Blocks
import DLog.LLLRun

namespace PrefixBlocks
open Matrix Finset Polynomial
open scoped Classical
noncomputable section
variable {m : ℕ}

/-! ## Producing the local certificates

The rational LLL code acts on columns. Transposing its unimodular change
turns it into a row operation on the power-basis lattice in Blocks.lean.
At the terminal pass the adjacent tests hold throughout the orthogonal
projections. Those tests alone suffice for a rational LDL factorization
with the length comparisons required by the block theorem.
-/

namespace BasisReduction

open DLog DLog.RationalLLL
open DLog.RationalGeometry (QMat castMatrix)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)

variable {n : ℕ}

/-- Unit lower triangle, diagonal squared lengths and their ratios. -/
private structure LDL (G : QMat n) where
  L : QMat n
  d : Fin n → ℚ
  lower : L.IsLowerTriangular
  diag : ∀ i, L i i = 1
  gram : G = L * Matrix.diagonal d * Lᵀ
  nonneg : ∀ i, 0 ≤ d i
  adjacent : ∀ i j, i.val + 1 = j.val → d i ≤ 2 * d j
  first : ∀ i, i.val = 0 → d i = G i i

private theorem symmetric {G : QMat n} (hg : Valid G) (i j : Fin n) : G i j = G j i := by
  obtain ⟨F, _, hF⟩ := hg
  have hx : (castMatrix G)ᵀ = castMatrix G := by rw [hF, transpose_mul, transpose_transpose]
  have hy : (G i j : ℝ) = G j i := congrArg (fun M : Triangular.Mat n => M j i) hx
  exact_mod_cast hy

private theorem entry (L : QMat n) (d : Fin n → ℚ) (i j : Fin n) :
    (L * Matrix.diagonal d * Lᵀ) i j = ∑ k, L i k * d k * L j k := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

private theorem tail_terminal {G : QMat (n+1)} (hg : Valid G)
    (ht : (sweep (3/4) G).violation = none) :
    (sweep (3/4) (RationalLLL.project G (coefficients G))).violation = none := by
  cases n with
  | zero => rfl
  | succ n => exact (terminal_pair hg ht).2

private theorem head_comparison {G : QMat (n+1)} (hg : Valid G)
    (ht : (sweep (3/4) G).violation = none) (j : Fin n) (hj : j.val = 0) :
    G 0 0 ≤ 2 * RationalLLL.project G (coefficients G) j j := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    have he : j = 0 := Fin.ext hj
    subst j
    exact (terminal_pair hg ht).1

private theorem terminal_ldl {G : QMat n} (hg : Valid G)
    (ht : (sweep (3/4) G).violation = none) : Nonempty (LDL G) := by
  induction n with
  | zero =>
    exact ⟨⟨1, fun _ => 0, fun {i} => Fin.elim0 i, fun i => Fin.elim0 i,
      Subsingleton.elim _ _, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    let H := RationalLLL.project G (coefficients G)
    have hh : Valid H := (projection_le hg 0).1
    obtain ⟨C⟩ := ih hh (tail_terminal hg ht)
    let d := Matrix.vecCons (G 0 0) C.d
    let L : QMat (n+1) :=
      Matrix.of (Matrix.vecCons (Matrix.vecCons 1 (fun _ => 0))
        fun i => Matrix.vecCons (G i.succ 0 / G 0 0) (C.L i))
    have hp := GramShortest.normSq_pos hg (GramShortest.first_ne_zero (Nat.succ_pos _))
    rw [GramShortest.normSq_first] at hp
    refine ⟨⟨L,d,?_,?_,?_,?_,?_,?_⟩⟩
    · intro i j hij
      change i < j at hij
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero i hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact C.lower (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact C.diag i
    · ext i j
      rw [entry, Fin.sum_univ_succ]
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [L, d]
      · rename_i j
        simp [L, d, symmetric hg j.succ 0]
        field_simp
      · simp [L, d]
        field_simp
      · rename_i i j
        have he : H i j = ∑ k, C.L i k * C.d k * C.L j k := by
          exact (congrArg (fun W : QMat n => W i j) C.gram).trans (entry _ _ i j)
        simp only [L, d, Matrix.of_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, ← he]
        simp only [H, RationalLLL.project, coefficients, Matrix.of_apply, Vector.get_ofFn,
          symmetric hg j.succ 0]
        field_simp
        ring
    · intro i
      cases i using Fin.cases with
      | zero => exact hp.le
      | succ i => exact C.nonneg i
    · intro i j hij
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          have hz : j.val = 0 := by simpa using hij.symm
          change G 0 0 ≤ 2 * C.d j
          rw [C.first j hz]
          exact head_comparison hg ht j hz
        | succ i => exact C.adjacent i j (by simpa using hij)
    · intro i hi
      have he : i = 0 := Fin.ext hi
      subst i
      rfl

/-- Gram matrix of a row basis, interpreted as the transpose of the
usual column basis by the existing rational solver. -/
private def gram (M : ZMat n) : QMat n :=
  let N := (Int.castRingHom ℚ).mapMatrix M
  N * Nᵀ

private theorem valid_gram {M : ZMat n} (hm : M.det ≠ 0) : Valid (gram M) := by
  let N := (Int.castRingHom ℚ).mapMatrix M
  have h : castMatrix N = M.map fun x => (x : ℝ) := by
    ext i j
    simp [N, castMatrix]
  refine ⟨(castMatrix N)ᵀ,?_,?_⟩
  · rw [det_transpose, h, ← Int.cast_det]
    exact_mod_cast hm
  · change castMatrix (N * Nᵀ) = _
    rw [RationalGeometry.cast_mul, RationalGeometry.cast_transpose, transpose_transpose]

private theorem gram_change (M N : ZMat n) : gram (Nᵀ * M) = change (gram M) N := by
  simp only [gram, GramMatrix.change, FastMatrix.tabulate_eq, RingHom.mapMatrix_apply,
    Matrix.map_mul, Matrix.transpose_map, Matrix.transpose_mul, transpose_transpose,
    Matrix.mul_assoc]

/-- The transform is the output of the implemented rational reduction. -/
def transform (M : ZMat n) : ZMat n := (lll (gram M))ᵀ

theorem transform_det (M : ZMat n) : IsUnit (transform M).det := by
  rw [transform, det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (lll_isUnit _)

/-- The unitriangular size-reduction sweep at termination preserves all
diagonal squared lengths. Hence its actual output has a block certificate. -/
theorem certificate {M : ZMat n} (hm : M.det ≠ 0) :
    Nonempty (Blocks.Lattice.Gram (transform M * M)) := by
  have hg := valid_gram hm
  obtain ⟨N,hu,ht,hout,_⟩ := lll_terminal hg
  obtain ⟨D⟩ := terminal_ldl (hg.change hu) ht
  let U := readTable (sweep (3/4) (change (gram M) N)).cols
  let V : QMat n := (U.map (Int.castRingHom ℚ))ᵀ
  have upper : U.IsUpperTriangular := (sweep_upper _ _).1
  have lower : V.IsLowerTriangular := (upper.map (Int.castRingHom ℚ)).transpose
  have hd (i : Fin n) : V i i = 1 := by
    have h : U i i = 1 := (sweep_upper _ _).2 i
    rw [show V i i = (U i i : ℚ) from rfl, h, Int.cast_one]
  refine ⟨⟨V * D.L, D.d, lower.mul D.lower, ?_, ?_, D.nonneg, D.adjacent⟩⟩
  · intro i
    rw [Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ i), hd, D.diag, one_mul]
    intro j _ hji
    rcases lt_or_gt_of_ne hji with h|h
    · rw [D.lower h, mul_zero]
    · rw [lower h, zero_mul]
  · change gram (transform M * M) = _
    rw [transform, gram_change, hout, ReductionSpec.change_mul]
    apply (congrArg (fun G => change G U) D.gram).trans
    simp only [GramMatrix.change, FastMatrix.tabulate_eq, V, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]

/-- Compute the rational lower triangle and diagonal by Schur complements.
The procedure is total. We only use it on matrices of full rank. -/
private def factors : {n : ℕ} → QMat n → QMat n × (Fin n → ℚ)
  | 0, _ => (1, 0)
  | _+1, G =>
    let tail := factors (RationalLLL.project G (coefficients G))
    (Matrix.of (Matrix.vecCons (Matrix.vecCons 1 (fun _ => 0))
      fun i => Matrix.vecCons (G i.succ 0 / G 0 0) (tail.1 i)),
      Matrix.vecCons (G 0 0) tail.2)

/-- Uniqueness identifies the numerically computed factors with those of
any certificate obtained from the terminating reduction pass. -/
private theorem factors_eq {G : QMat n} (hg : Valid G) {L : QMat n} {d : Fin n → ℚ}
    (hl : L.IsLowerTriangular) (hd : ∀ i, L i i = 1)
    (he : G = L * Matrix.diagonal d * Lᵀ) :
    (factors G).1 = L ∧ (factors G).2 = d := by
  induction n with
  | zero => exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ n ih =>
    let H := RationalLLL.project G (coefficients G)
    let V := L.submatrix Fin.succ Fin.succ
    let c := d ∘ Fin.succ
    have hg' : Valid H := (projection_le hg 0).1
    have hl' : V.IsLowerTriangular :=
      fun {_ _} h => hl (Fin.succ_lt_succ_iff.mpr h)
    have hd' (i : Fin n) : V i i = 1 := hd _
    have hp := GramShortest.normSq_pos hg (GramShortest.first_ne_zero (Nat.succ_pos _))
    rw [GramShortest.normSq_first] at hp
    have hzero (k : Fin n) : L 0 k.succ = 0 := hl (Fin.succ_pos k)
    have row (i : Fin (n+1)) : G i 0 = L i 0 * d 0 := by
      rw [he, entry, Fin.sum_univ_succ]
      simp [hd, hzero]
    have head : G 0 0 = d 0 := by rw [row, hd, one_mul]
    have lead (i : Fin n) : G i.succ 0 / G 0 0 = L i.succ 0 := by
      rw [row, ← head, mul_div_cancel_right₀ _ hp.ne']
    have he' : H = V * Matrix.diagonal c * Vᵀ := by
      ext i j
      have hsum : G i.succ j.succ =
          L i.succ 0 * d 0 * L j.succ 0 + ∑ k, V i k * c k * V j k := by
        rw [he, entry, Fin.sum_univ_succ]
        rfl
      simp only [H, RationalLLL.project, Matrix.of_apply, coefficients, Vector.get_ofFn]
      rw [symmetric hg 0 j.succ, lead, row, hsum, entry, add_sub_cancel_left]
    obtain ⟨hL,hdg⟩ := ih hg' hl' hd' he'
    rw [factors]
    change (Matrix.of (Matrix.vecCons (Matrix.vecCons 1 (fun _ => 0))
      fun i => Matrix.vecCons (G i.succ 0 / G 0 0) ((factors H).1 i)) : QMat (n+1)) = L ∧
      Matrix.vecCons (G 0 0) (factors H).2 = d
    rw [hL,hdg]
    constructor
    · ext i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hd 0).symm
      · exact (hzero _).symm
      · exact lead _
      · rfl
    · funext i
      cases i using Fin.cases
      · exact head
      · rfl

/-- Certificate with both rational arrays fixed by the numerical basis.
The existence argument is used only to prove the fields in Prop. -/
def reducedGram {M : ZMat n} (hm : M.det ≠ 0) :
    Blocks.Lattice.Gram (transform M * M) := by
  let G := gram (transform M * M)
  have hG : Valid G := by
    unfold G
    rw [transform, gram_change]
    exact (valid_gram hm).change (lll_isUnit _)
  refine ⟨(factors G).1,(factors G).2,?_,?_,?_,?_,?_⟩
  all_goals
    obtain ⟨C⟩ := certificate hm
    obtain ⟨hL,hd⟩ := factors_eq hG C.lower C.diag C.gram
    simp only [hL, hd]
  · exact C.lower
  · exact C.diag
  · exact C.gram
  · exact C.nonneg
  · exact C.adjacent

variable {F : ℤ[X]} {B : ℕ}

private theorem det_ne_zero (hf : F.Monic) (deg : F.natDegree = m)
    (hm : 0 < m) (hb : 0 < B) (T : ℤ) : (Blocks.Lattice.basis F B T m).det ≠ 0 := by
  rw [Blocks.Lattice.determinant hf deg hm]
  exact pow_ne_zero _ (Int.ofNat_lt.mpr hb).ne'

/-- The modulus, combined root and reduced row transform are explicit.
The attached Gram certificate verifies the length property. -/
def block (hf : F.Monic) (deg : F.natDegree = m)
    (hm : 0 < m) (hb : 0 < B) (T : ℤ) : Blocks.Lattice.ReducedBlock F m :=
  { modulus := B
    root := T
    transform := transform (Blocks.Lattice.basis F B T m)
    unimodular := transform_det _
    reduced := reducedGram (det_ne_zero hf deg hm hb T) }

/-- Recovering the parameters of this block requires no search. -/
theorem block_spec (hf : F.Monic) (deg : F.natDegree = m)
    (hm : 0 < m) (hb : 0 < B) (T : ℤ) :
    let b := block hf deg hm hb T
    b.modulus = B ∧ b.root = T ∧ b.transform = transform (Blocks.Lattice.basis F B T m) :=
  ⟨rfl,rfl,rfl⟩

theorem block_vector (hf : F.Monic) (deg : F.natDegree = m)
    (hm : 0 < m) (hb : 0 < B) (T : ℤ) :
    (block hf deg hm hb T).vector hm =
      Blocks.Lattice.row F B T (transform (Blocks.Lattice.basis F B T m)) ⟨0,hm⟩ := rfl

end BasisReduction

end
end PrefixBlocks
