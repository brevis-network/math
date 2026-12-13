import DLog.Polyspace.IntegralError

/-!
# Heights of the polynomial-space face calculation

The size of the rational entries used by the modular face recursion must
be controlled before the binary shifts are selected. We work with a single
positive integer clearing both coordinates of a Gaussian rational. This
lets heights add under multiplication, even through a long triangular row.

The elimination argument uses sparsity of the particular solutions returned
by the algorithm. Their supports are independent. Cramer's rule on a square
submatrix then controls their heights using only the original coefficients.

The theorem main bounds both the actual binary precision selected by
computeTaylor and the sizes of every local entry. Its only assumption
bounds the original rational input coordinates. The theorem leaf_precision
also accounts for scaling the input by the dyadic approximation to π.
The statements concern bit lengths. They do not model allocation or
the running time of arithmetic operations.
-/

namespace FaceHeight

open ModularIntegral FaceMoments Finset
open scoped Matrix

variable {L M P : ℕ} {x y : Exact}

/-- A common denominator of at most 2^L, plus a bound of 2^L on magnitude. -/
structure Height (L : ℕ) (x : Exact) : Prop where
  clear : ∃ d : ℕ, 0 < d ∧ d ≤ 2^L ∧ (d : Exact) * x ∈ whole.range
  size : ‖asComplex x‖ ≤ 2^L

private theorem den_le {d : ℕ} (hd : 0 < d) (r : ℚ) (a : ℤ) (h : (a : ℚ) = d*r) :
    r.den ≤ d := by
  have ha : r = Rat.divInt a (d:ℤ) := by
    rw [← Rat.intCast_div_eq_divInt, Int.cast_natCast, h, mul_div_cancel_left₀ _ (by positivity)]
  rw [ha]
  exact Nat.le_of_dvd hd (Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _))

theorem Height.fits (hx : Height L x) : Fits L x := by
  obtain ⟨d, hd, hu, z, hz⟩ := hx.clear
  have hr := congrArg QuadraticAlgebra.re hz
  have hi := congrArg QuadraticAlgebra.im hz
  simp only [whole, onPair, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, Int.coe_castRingHom, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
    mul_zero, zero_mul, add_zero] at hr hi
  exact ⟨(den_le hd _ _ hr).trans hu, (den_le hd _ _ hi).trans hu⟩

/-- A coordinatewise denominator bound loses at most a factor two
when a common denominator is introduced. -/
theorem of_fits (hx : Fits L x) (hu : ‖asComplex x‖ ≤ 2^L) : Height (2*L) x := by
  let z : Whole := ⟨x.re.num * (x.im.den : ℤ), x.im.num * (x.re.den : ℤ)⟩
  refine ⟨⟨x.re.den * x.im.den, Nat.mul_pos (Rat.pos _) (Rat.pos _), ?_, z, ?_⟩,
    hu.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  · rw [two_mul, pow_add]
    exact Nat.mul_le_mul hx.1 hx.2
  · ext <;> simp only [whole, onPair, RingHom.coe_mk, MonoidHom.coe_mk, z,
      OneHom.coe_mk, Int.coe_castRingHom, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
      mul_zero, zero_mul, add_zero, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
      ← Rat.den_mul_eq_num] <;> ring

namespace Height

theorem mono (hx : Height L x) (h : L ≤ M) : Height M x := by
  obtain ⟨d, hd, hu, hm⟩ := hx.clear
  exact ⟨⟨d, hd, hu.trans (Nat.pow_le_pow_right (by decide) h), hm⟩,
    hx.size.trans (pow_le_pow_right₀ (by norm_num) h)⟩

theorem zero (L : ℕ) : Height L 0 := by
  refine ⟨⟨1, by decide, Nat.one_le_two_pow, by simp⟩, by simp⟩

theorem one (L : ℕ) : Height L 1 := by
  refine ⟨⟨1, by decide, Nat.one_le_two_pow, by simp⟩, ?_⟩
  simpa using one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := L)

theorem nat (a : ℕ) : Height a (a : Exact) := by
  refine ⟨⟨1, by decide, Nat.one_le_two_pow, ?_⟩, ?_⟩
  · exact RingHom.mem_range.mpr ⟨a, by simp⟩
  · rw [map_natCast, Complex.norm_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := a)).le

theorem neg (hx : Height L x) : Height L (-x) := by
  obtain ⟨d, hd, hu, hm⟩ := hx.clear
  exact ⟨⟨d, hd, hu, by rw [mul_neg]; exact whole.range.neg_mem hm⟩,
    by simpa using hx.size⟩

theorem mul (hx : Height L x) (hy : Height M y) : Height (L+M) (x*y) := by
  obtain ⟨d, hd, hu, hm⟩ := hx.clear
  obtain ⟨e, he, hv, hk⟩ := hy.clear
  refine ⟨⟨d*e, Nat.mul_pos hd he, ?_, ?_⟩, ?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul hu hv
  · rw [Nat.cast_mul, mul_mul_mul_comm]
    exact whole.range.mul_mem hm hk
  · rw [map_mul, norm_mul, pow_add]
    exact mul_le_mul hx.size hy.size (norm_nonneg _) (by positivity)

theorem add (hx : Height L x) (hy : Height M y) : Height (L+M+1) (x+y) := by
  obtain ⟨d, hd, hu, hm⟩ := hx.clear
  obtain ⟨e, he, hv, hk⟩ := hy.clear
  refine ⟨⟨d*e, Nat.mul_pos hd he, ?_, ?_⟩, ?_⟩
  · rw [pow_succ, pow_add]
    exact (Nat.mul_le_mul hu hv).trans (Nat.le_mul_of_pos_right _ (by decide))
  · rw [Nat.cast_mul, mul_add, mul_assoc _ _ y, mul_comm (d:Exact) (e:Exact), mul_assoc]
    exact whole.range.add_mem
      (whole.range.mul_mem (RingHom.mem_range.mpr ⟨e, map_natCast whole e⟩) hm)
      (whole.range.mul_mem (RingHom.mem_range.mpr ⟨d, map_natCast whole d⟩) hk)
  · rw [map_add, pow_succ, mul_two]
    exact (norm_add_le _ _).trans (add_le_add (hx.size.trans
      (pow_le_pow_right₀ (by norm_num) (by omega)))
      (hy.size.trans (pow_le_pow_right₀ (by norm_num) (by omega))))

theorem sub (hx : Height L x) (hy : Height M y) : Height (L+M+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem pow (hx : Height L x) (j : ℕ) : Height (j*L) (x^j) := by
  induction j with
  | zero => rw [pow_zero]; exact one _
  | succ j ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Exact)
    (h : ∀ i ∈ s, Height L (f i)) : Height (s.card * (L+1)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul]
    exact ((h i (mem_insert_self _ _)).add
      (ih (fun j hj => h j (mem_insert_of_mem hj)))).mono (by omega)

end Height

section Inversion

private def normDen (z : Whole) := (z.re^2 + z.im^2).toNat

private theorem normDen_int (z : Whole) : (normDen z : ℤ) = z.re^2 + z.im^2 :=
  Int.toNat_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))

private def bar (z : Whole) : Whole := ⟨z.re, -z.im⟩

private theorem normDen_cast (z : Whole) :
    (normDen z : ℝ) = ‖asComplex (whole z)‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  rw [← Int.cast_natCast (R := ℝ), normDen_int]
  simp only [asComplex, whole, onPair, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, Int.coe_castRingHom, Int.cast_add,
    Rat.cast_intCast, pow_two, Int.cast_mul]

private theorem normDen_identity (z : Whole) :
    (normDen z : Exact) = whole (bar z) * whole z := by
  rw [← map_mul, ← map_natCast whole]
  congr 1
  ext <;> simp only [bar, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, normDen_int] <;> ring

/-- For a nonzero integer pair its squared complex modulus is a positive
integer. The same integer clears the denominator of the reciprocal. -/
theorem Height.inv (hx : Height L x) : Height (4*L) x⁻¹ := by
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero]
    exact Height.zero _
  obtain ⟨d, hd, hu, z, hz⟩ := hx.clear
  have hp : 0 < ‖asComplex x‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff asComplex asComplex.injective).mpr hx0)
  have hn : (normDen z : ℝ) = ((d:ℝ) * ‖asComplex x‖)^2 := by
    rw [normDen_cast, hz, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  have hn0 : 0 < normDen z := by
    exact_mod_cast (show (0:ℝ) < normDen z by rw [hn]; positivity)
  have h₁ : (d:ℝ) ≤ 2^L := by exact_mod_cast hu
  refine ⟨⟨normDen z, hn0, ?_, ?_⟩, ?_⟩
  · have h₂ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ d * ‖asComplex x‖)
      (mul_le_mul h₁ hx.size (norm_nonneg _) (by positivity)) 2
    rw [← hn, ← pow_add, ← pow_mul, show (L + L)*2 = 4*L by omega] at h₂
    exact_mod_cast h₂
  · rw [normDen_identity, hz, mul_assoc, mul_inv_cancel_right₀ hx0]
    exact whole.range.mul_mem (RingHom.mem_range.mpr ⟨_, rfl⟩)
      (RingHom.mem_range.mpr ⟨d, map_natCast whole d⟩)
  · rw [map_inv₀, norm_inv]
    have h₀ : (1:ℝ) ≤ normDen z := by exact_mod_cast hn0
    rw [hn] at h₀
    have h₂ : 1 ≤ (d:ℝ) * ‖asComplex x‖ := by
      have h₃ : 0 ≤ (d:ℝ) * ‖asComplex x‖ := by positivity
      nlinarith
    exact ((inv_le_iff_one_le_mul₀ hp).mpr h₂).trans
      (h₁.trans (pow_le_pow_right₀ (by norm_num) (by omega)))

end Inversion

section Determinants

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ]

/-- We clear each matrix once, before evaluating a determinant. Distributing
the denominator over the permutation sum would lose a factorial factor in
the *bit length* of intermediate bounds. -/
def minorBits (d L : ℕ) := d * (d * L) * d + (d*d + L*d)

private theorem fact_le (n : ℕ) : n.factorial ≤ 2^(n*n) := by
  rw [pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)

private theorem common_matrix (A : Matrix σ σ Exact) (ha : ∀ i j, Height L (A i j)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(Fintype.card σ * (Fintype.card σ * L)) ∧
      ∃ B : Matrix σ σ Whole, whole.mapMatrix B = (d : Exact) • A := by
  choose f hf₁ hf₂ hf₃ using fun i j => (ha i j).clear
  let d := ∏ i, ∏ j, f i j
  have hd : 0 < d := prod_pos fun i _ => prod_pos fun j _ => hf₁ i j
  have h (i j) : (d:Exact)*A i j ∈ whole.range := by
    have hdv : f i j ∣ d := (dvd_prod_of_mem _ (mem_univ j)).trans
      (dvd_prod_of_mem (fun k => ∏ l, f k l) (mem_univ i))
    obtain ⟨a, he⟩ := hdv
    rw [he, Nat.cast_mul, mul_comm (f i j : Exact), mul_assoc]
    exact whole.range.mul_mem (RingHom.mem_range.mpr ⟨a, map_natCast whole a⟩) (hf₃ i j)
  choose B hb using fun i j => RingHom.mem_range.mp (h i j)
  refine ⟨d, hd, ?_, Matrix.of B, Matrix.ext fun i j => hb i j⟩
  calc
    _ ≤ ∏ _i : σ, ∏ _j : σ, 2^L :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ =>
        prod_le_prod (fun _ _ => Nat.zero_le _) fun j _ => hf₂ i j
    _ = _ := by rw [prod_const, prod_const, card_univ, ← pow_mul, ← pow_mul]; ring

private theorem det_size (A : Matrix σ σ Exact) (ha : ∀ i j, Height L (A i j)) :
    ‖asComplex A.det‖ ≤ 2^(Fintype.card σ * Fintype.card σ + L*Fintype.card σ) := by
  let d := Fintype.card σ
  rw [Matrix.det_apply', map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hh (π : Equiv.Perm σ) :
      ‖asComplex ((↑(Equiv.Perm.sign π : ℤˣ) : ℤ) * ∏ i, A (π i) i)‖ ≤ (2:ℝ)^(L*d) := by
    have hs : ‖asComplex (((Equiv.Perm.sign π : ℤˣ) : ℤ) : Exact)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h|h <;> simp [h]
    rw [map_mul, norm_mul, hs, one_mul, map_prod, norm_prod]
    refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (ha (π i) i).size)).trans_eq ?_
    rw [prod_const, card_univ, ← pow_mul]
  refine (sum_le_sum (fun π _ => hh π)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fact_le d) (by positivity)

theorem det_height (A : Matrix σ σ Exact) (ha : ∀ i j, Height L (A i j)) :
    Height (minorBits (Fintype.card σ) L) A.det := by
  let d := Fintype.card σ
  obtain ⟨u, hu, hm, B, he⟩ := common_matrix A ha
  refine ⟨⟨u^d, by positivity, ?_, B.det, ?_⟩,
    (det_size A ha).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))⟩
  · refine (Nat.pow_le_pow_left hm d).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  · rw [RingHom.map_det, he, Matrix.det_smul, Nat.cast_pow]

/-- Cramer's rule only needs small determinants of input matrices, even
when the recursive procedure for selecting a solution is different. -/
theorem cramer_height {A : Matrix σ σ Exact} {b x : σ → Exact}
    (ha : ∀ i j, Height L (A i j)) (hb : ∀ i, Height L (b i))
    (hu : IsUnit A) (hx : A *ᵥ x = b) (i : σ) :
    Height (5 * minorBits (Fintype.card σ) L) (x i) := by
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hdet : (A.updateCol i b).det = x i * A.det := by
    rw [← hx]
    have hsum : A *ᵥ x = (fun k => ∑ j, x j • A k j) := by
      funext k
      simp only [Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm]
    rw [hsum, Matrix.det_updateCol_sum, smul_eq_mul]
  have hb' (k j) : Height L (A.updateCol i b k j) := by
    rw [Matrix.updateCol_apply]
    split
    · exact hb k
    · exact ha k j
  have hh := (det_height _ hb').mul (det_height A ha).inv
  rw [hdet, mul_inv_cancel_right₀ hd] at hh
  exact hh.mono (by omega)

theorem minorBits_mono {d d' L L' : ℕ} (hd : d ≤ d') (hl : L ≤ L') :
    minorBits d L ≤ minorBits d' L' := by
  unfold minorBits
  gcongr

variable [Fintype τ]

/-- Select independent rows when the columns are independent. -/
private theorem minor_exists (A : Matrix τ σ Exact) (h : ∀ w, A *ᵥ w = 0 → w = 0) :
    ∃ f : σ → τ, IsUnit (A.submatrix f id) := by
  have hc : LinearIndependent Exact A.col := by
    rw [← Matrix.mulVec_injective_iff, ← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot,
      Matrix.ker_mulVecLin_eq_bot_iff]
    exact h
  have he : Fintype.card σ = Module.finrank Exact
      (Submodule.span Exact (Set.range A.row)) := by
    rw [← A.rank_eq_finrank_span_row, A.rank_eq_finrank_span_cols]
    exact linearIndependent_iff_card_eq_finrank_span.mp hc
  let e := Fintype.equivFinOfCardEq he
  obtain ⟨v, hv, _, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq Exact (Set.range A.row)
  choose f hf using hv
  refine ⟨f ∘ e, Matrix.linearIndependent_rows_iff_isUnit.mp ?_⟩
  have hh : (A.submatrix (f ∘ e) id).row = v ∘ e := by
    funext i
    exact hf (e i)
  rw [hh]
  exact hi.comp _ e.injective

private theorem injective_height {A : Matrix τ σ Exact} {b : τ → Exact} {x : σ → Exact}
    (ha : ∀ i j, Height L (A i j)) (hb : ∀ i, Height L (b i))
    (hu : ∀ w, A *ᵥ w = 0 → w = 0) (hx : A *ᵥ x = b) (i : σ) :
    Height (5 * minorBits (Fintype.card σ) L) (x i) := by
  obtain ⟨f, hf⟩ := minor_exists A hu
  exact cramer_height (A := A.submatrix f id) (fun k j => ha (f k) j)
    (b := b ∘ f) (fun k => hb (f k)) hf (funext fun k => congrFun hx (f k)) i

/-- A vector with no nontrivial relation on its support is bounded
using a square subsystem of the original equations. -/
theorem sparse_solution {A : Matrix τ σ Exact} {b : τ → Exact} {x : σ → Exact}
    (ha : ∀ i j, Height L (A i j)) (hb : ∀ i, Height L (b i))
    (hu : ∀ w : σ → Exact, (∀ i, x i = 0 → w i = 0) → (∀ i, A i ⬝ᵥ w = 0) → w = 0)
    (hx : ∀ i, A i ⬝ᵥ x = b i) (i : σ) :
    Height (5 * minorBits (Fintype.card σ) L) (x i) := by
  classical
  let p := fun k => x k ≠ 0
  let B := A.submatrix id (fun (j : Subtype p) => j.val)
  let restrict := fun y : σ → Exact => fun k : Subtype p => y k
  have he (y : σ → Exact) (hy : ∀ j, x j = 0 → y j = 0) :
      B *ᵥ restrict y = A *ᵥ y := by
    funext k
    have ht := Fintype.sum_subtype_add_sum_subtype p (fun j => A k j * y j)
    have hz : (∑ j : Subtype (fun j => ¬ p j), A k j * y j) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rw [hy _ (not_ne_iff.mp j.property), mul_zero]
    rw [hz, add_zero] at ht
    exact ht
  have hB : ∀ w, B *ᵥ w = 0 → w = 0 := by
    intro w hw
    let y := fun j => if h : p j then w ⟨j,h⟩ else 0
    have hy (j) (hj : x j = 0) : y j = 0 := dif_neg (fun h => h hj)
    have hr : restrict y = w := by
      funext j
      exact dif_pos j.property
    have ha0 : A *ᵥ y = 0 := by rw [← he y hy, hr, hw]
    have hy0 := hu y hy (fun j => congrFun ha0 j)
    rw [← hr, hy0]
    rfl
  have hb' : B *ᵥ restrict x = b := by
    rw [he x (fun _ h => h)]
    exact funext hx
  by_cases hi : p i
  · have h := injective_height (A := B) (fun k j => ha k j.val) hb hB hb' ⟨i,hi⟩
    exact h.mono (Nat.mul_le_mul_left _
      (minorBits_mono (Fintype.card_subtype_le p) le_rfl))
  · rw [not_ne_iff.mp hi]
    exact Height.zero _

end Determinants

section Directions

variable {σ : Type*} [Fintype σ] [LinearOrder σ]
  {A : Matrix σ σ Exact} {b : σ → Exact}

def solutionBits (d L : ℕ) := 5 * minorBits d L

theorem solutionBits_mono {d e : ℕ} (hd : d ≤ e) (hl : L ≤ M) :
    solutionBits d L ≤ solutionBits e M :=
  Nat.mul_le_mul_left _ (minorBits_mono hd hl)

/-- In the second case elimination solves the augmented transposed
system with target (1,0,...,0). Its support is independent even if the
matrix and the original quadratic form are singular. -/
theorem elimination_on (js : List σ) (ha : ∀ i j, Height L (A i j)) (hb : ∀ i, Height L (b i)) :
    match eliminate js A b with
    | .inl x => ∀ i, Height (solutionBits (Fintype.card σ) L) (x i)
    | .inr y => ∀ i, Height (solutionBits (Fintype.card σ) L) (y i) := by
  have hu := eliminate_sparse js A b
  have hv := eliminate_valid js A b
  cases e : eliminate js A b with
  | inl x =>
    rw [e] at hu hv
    exact sparse_solution ha hb hu hv
  | inr y =>
    rw [e] at hu hv
    obtain ⟨hy₁, hy₂⟩ := hv
    let B : Matrix (Option ↥js.toFinset) σ Exact := Matrix.of fun j k =>
      match j with
      | none => b k
      | some l => A k l
    let v : Option ↥js.toFinset → Exact := fun j => match j with
      | none => 1
      | some _ => 0
    have hB (i j) : Height L (B i j) := by
      cases i with
      | none => exact hb j
      | some k => exact ha j k
    have ht (i) : Height L (v i) := by
      cases i with
      | none => exact Height.one _
      | some k => exact Height.zero _
    refine sparse_solution (x := y) hB ht ?_ ?_
    · intro w hw hk
      refine hu w hw ?_ ?_
      · rw [dotProduct_comm]
        exact hk none
      · intro j hj
        rw [dotProduct_comm]
        exact hk (some ⟨j,List.mem_toFinset.mpr hj⟩)
    · intro i
      rw [dotProduct_comm]
      cases i with
      | none => exact hy₁
      | some k => exact hy₂ k (List.mem_toFinset.mp k.property)

theorem elimination_height (ha : ∀ i j, Height L (A i j)) (hb : ∀ i, Height L (b i)) :
    match eliminate (univ.sort (· ≤ ·)) A b with
    | .inl x => ∀ i, Height (solutionBits (Fintype.card σ) L) (x i)
    | .inr y => ∀ i, Height (solutionBits (Fintype.card σ) L) (y i) :=
  elimination_on _ ha hb

end Directions

section Intermediate

variable {σ : Type*} [Fintype σ] [LinearOrder σ]
  {A B : Matrix σ σ Exact} {b v : σ → Exact} {L : ℕ}

/-- All intermediate systems in the elimination are obtained by these
calls. The relation also allows any other choice of nonzero pivot. -/
inductive State (A : Matrix σ σ Exact) (b : σ → Exact) :
    Matrix σ σ Exact → (σ → Exact) → Prop
  | start : State A b A b
  | next {B : Matrix σ σ Exact} {v : σ → Exact}
      (h : State A b B v) (i j : σ) (hp : B i j ≠ 0) :
      State A b (projected B i (fun k => B k j / B i j))
        (v - v i • (fun k => B k j / B i j))

/-- The exact tabulated arrays in the recursive branch of eliminate. -/
theorem State.tabulated (h : State A b B v) (i j : σ)
    (hp : pivot (fun k => B k j) = some i) :
    let u := tab (fun k => B k j / B i j)
    State A b (matTab (projected B i u)) (tab (v - v i • u)) := by
  simp only [tab_eq, matTab_eq]
  exact h.next i j (pivot_ne (v := fun k => B k j) hp)

private def col (A : Matrix σ σ Exact) (j : σ) : σ → Exact := fun i => A i j

/-- The pivot rows are independent after restriction to the pivot
columns. Every new row is its original value minus a combination of
these pivot rows, with the same operation on the right-hand side. -/
private structure History (A : Matrix σ σ Exact) (b : σ → Exact)
    (B : Matrix σ σ Exact) (v : σ → Exact) (I J : Finset σ) : Prop where
  indep : ∀ y : σ → Exact, (∀ i ∉ I, y i = 0) →
    (∀ j ∈ J, y ⬝ᵥ col A j = 0) → y = 0
  vanished : ∀ k j, j ∈ J → B k j = 0
  row : ∀ k, ∃ z : σ → Exact, (∀ i ∉ I, z i = 0) ∧
    (∀ j, B k j = A k j - z ⬝ᵥ col A j) ∧ v k = b k - z ⬝ᵥ b

omit [LinearOrder σ] in
private theorem initial (A : Matrix σ σ Exact) (b : σ → Exact) :
    History A b A b ∅ ∅ := by
  refine ⟨fun y hy _ => funext fun i => hy i (notMem_empty _),
    fun _ j hj => (notMem_empty j hj).elim, ?_⟩
  intro k
  exact ⟨0, fun _ _ => rfl, by simp, by simp⟩

private theorem advance {I J : Finset σ} (h : History A b B v I J)
    (i j : σ) (hp : B i j ≠ 0) :
    History A b (projected B i (fun k => B k j / B i j))
      (v - v i • (fun k => B k j / B i j)) (insert i I) (insert j J) := by
  obtain ⟨p, hp₁, hp₂, hp₃⟩ := h.row i
  let y := Pi.single i (1:Exact) - p
  have hy (l) : y ⬝ᵥ col A l = B i l := by
    rw [hp₂, show y = _ - p from rfl, sub_dotProduct, single_dotProduct, one_mul]
    rfl
  have hv : y ⬝ᵥ b = v i := by
    rw [hp₃, show y = _ - p from rfl, sub_dotProduct, single_dotProduct, one_mul]
  have hy₁ (k) (hk : k ∉ I) : y k = if k = i then 1 else 0 := by
    simp [y, Pi.single_apply, hp₁ k hk]
  refine ⟨?_, ?_, ?_⟩
  · intro w hw hJ
    have hw' : w - w i • y = 0 := by
      apply h.indep
      · intro k hk
        by_cases he : k = i
        · subst k
          simp [hy₁ i hk]
        · have hki : k ∉ insert i I := by simp [he, hk]
          simp [hw k hki, hy₁ k hk, he]
      · intro l hl
        rw [sub_dotProduct, hJ _ (mem_insert_of_mem hl), smul_dotProduct, hy,
          h.vanished i l hl, smul_zero, sub_zero]
    have hwi : w i = 0 := by
      have hwj := congrArg (fun a => a ⬝ᵥ col A j) hw'
      simp only [sub_dotProduct, hJ j (mem_insert_self _ _), zero_dotProduct,
        smul_dotProduct, hy, smul_eq_mul, zero_sub, neg_eq_zero] at hwj
      exact (mul_eq_zero.mp hwj).resolve_right hp
    simpa [hwi] using hw'
  · intro k l hl
    rcases mem_insert.mp hl with rfl | hj
    · simp [projected, div_mul_cancel₀ _ hp]
    · simp [projected, h.vanished k l hj, h.vanished i l hj]
  · intro k
    obtain ⟨z, hz₁, hz₂, hz₃⟩ := h.row k
    refine ⟨z + (B k j / B i j) • y, ?_, ?_, ?_⟩
    · intro l hl
      have hli : l ≠ i := fun hli => hl (by simp [hli])
      have hlI : l ∉ I := fun hlI => hl (mem_insert_of_mem hlI)
      simp [hz₁ l hlI, hy₁ l hlI, hli]
    · intro l
      rw [add_dotProduct, smul_dotProduct, hy, smul_eq_mul, ← sub_sub, ← hz₂]
      rfl
    · rw [add_dotProduct, smul_dotProduct, hv, smul_eq_mul, ← sub_sub, ← hz₃]
      simp [mul_comm]

private theorem traced (h : State A b B v) :
    ∃ I J, History A b B v I J := by
  induction h with
  | start => exact ⟨∅, ∅, initial A b⟩
  | next _ i j hp ih =>
    obtain ⟨I, J, ht⟩ := ih
    exact ⟨_, _, advance ht i j hp⟩

private theorem row_solution {I J : Finset σ}
    (h : History A b B v I J) (ha : ∀ i j, Height L (A i j))
    {k : σ} {z : σ → Exact} (hz : ∀ i ∉ I, z i = 0)
    (he : ∀ j, B k j = A k j - z ⬝ᵥ col A j) (i : σ) :
    Height (solutionBits (Fintype.card σ) L) (z i) := by
  let G : Matrix ↥J σ Exact := Matrix.of fun j l => A l j
  have hg (j l) : Height L (G j l) := ha l j
  have ht (j : ↥J) : Height L (A k j) := ha k j
  refine sparse_solution (A := G) (x := z) hg ht ?_ ?_ i
  · intro w hw hwG
    apply h.indep w (fun l hl => hw _ (hz _ hl))
    intro j hj
    rw [dotProduct_comm]
    exact hwG ⟨j,hj⟩
  · intro j
    rw [dotProduct_comm]
    exact (sub_eq_zero.mp ((he j.val).symm.trans (h.vanished _ _ j.property))).symm

omit [LinearOrder σ] in
theorem dot_height {u w : σ → Exact} {H : ℕ}
    (hu : ∀ i, Height L (u i)) (hw : ∀ i, Height H (w i)) :
    Height (Fintype.card σ * (L+H+1)) (u ⬝ᵥ w) := by
  simpa only [card_univ, dotProduct] using Height.sum univ _ (fun i _ => (hu i).mul (hw i))

def stateBits (d L : ℕ) := L + d * (solutionBits d L + L + 1) + 1

/-- No composition of denominator bounds over the depth of the
elimination is needed. Each intermediate row is obtained from the
original data and a solution on the pivot submatrix. -/
theorem State.height (h : State A b B v)
    (ha : ∀ i j, Height L (A i j)) (hb : ∀ i, Height L (b i)) :
    (∀ i j, Height (stateBits (Fintype.card σ) L) (B i j)) ∧
    (∀ i, Height (stateBits (Fintype.card σ) L) (v i)) := by
  obtain ⟨I, J, hist⟩ := traced h
  constructor
  · intro i j
    obtain ⟨z, hz, hm, _⟩ := hist.row i
    have hu := row_solution hist ha hz hm
    rw [hm]
    exact (ha _ _).sub (dot_height hu (fun k => ha k j))
  · intro i
    obtain ⟨z, hz, hm, he⟩ := hist.row i
    have hu := row_solution hist ha hz hm
    rw [he]
    exact (hb _).sub (dot_height hu hb)

theorem State.pivot_ratio (h : State A b B v)
    (ha : ∀ i j, Height L (A i j)) (hb : ∀ i, Height L (b i)) (i j k : σ) :
    Height (5 * stateBits (Fintype.card σ) L) (B k j / B i j) := by
  have hm := (h.height ha hb).1
  rw [div_eq_mul_inv]
  exact ((hm k j).mul (hm i j).inv).mono (by omega)

/-- The return value of each recursive call is small, including calls
whose remaining list is a strict suffix of the original column order. -/
theorem State.returns (h : State A b B v)
    (ha : ∀ i j, Height L (A i j)) (hb : ∀ i, Height L (b i)) (js : List σ) :
    let d := Fintype.card σ
    let H := solutionBits d (stateBits d L)
    match eliminate js B v with
    | .inl x => ∀ i, Height H (x i)
    | .inr y => ∀ i, Height H (y i) := by
  obtain ⟨hu, hv⟩ := h.height ha hb
  exact elimination_on js hu hv

end Intermediate

section Local

variable {σ : Type*} [Fintype σ] {A : Matrix σ σ Exact} {b : σ → Exact}
  {c : Exact} {d : ℕ}

/-- The height after substituting zero or one in a subset of the variables. -/
def restrictedBits (d L : ℕ) :=
  L + (2 + d*(L+1)) + 1 + (d*(d*(L+1)+1) + 1)

omit [Fintype σ] in
theorem restricted_constant (ha : ∀ i j, Height L (A i j))
    (hb : ∀ i, Height L (b i)) (hc : Height L c) (T : Finset σ)
    (ht : T.card ≤ d) :
    Height (restrictedBits d L) (activeConstant A b c T) := by
  have h₁ := Height.sum T b (fun i _ => hb i)
  have h₂ := Height.sum T (fun i => ∑ k ∈ T, A i k) (fun i _ =>
    Height.sum T (A i) (fun k _ => ha i k))
  refine ((hc.add h₁).add h₂).mono ?_
  have h₃ : T.card * (L+1) ≤ d*(L+1) := Nat.mul_le_mul_right _ ht
  have h₄ : T.card * (T.card*(L+1)+1) ≤ d*(d*(L+1)+1) := by gcongr
  unfold restrictedBits
  omega

omit [Fintype σ] in
theorem restricted_linear [DecidableEq σ] (ha : ∀ i j, Height L (A i j))
    (hb : ∀ i, Height L (b i)) (J S T : Finset σ) (ht : T.card ≤ d)
    (i : ↥(J \ S)) :
    Height (restrictedBits d L) (activeLinear A b J S T i) := by
  have h₂ : Height 2 (2 : Exact) := by simpa only [Nat.cast_ofNat] using Height.nat 2
  have h₁ := Height.sum T (A i) (fun k _ => ha i k)
  have h₃ : T.card * (L+1) ≤ d*(L+1) := Nat.mul_le_mul_right _ ht
  exact ((hb i).add (h₂.mul h₁)).mono (by unfold restrictedBits; omega)

theorem nat_height {j : ℕ} (h : j ≤ 2 ^ L) : Height L (j : Exact) := by
  refine ⟨⟨1, by decide, Nat.one_le_two_pow, RingHom.mem_range.mpr ⟨j, by simp⟩⟩, ?_⟩
  rw [map_natCast, Complex.norm_natCast]
  exact_mod_cast h

def vertexBits (d L M : ℕ) := M * restrictedBits d L + 4 * (M*M)

/-- Vertex entries are divided powers of a single restricted constant. -/
theorem vertex_height (ha : ∀ i j, Height L (A i j))
    (hb : ∀ i, Height L (b i)) (hc : Height L c) (T : Finset σ)
    (r : Fin (M+1)) :
    Height (vertexBits (Fintype.card σ) L M) (vertexColumn M A b c T r) := by
  have hr : r.val ≤ M := Nat.le_of_lt_succ r.isLt
  have h₁ := restricted_constant ha hb hc T (card_le_univ T)
  have h₂ := nat_height (fact_le r.val)
  rw [vertexColumn, div_eq_mul_inv]
  refine ((h₁.pow r.val).mul h₂.inv).mono ?_
  unfold vertexBits
  gcongr

end Local

section Rows

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d Z : ℕ}

omit [Fintype σ] in
private theorem read_height (a : Entry σ M) (i : σ) (s : Bool) (j : ℕ) :
    Height 0 (readChild M i s j (Pi.single a (1 : Exact))) := by
  unfold readChild
  split
  · rw [LinearMap.proj_apply, Pi.single_apply]
    split
    · exact Height.one _
    · exact Height.zero _
  · exact Height.zero _

def boundaryBits (d Z : ℕ) := d + d * (Z + 1 + 1) + 1

private theorem boundary_height (hd : Fintype.card σ ≤ d) {z : σ → Exact}
    (hz : ∀ i, Height Z (z i)) (a : Entry σ M) (j : ℕ) (s : Bool) :
    Height (d * (Z + 1 + 1))
      (∑ i, z i * (readChild M i true j (Pi.single a (1 : Exact)) -
        readChild M i s j (Pi.single a 1))) := by
  refine (Height.sum univ _ (fun i _ => (hz i).mul
    ((read_height a i true j).sub (read_height a i s j)))).mono ?_
  rw [card_univ]
  exact Nat.mul_le_mul_right _ hd

theorem translated_height (hd : Fintype.card σ ≤ d) {z : σ → Exact}
    (hz : ∀ i, Height Z (z i)) (a : Entry σ M) (j : ℕ) :
    Height (boundaryBits d Z) (translatedRow M z j (Pi.single a 1)) := by
  simp only [translatedRow, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul]
  refine ((Height.sum univ _ (fun i _ => read_height a i true j)).add
    (boundary_height hd hz a j false)).mono ?_
  rw [card_univ]
  unfold boundaryBits
  simp only [zero_add, mul_one]
  omega

theorem kernel_height (hd : Fintype.card σ ≤ d) {v : σ → Exact}
    (hv : ∀ i, Height Z (v i)) (a : Entry σ M) (j : ℕ) :
    Height (boundaryBits d Z) (kernelRow M v j (Pi.single a 1)) := by
  simp only [kernelRow, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
  exact (boundary_height hd hv a (j+1) false).mono (by unfold boundaryBits; omega)

/-- The recurrence costs one boundary row, one scalar correction factor
and one reciprocal integer per order. -/
def stepBits (d Z P M : ℕ) :=
  4*(d+2*M) + (boundaryBits d Z + P + 1)

theorem image_height (hd : Fintype.card σ ≤ d) {z : σ → Exact} {u : Exact}
    (hz : ∀ i, Height Z (z i)) (hu : Height P u) (a : Entry σ M) (j : ℕ) (hj : j ≤ M) :
    Height ((j+1)*stepBits d Z P M) (imageRow M z u j (Pi.single a 1)) := by
  induction j with
  | zero =>
    rw [imageRow, LinearMap.smul_apply, smul_eq_mul]
    refine ((Height.nat (Fintype.card σ)).inv.mul (translated_height hd hz a 0)).mono ?_
    rw [zero_add, one_mul]
    unfold stepBits
    omega
  | succ j ih =>
    rw [imageRow, LinearMap.smul_apply, smul_eq_mul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    have he : Height (Fintype.card σ + 2 * (j+1)) ((Fintype.card σ : Exact) + 2*↑(j+1 : ℕ)) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        Height.nat (Fintype.card σ + 2 * (j+1))
    refine (he.inv.mul ((translated_height hd hz a (j+1)).add
      (hu.mul (ih (by omega))))).mono ?_
    rw [Nat.add_mul (j+1) 1 (stepBits d Z P M), one_mul]
    unfold stepBits
    omega

end Rows

section Matrices

variable {σ : Type*} [Fintype σ] [LinearOrder σ] {A : Matrix σ σ Exact}
  {b : σ → Exact} {c : Exact} {d : ℕ}

def directionBits (d L : ℕ) := 8 + solutionBits d L

def correctionBits (d L : ℕ) :=
  (2 + L) + d * (directionBits d L + L + 1) + 1

def matrixBits (d L M : ℕ) :=
  (M+1) * stepBits d (directionBits d L) (correctionBits d L) M

theorem solved_height (hd : Fintype.card σ ≤ d)
    (ha : ∀ i j, Height L (A i j)) (hb : ∀ i, Height L (b i)) (hc : Height L c)
    (i : σ) (t : Bool) (r k : Fin (M+1)) :
    Height (matrixBits d L M) (solvedMatrix M A b c i t r k) := by
  have h₂ : Height 2 (2 : Exact) := by simpa only [Nat.cast_ofNat] using Height.nat 2
  have hw := elimination_height ha hb
  simp only [solvedMatrix, Matrix.of_apply, solvedRow]
  split
  · cases e : eliminate (univ.sort (· ≤ ·)) A b with
    | inl x =>
      rw [e] at hw
      let z := (2:Exact)⁻¹ • x
      have hz (j : σ) : Height (directionBits d L) (z j) :=
        (h₂.inv.mul (hw j)).mono (Nat.add_le_add_left (solutionBits_mono hd le_rfl) _)
      have hu : Height (correctionBits d L) (2*c - z ⬝ᵥ b) := by
        have hv := Height.sum univ (fun j => z j * b j)
          (fun j _ => (hz j).mul (hb j))
        rw [card_univ] at hv
        exact ((h₂.mul hc).sub hv).mono (by unfold correctionBits; gcongr)
      exact (image_height hd hz hu (i,t,k) r.val (Nat.le_of_lt_succ r.isLt)).mono
        (Nat.mul_le_mul_right _ r.isLt)
    | inr y =>
      rw [e] at hw
      have hy (j : σ) : Height (directionBits d L) (y j) :=
        (hw j).mono ((solutionBits_mono hd le_rfl).trans (Nat.le_add_left _ _))
      apply (kernel_height hd hy (i,t,k) r.val).mono
      unfold matrixBits
      exact (show boundaryBits d (directionBits d L) ≤
          stepBits d (directionBits d L) (correctionBits d L) M by unfold stepBits; omega).trans
        (Nat.le_mul_of_pos_left _ (by omega))
  · exact Height.zero _

/-- Uniform bit bound on every transition, including the padded rows. -/
theorem transition_height (ha : ∀ i j, Height L (A i j)) (hb : ∀ i, Height L (b i))
    (hc : Height L c) (J S T : Finset σ) (i : σ) (t : Bool) (r k : Fin (M+1)) :
    Height (matrixBits (Fintype.card σ) (restrictedBits (Fintype.card σ) L) M)
      (transitions M A b c J S T i t r k) := by
  unfold transitions
  split
  · have hd : Fintype.card ↥(J \ S) ≤ Fintype.card σ := by
      rw [Fintype.card_coe]
      exact card_le_univ _
    refine solved_height hd ?_ (restricted_linear ha hb J S T (card_le_univ T))
      (restricted_constant ha hb hc T (card_le_univ T)) _ _ _ _
    intro u v
    exact (ha u v).mono (by unfold restrictedBits; omega)
  · exact Height.zero _

end Matrices

section Encodings

/-- A direct input condition on the two reduced fractions. This condition
includes numerator sizes. For example the reciprocal of a large integer
has denominator of the same bit length as the integer. -/
def Within (L : ℕ) (x : Exact) :=
  Fits L x ∧ |x.re.num| ≤ (2:ℤ)^L ∧ |x.im.num| ≤ (2:ℤ)^L

private theorem rat_size (r : ℚ) (h : |r.num| ≤ (2:ℤ)^L) : |(r : ℝ)| ≤ 2^L := by
  have h₁ : |(r.num : ℝ)| ≤ 2^L := by exact_mod_cast h
  have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast Rat.pos r
  have hv := congrArg (fun t : ℚ => (t : ℝ)) (Rat.num_div_den r)
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at hv
  rw [← hv, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ r.den)]
  exact (div_le_self (abs_nonneg _) hd).trans h₁

theorem Within.height (hx : Within L x) : Height (2*(L+1)) x := by
  obtain ⟨⟨hr, hi⟩, h, h'⟩ := hx
  refine of_fits ⟨hr.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),
    hi.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩ ?_
  rw [pow_succ, mul_two]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (rat_size x.re h) (rat_size x.im h'))

private theorem num_size (r : ℚ) (hd : r.den ≤ 2^L) (hr : |(r : ℝ)| ≤ 2^L) :
    |r.num| ≤ (2:ℤ)^(2*L) := by
  have hv := congrArg (fun t : ℚ => (t : ℝ)) (Rat.den_mul_eq_num r)
  simp only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] at hv
  have hd' : (r.den:ℝ) ≤ 2^L := by exact_mod_cast hd
  have hu : |(r.num:ℝ)| ≤ 2^(2*L) := by
    rw [← hv, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ r.den), two_mul, pow_add]
    exact mul_le_mul hd' hr (abs_nonneg _) (by positivity)
  exact_mod_cast hu

theorem Height.within (hx : Height L x) : Within (2*L) x :=
  ⟨(hx.mono (by omega : L ≤ 2*L)).fits,
   num_size _ hx.fits.1 ((Complex.abs_re_le_norm _).trans hx.size),
   num_size _ hx.fits.2 ((Complex.abs_im_le_norm _).trans hx.size)⟩

end Encodings

section Precision

variable {σ : Type*} [Fintype σ] [LinearOrder σ]
  {A : Matrix σ σ Exact} {b : σ → Exact} {c : Exact}

/-- A single polynomial upper bound for all the entries encountered in
the denominator scan. Here d is the original number of integration
variables, N the Taylor degree, and L the input bit bound. -/
def entryBits (d N L : ℕ) :=
  let s := 2*(L+1)
  matrixBits d (restrictedBits d s) (N+d) + vertexBits d s (N+d)

theorem local_entries (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact) (N : ℕ)
    (hin : ∀ i, Within L (input A b c i)) :
    let d := Fintype.card σ
    let M := N + d
    let H := entryBits d N L
    (∀ S T i t r k, Height H (transitions M A b c univ S T i t r k)) ∧
    (∀ T r, Height H (vertexColumn M A b c T r)) := by
  have ha (i j : σ) : Height (2*(L+1)) (A i j) := (hin (some (.inr (i,j)))).height
  have hb (i : σ) : Height (2*(L+1)) (b i) := (hin (some (.inl i))).height
  have hc : Height (2*(L+1)) c := (hin none).height
  exact ⟨fun _ _ _ _ _ _ =>
      (transition_height ha hb hc _ _ _ _ _ _ _).mono (Nat.le_add_right _ _),
    fun _ _ => (vertex_height ha hb hc _ _).mono (Nat.le_add_left _ _)⟩

/-- The numerators as well as the denominators of the local data have
polynomial bit length. This includes every padded or unused entry. -/
theorem entry_encoding (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact) (N : ℕ)
    (hin : ∀ i, Within L (input A b c i)) :
    let d := Fintype.card σ
    let M := N + d
    let H := 2 * entryBits d N L
    (∀ S T i t r k, Within H (transitions M A b c univ S T i t r k)) ∧
    (∀ T r, Within H (vertexColumn M A b c T r)) := by
  obtain ⟨hw, hv⟩ := local_entries A b c N hin
  exact ⟨fun S T i t r k => (hw S T i t r k).within,
    fun T r => (hv T r).within⟩

theorem scan_bound (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact) (N : ℕ)
    (hin : ∀ i, Within L (input A b c i)) :
    let d := Fintype.card σ
    let M := N + d
    (scan (transitions M A b c univ) (vertexColumn M A b c) univ).val ≤ entryBits d N L := by
  obtain ⟨hw, hv⟩ := local_entries A b c N hin
  exact scan_le (fun S _ T _ i _ t r k => (hw S T i t r k).fits)
    (fun T _ r => (hv T r).fits)

def precisionBits (d N L : ℕ) :=
  entryBits d N L * (d+1) + (2*L*(d+d*d+1)*N + N*N + (2*N+1)*(2*N+1)*d) + 4

/-- Bit length of the modulus in the executable moment calculation.
The only hypothesis bounds the explicit polynomial input. The elimination
outputs and local transition data require no separate height assumptions. -/
theorem compute_precision (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact) (N : ℕ)
    (hin : ∀ i, Within L (input A b c i)) :
    let d := Fintype.card σ
    let D := denominator (inputDen A b c) N d
    let w := transitions (N + d) A b c univ
    let v := vertexColumn (N + d) A b c
    bits D ((scan w v univ).val * (d+1)) ≤ precisionBits d N L := by
  obtain ⟨hw, hv⟩ := local_entries A b c N hin
  exact compute_bits_le A b c N L _ (fun i => (hin i).1)
    (fun S _ T _ i _ t r k => (hw S T i t r k).fits) (fun T _ r => (hv T r).fits)

end Precision

theorem precision_mono {d d' N N' : ℕ} (hd : d ≤ d') (hn : N ≤ N') (hL : L ≤ M) :
    precisionBits d N L ≤ precisionBits d' N' M := by
  unfold precisionBits entryBits vertexBits matrixBits stepBits correctionBits directionBits
    solutionBits minorBits restrictedBits boundaryBits
  dsimp only
  gcongr

private theorem diagonal_precision (s : ℕ) :
    precisionBits (s+1) (s+1) (s+1) ≤ 4096 * (s+1)^9 := by
  unfold precisionBits entryBits vertexBits matrixBits stepBits correctionBits directionBits
    solutionBits minorBits restrictedBits boundaryBits
  zify
  rw [← sub_nonneg]
  ring_nf
  positivity

/-- One monomial bound for the entire precision expression. -/
theorem precision_polynomial (d N L : ℕ) :
    precisionBits d N L ≤ 4096 * (d+N+L+1)^9 :=
  (precision_mono (by omega) (by omega) (by omega)).trans (diagonal_precision (d+N+L))

section Final

variable {σ : Type*} [Fintype σ] [LinearOrder σ]

/-- Combined result for the power-of-two precision of computeTaylor
and the two signed numerators and positive denominators at every local
entry. No size estimates for pivots, directions or rows are supplied. -/
theorem main (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact) (N : ℕ)
    (hin : ∀ i, Within L (input A b c i)) :
    let d := Fintype.card σ
    let M := N+d
    let H := 4096 * (d+N+L+1)^9
    let D := denominator (inputDen A b c) N d
    let w := transitions M A b c univ
    let v := vertexColumn M A b c
    bits D ((scan w v univ).val * (d+1)) ≤ H ∧
      (∀ S T i t r k, Fits H (w S T i t r k)) ∧
      (∀ T r, Fits H (v T r)) ∧
      (∀ S T i t r k, Within (2*H) (w S T i t r k)) ∧
      (∀ T r, Within (2*H) (v T r)) := by
  let d := Fintype.card σ
  have he : entryBits d N L ≤ 4096 * (d+N+L+1)^9 := by
    refine le_trans ?_ (precision_polynomial _ _ _)
    unfold precisionBits
    rw [Nat.mul_succ]
    omega
  obtain ⟨hw,hv⟩ := local_entries A b c N hin
  exact ⟨(compute_precision A b c N hin).trans (precision_polynomial _ _ _),
    fun S T i t r k => ((hw S T i t r k).mono he).fits,
    fun T r => ((hv T r).mono he).fits,
    fun S T i t r k => ((hw S T i t r k).mono he).within,
    fun T r => ((hv T r).mono he).within⟩

end Final

section Leaf

open DLog.IntegralError

variable {ℓ L : ℕ}

/-- The multiplier used to scale the quadratic is already on the
binary grid, so it contributes only 256ℓ bits. -/
theorem pi_height (hℓ : 0 < ℓ) : Height (256*ℓ) (dyadicPi ℓ : Exact) := by
  refine ⟨⟨2^(256*ℓ), by positivity, le_rfl, ?_⟩, ?_⟩
  · let z := (rationalCode (256*ℓ) (DLog.Constants.piApprox (256*ℓ), 0)).1
    have he : dyadicPi ℓ = (z:ℚ) / 2^(256*ℓ) := rfl
    exact RingHom.mem_range.mpr ⟨z, by
      rw [he, map_intCast, Nat.cast_pow, Nat.cast_ofNat, Rat.cast_div,
        Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat,
        mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]⟩
  · obtain ⟨h₀, h₁, _⟩ := dyadicPi_error hℓ
    rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h₀]
    have h₃ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2 ≤ 256*ℓ by omega)
    norm_num at h₃
    exact h₁.le.trans h₃

def modulusBits {σ : Type*} [Fintype σ] [LinearOrder σ]
    (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact) (N : ℕ) :=
  let d := Fintype.card σ
  let D := denominator (inputDen A b c) N d
  let w := transitions (N + d) A b c univ
  let v := vertexColumn (N + d) A b c
  bits D ((scan w v univ).val * (d+1))

/-- Specialization to the actual scaled Gaussian rational data of one
integration point. The bound is stated on the unscaled coefficients. -/
theorem leaf_precision (p : Leaf) (hℓ : 0 < ℓ)
    (hin : ∀ i, Within L (input p.A p.u p.c i)) :
    let a := (dyadicPi ℓ : Exact)
    modulusBits (a • p.A) (a • p.u) (a*p.c) p.degree ≤
      4096 * (p.dim + p.degree + 2*(256*ℓ + 2*(L+1)) + 1)^9 := by
  let a := (dyadicPi ℓ : Exact)
  have h (i) : Within (2*(256*ℓ + 2*(L+1))) (input (a • p.A) (a • p.u) (a*p.c) i) := by
    have he : input (a • p.A) (a • p.u) (a*p.c) i = a * input p.A p.u p.c i := by
      rcases i with _|⟨_ | ⟨_, _⟩⟩ <;> rfl
    rw [he]
    exact ((pi_height hℓ).mul (hin i).height).within
  have h' := (compute_precision _ _ _ p.degree h).trans (precision_polynomial _ _ _)
  simpa only [modulusBits, Fintype.card_fin] using h'

end Leaf

end FaceHeight
