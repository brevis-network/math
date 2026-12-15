import DLog.Polyspace.MomentDenominator

/-!
# Recover all divided moments before choosing a scalar

One traversal over the faces of the cube suffices for every coefficient
of the integrated Taylor polynomial. Its modulus depends on the original
Gaussian rational quadratic and the degree, independently of the scalar
later used in Horner evaluation. A magnitude guard accounts for large
individual moments even when the sum at the chosen scalar is small.
-/

namespace DLog.MomentTable

open Finset MeasureTheory ModularIntegral FaceMoments IntegralError
open MomentDenominator (shared shared_pos shared_clears shared_le)

section Decode

/-- Recover a component of magnitude at most B. The residue still has
multiplier D. Increasing the recovery denominator to D*B amounts to
decoding the smaller value x/B before rescaling it. -/
def decodeRow (D u B : ℕ) (x : ModularIntegral.Mod (bits (D*B) u)) : Exact :=
  B * recover (D*B) u x

theorem decodeRow_eq {D B : ℕ} (hD : 0 < D) (hB : 0 < B) (u : ℕ)
    {x : Exact} (hx : ‖asComplex x‖ ≤ B) (z : Whole) (hz : (D : Exact)*x = whole z) :
    decodeRow D u B ((2 : ModularIntegral.Mod (bits (D*B) u))^u * modWhole _ z) = x := by
  have hb : (B : Exact) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have he : ((D*B : ℕ) : Exact)*(x / B) = whole z := by
    rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ hb, hz]
  have hs : ‖asComplex (x / B)‖ ≤ 2 := by
    rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast,
      div_le_iff₀ (by positivity : (0 : ℝ) < B)]
    linarith [Nat.cast_nonneg (α := ℝ) B]
  rw [decodeRow, recover_eq (Nat.mul_pos hD hB) u (components_le hs) z he,
    mul_div_cancel₀ _ hb]

variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] [Fintype κ] {n : ℕ}

/-- Build the stored matrix once, then read the requested orders from a
single column. All rows use the same scale, denominator and modulus. -/
def readRows (w : Edges ι κ) (v : Vertices ι κ) (J : Finset ι)
    (row : Fin n → κ) (col : κ) (h D B : ℕ) : Vector Exact n :=
  let u := h * (J.card + 1)
  let t := (tableRun (bits (D*B) u) h w v J).val
  Vector.ofFn fun i => decodeRow D u B (D * t.read (row i) col)

theorem readRows_eq {w : Edges ι κ} {v : Vertices ι κ} {J : Finset ι}
    {q : Finset ι → Finset ι → κ → Exact} {h D B : ℕ}
    (hr : FacePaths.ColumnRecurrence w q J) (hv : ∀ S ⊆ J, v S = q J S)
    (hs : Admissible w v J h) (row : Fin n → κ) (col : κ)
    (hD : 0 < D) (hB : 0 < B) (i : Fin n)
    (hden : (D : Exact) * q ∅ ∅ (row i) ∈ whole.range)
    (hm : ‖asComplex (q ∅ ∅ (row i))‖ ≤ B) :
    (readRows w v J row col h D B).get i = q ∅ ∅ (row i) := by
  obtain ⟨z, hz⟩ := RingHom.mem_range.mp hden
  have H := modular_sum (D := D) hr hv hs (fun _ : Unit => row i) col
    (bits (D*B) (h * (J.card + 1))) z (by simpa only [Fintype.sum_unique] using hz.symm)
  simp only [Fintype.sum_unique] at H
  simp only [readRows, Vector.get_ofFn, tableRun_eq]
  rw [H, decodeRow_eq hD hB _ hm z hz.symm]

end Decode

/-- The smaller of a power bound and the exponential series bound.
Here C is a nonnegative integer bounding the norm of the polynomial. -/
def guardBits (C N : ℕ) := min (Nat.clog 2 (C+1) * N) (2*C)

theorem guardBits_bound {x : ℝ} (hx : 0 ≤ x) {C N j : ℕ} (hc : x ≤ C) (hj : j ≤ N) :
    x^j / j.factorial ≤ (2 : ℝ)^(guardBits C N) := by
  have hp : x^j / j.factorial ≤ (2 : ℝ)^(Nat.clog 2 (C+1) * N) := by
    rw [pow_mul]
    have h : x ≤ (2 : ℝ)^Nat.clog 2 (C+1) := hc.trans (by
      exact_mod_cast (Nat.le_succ C).trans (Nat.le_pow_clog (by decide : 1 < 2) _))
    refine (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos j)).trans ?_
    exact (pow_le_pow_left₀ hx h j).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hj)
  have he : x^j / j.factorial ≤ (2 : ℝ)^(2*C) := by
    refine (Real.pow_div_factorial_le_exp x hx j).trans ((Real.exp_le_exp.mpr hc).trans ?_)
    rw [pow_mul, show Real.exp C = Real.exp 1 ^ C by
      simpa only [mul_one] using Real.exp_nat_mul 1 C]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
  unfold guardBits
  rcases min_choice (Nat.clog 2 (C+1)*N) (2*C) with h|h
  · rwa [h]
  · rwa [h]

/-- A single factor bounding the magnitude of every unscaled moment. -/
def guardFactor (p : Leaf) : ℕ := 2 ^ guardBits ⌈p.height⌉₊ p.degree

theorem moment_bound (p : Leaf) {j : ℕ} (hj : j ≤ p.degree) :
    ‖asComplex (moment (polynomial p.A p.u p.c) j)‖ ≤ (guardFactor p : ℝ) := by
  rw [moment_integral]
  refine cube_norm fun x hx => ?_
  rw [eval_polynomial, norm_div, norm_pow, Complex.norm_natCast]
  have h : ‖p.q x‖ ≤ (⌈p.height⌉₊ : ℝ) :=
    (p.height_bound x hx).trans (by exact_mod_cast Nat.le_ceil p.height)
  simpa only [guardFactor, Nat.cast_pow, Nat.cast_ofNat, Leaf.q, quadratic, realize] using
    guardBits_bound (norm_nonneg _) h hj

/-- One vector of exact Gaussian rational moments, including order zero. -/
def compute (p : Leaf) : Vector Exact (p.degree+1) :=
  let d := Fintype.card (Fin p.dim)
  let M := p.degree + d
  let w := transitions M p.A p.u p.c univ
  let v := vertexColumn M p.A p.u p.c
  readRows w v univ (fun j => ⟨j.val, by dsimp [M]; omega⟩) 0
    (scan w v univ).val (shared p) (guardFactor p)

theorem compute_eq (p : Leaf) (j : Fin (p.degree+1)) :
    (compute p).get j = moment (polynomial p.A p.u p.c) j.val := by
  let d := Fintype.card (Fin p.dim)
  let M := p.degree + d
  let row : Fin (p.degree+1) → Fin (M+1) := fun i => ⟨i.val, by dsimp [M]; omega⟩
  have hj : j.val ≤ p.degree := Nat.le_of_lt_succ j.isLt
  have hrow : indexedColumn M p.A p.u p.c univ ∅ ∅ (row j) =
      moment (polynomial p.A p.u p.c) j.val := by
    rw [indexed_root, column, if_pos (by dsimp [row, M, d]; omega)]
  refine (readRows_eq (transitions_correct M p.A p.symm p.u p.c univ)
    (fun B _ => (indexed_vertex M p.A p.u p.c univ B).symm) (scan_admissible _ _ _)
    row 0 (shared_pos p)
    (by unfold guardFactor; positivity : 0 < guardFactor p) j ?_ ?_).trans hrow
  · rw [hrow]
    exact shared_clears p hj
  · rw [hrow]
    exact moment_bound p hj

/-- Descending evaluation uses one accumulator and no table of powers. -/
def horner {R : Type*} [Semiring R] (a : R) : (n : ℕ) → (Fin n → R) → R
  | 0, _ => 0
  | n+1, f => f 0 + a * horner a n (fun i => f i.succ)

theorem horner_eq {R : Type*} [Semiring R] (a : R) (n : ℕ) (f : Fin n → R) :
    horner a n f = ∑ i, a^i.val * f i := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner, ih, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.val_succ, pow_succ', mul_assoc]

/-- Choose a scalar only after recovering the complete column. -/
def evaluateAt (p : Leaf) (a : Exact) : Exact :=
  let rows := compute p
  horner a (p.degree+1) rows.get

/-- This interpretation also permits non-rational scalars, including π.
Only the final Horner loop uses complex operations. -/
noncomputable def valueAt (p : Leaf) (a : ℂ) : ℂ :=
  let rows := compute p
  horner a (p.degree+1) (fun j => asComplex (rows.get j))

theorem evaluateAt_eq (p : Leaf) (a : Exact) :
    asComplex (evaluateAt p a) = valueAt p (asComplex a) := by
  simp only [evaluateAt, valueAt, horner_eq, map_sum, map_mul, map_pow]

theorem valueAt_integral (p : Leaf) (a : ℂ) :
    valueAt p a = ∫ x in Set.Icc (0 : Fin p.dim → ℝ) 1,
      partialExp p.degree (a * p.q x) := by
  rw [valueAt, horner_eq]
  simp only [compute_eq, moment_integral, eval_polynomial]
  change (∑ j : Fin (p.degree+1), a^j.val * ∫ x in Set.Icc (0 : Fin p.dim → ℝ) 1,
    p.q x ^ j.val / j.val.factorial) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => a^j * ∫ x in Set.Icc (0 : Fin p.dim → ℝ) 1,
    p.q x ^ j / j.factorial)]
  have hc := p.continuous_q
  simp only [partialExp]
  rw [integral_finsetSum _ (fun i _ =>
    (show Continuous (fun x => (a * p.q x) ^ i / (i.factorial : ℂ)) by
      fun_prop).integrableOn_Icc)]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_pow, mul_div_assoc, integral_const_mul]

/-- With the same degree and dyadic π, deferring the scalar leaves even
the exact Gaussian rational result of the previous routine unchanged. -/
theorem moments_eq {p : Leaf} {ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Valid ℓ) :
    evaluateAt p (dyadicPi ℓ : Exact) = p.moments ℓ := by
  apply asComplex.injective
  rw [evaluateAt_eq, valueAt_integral, map_ratCast, ← Complex.ofReal_ratCast,
    Leaf.moments_eq hℓ hp, faceTotal_eq]
  rfl

section Precision

open FaceHeight (Within Height)

/-- Actual exponent of the modulus for the shared traversal. -/
def modulusBits (p : Leaf) :=
  let d := Fintype.card (Fin p.dim)
  let M := p.degree + d
  let w := transitions M p.A p.u p.c univ
  let v := vertexColumn M p.A p.u p.c
  bits (shared p * guardFactor p) ((scan w v univ).val * (d+1))

theorem encoding_size (p : Leaf) : shared p * guardFactor p ≤ 2^modulusBits p := by
  refine (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) ?_)
  unfold modulusBits bits
  dsimp only
  omega

/-- After centering and reduction, every component still fits a
polynomial number of bits. This applies to every row, including order 0. -/
theorem row_size (p : Leaf) (j : Fin (p.degree+1)) :
    Within (2 * modulusBits p) ((compute p).get j) := by
  have hd := shared_pos p
  have hb : 0 < guardFactor p := by unfold guardFactor; positivity
  have he := encoding_size p
  rw [compute_eq]
  have hj := Nat.le_of_lt_succ j.isLt
  apply Height.within
  refine ⟨⟨shared p, hd, (Nat.le_mul_of_pos_right _ hb).trans he, shared_clears p hj⟩,
    (moment_bound p hj).trans ?_⟩
  exact_mod_cast (Nat.le_mul_of_pos_left _ hd).trans he

private theorem weight_le {z : Exact} {L : ℕ} (h : Within L z) :
    weight z ≤ (2 : ℚ)^(2*(L+1)+1) := by
  have hr : |(z.re : ℝ)| ≤ 2^(2*(L+1)) :=
    (Complex.abs_re_le_norm (asComplex z)).trans h.height.size
  have hi : |(z.im : ℝ)| ≤ 2^(2*(L+1)) :=
    (Complex.abs_im_le_norm (asComplex z)).trans h.height.size
  rw [weight, pow_succ, mul_two]
  exact_mod_cast add_le_add hr hi

/-- A bound on the magnitude guard in terms of coefficient sizes. -/
theorem guardBits_le (p : Leaf) {L : ℕ} (hin : ∀ i, Within L (input p.A p.u p.c i)) :
    guardBits ⌈p.height⌉₊ p.degree ≤ (p.dim*p.dim+p.dim+1+2*(L+1)+2)*p.degree := by
  let a := 2*(L+1)+1
  let m := p.dim*p.dim+p.dim+1
  have hq : p.height ≤ ((2^(m+a) : ℕ) : ℚ) := by
    have h₁ : (∑ i, ∑ j, weight (p.A i j)) ≤ ∑ _i : Fin p.dim, ∑ _j : Fin p.dim, (2 : ℚ)^a :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => weight_le (hin (.some (.inr (i,j))))
    have h₂ : (∑ i, weight (p.u i)) ≤ ∑ _i : Fin p.dim, (2 : ℚ)^a :=
      sum_le_sum fun i _ => weight_le (hin (.some (.inl i)))
    refine (add_le_add (add_le_add h₁ h₂) (weight_le (hin none))).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_add (2 : ℚ) m a]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show (m : ℚ) ≤ 2^m by exact_mod_cast Nat.lt_two_pow_self.le)
      (show 0 ≤ (2 : ℚ)^a by positivity))
    dsimp only [a, m]
    push_cast
    exact le_of_eq (by ring)
  have ht : ⌈p.height⌉₊ + 1 ≤ 2^(m+a+1) := by
    rw [pow_succ]
    have := Nat.ceil_le.mpr hq
    have hp : 0 < 2^(m+a) := by positivity
    omega
  refine (min_le_left _ _).trans (Nat.mul_le_mul_right _
    ((Nat.clog_le_of_le_pow ht).trans ?_))
  dsimp only [m, a]
  omega

/-- Widening the modulus to recover separate moments has an additive
cost in bits. No denominator of the later Horner argument occurs here. -/
theorem precision (p : Leaf) {L : ℕ} (hin : ∀ i, Within L (input p.A p.u p.c i)) :
    modulusBits p ≤ 4096 * (p.dim+p.degree+L+1)^9 +
      (p.dim*p.dim+p.dim+1+2*(L+1)+2)*p.degree := by
  have grow (D u e : ℕ) : bits (D * 2^e) u ≤ bits D u + e := by
    have hd : D * 2^e ≤ 2^(Nat.clog 2 D + e) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    have := Nat.clog_le_of_le_pow hd
    unfold bits
    omega
  have h := (FaceHeight.compute_precision p.A p.u p.c p.degree hin).trans
    (FaceHeight.precision_polynomial _ _ _)
  have hd := Fintype.card_fin p.dim
  refine (grow _ _ _).trans (Nat.add_le_add ?_ (guardBits_le p hin))
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.clog_mono_right 2 (shared_le p)) _) _) ?_
  simpa only [hd, bits] using h

/-- Uniform control of the accumulator for any suffix of the vector. -/
theorem horner_height {a : Exact} {n L A : ℕ} {f : Fin n → Exact}
    (ha : Height A a) (hf : ∀ i, Height L (f i)) :
    Height (n*(L+A+1)) (horner a n f) := by
  induction n with
  | zero => exact Height.zero _
  | succ n ih =>
    rw [horner, Nat.succ_mul]
    exact ((hf 0).add (ha.mul (ih (f := fun i => f i.succ)
      (fun i => hf i.succ)))).mono (by omega)

/-- The dyadic scaling now contributes to the Horner accumulator. -/
theorem evaluate_size (p : Leaf) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Within (2*((p.degree+1)*(2*(2*modulusBits p+1)+256*ℓ+1)))
      (evaluateAt p (dyadicPi ℓ)) :=
  (horner_height (f := (compute p).get) (FaceHeight.pi_height hℓ)
    (fun i => (row_size p i).height)).within

end Precision

end DLog.MomentTable
