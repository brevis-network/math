import DLog.Polyspace.MomentTable

/-!
# Centered Taylor quadrature

Translating the constant coefficient can considerably reduce the radius
in the Taylor remainder. The centered quadratic may have positive real
part. What matters is an upper bound along the entire line segment after
restoring the center. This file also specializes the estimate to one
moving axis paired with one fixed axis.
-/

namespace DLog.MomentError

open IntegralError MomentTable MeasureTheory

/-- Segment estimate for a Taylor expansion about a, with a common
upper bound on the real parts of the two endpoints. -/
theorem segment {a z : ℂ} {M : ℝ} (ha : a.re ≤ M) (hz : (a+z).re ≤ M) (N : ℕ) :
    ‖Complex.exp (a+z) - Complex.exp a * partialExp N z‖ ≤
      Real.exp M * (‖z‖^(N+1) / (N+1).factorial) := by
  rw [norm_sub_rev, Complex.exp_add, ← mul_sub, remainder,
    ← intervalIntegral.integral_const_mul]
  let g := fun t : ℝ => (Real.exp M * ‖z‖^(N+1) / N.factorial) * t^N
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le (g := g) zero_le_one
    ?_ (Continuous.intervalIntegrable (by unfold g; fun_prop) _ _)) ?_
  · refine Filter.Eventually.of_forall fun t ht => ?_
    have he : ‖Complex.exp a * Complex.exp ((1 - (t : ℂ)) * z)‖ ≤ Real.exp M := by
      rw [← Complex.exp_add, Complex.norm_exp, Real.exp_le_exp]
      rw [Complex.add_re] at hz
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith [mul_le_mul_of_nonneg_left ha ht.1.le,
        mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht.2)]
    rw [norm_mul] at he
    rw [mul_neg, ← mul_div_assoc, ← mul_assoc, ← mul_assoc, norm_neg, norm_div,
      norm_mul, norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1, Complex.norm_natCast]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (norm_nonneg z))
        (pow_nonneg (mul_nonneg ht.1.le (norm_nonneg _)) _)) (Nat.cast_nonneg _)).trans_eq ?_
    unfold g
    rw [mul_pow, pow_succ]
    ring
  · unfold g
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, one_pow, zero_pow (by omega : N + 1 ≠ 0)]
    exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

/-- The same estimate after integrating over a cube. The approximation
uses the recovered finite-ring rows and a Horner loop. -/
theorem integrated (p : Leaf) (a r : ℂ) {M H : ℝ} (ha : a.re ≤ M)
    (hz : ∀ x ∈ Set.Icc (0 : Fin p.dim → ℝ) 1, (a + r * p.q x).re ≤ M)
    (hH : ∀ x ∈ Set.Icc (0 : Fin p.dim → ℝ) 1, ‖p.q x‖ ≤ H) :
    ‖(∫ x in Set.Icc (0 : Fin p.dim → ℝ) 1, Complex.exp (a + r * p.q x)) -
      Complex.exp a * valueAt p r‖ ≤
        Real.exp M * ((‖r‖ * H)^(p.degree+1) / (p.degree+1).factorial) := by
  have hc := p.continuous_q
  have h₁ : Continuous (fun x => Complex.exp (a + r * p.q x)) := by fun_prop
  have h₂ : Continuous (fun x => Complex.exp a * partialExp p.degree (r * p.q x)) := by
    unfold partialExp
    fun_prop
  rw [valueAt_integral, ← integral_const_mul, ← integral_sub h₁.integrableOn_Icc h₂.integrableOn_Icc]
  apply cube_norm
  intro x hx
  apply (segment ha (hz x hx) p.degree).trans
  rw [norm_mul]
  gcongr
  exact hH x hx

/-- Energy a*u² + 2*b*u + c + 2*d*v + 2*e*u*v + f*v².
The centered phase is s*(2*u-1). Setting d=e=f=0 pads an interval by
an unused second coordinate. The slope may have either sign. -/
structure Mixed where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ
  s : ℚ
  convex : 0 ≤ a
  increasing : 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f

namespace Mixed

variable (w : Mixed)

/-- The minimizer includes both boundary cases and does not divide by
zero when the energy is affine in u. -/
def argmin : ℚ :=
  if 0 ≤ w.b then 0 else if w.a + w.b ≤ 0 then 1 else -w.b / w.a

def low := (w.a*w.argmin + 2*w.b)*w.argmin + w.c

def high := max (w.c + 2*w.d + w.f) (w.a + 2*w.b + w.c + 2*w.d + 2*w.e + w.f)

def center := (w.low+w.high)/2

def radiusSq := ((w.high-w.low)/2)^2 + w.s^2

def energy (u v : ℝ) :=
  (w.a:ℝ)*u^2 + 2*w.b*u + w.c + 2*w.d*v + 2*w.e*u*v + w.f*v^2

theorem min_base {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (w.low:ℝ) ≤ w.a*u^2 + 2*w.b*u + w.c := by
  have ha : (0:ℝ) ≤ w.a := by exact_mod_cast w.convex
  have hu₀ := hu.1
  have hu₁ := hu.2
  unfold low argmin
  split_ifs with h h'
  · have hb : (0:ℝ) ≤ w.b := by exact_mod_cast h
    push_cast
    linarith [mul_nonneg ha (sq_nonneg u), mul_nonneg hb hu₀]
  · have hb : (w.a:ℝ) + w.b ≤ 0 := by exact_mod_cast h'
    push_cast
    linarith [mul_nonneg ha (sq_nonneg (u-1)),
      mul_nonneg_of_nonpos_of_nonpos hb (sub_nonpos.mpr hu₁)]
  · have hpos : (0:ℝ) < w.a := by exact_mod_cast (show 0 < w.a by linarith)
    have he : (w.a:ℝ) * (-(w.b:ℝ)/w.a) = -w.b := mul_div_cancel₀ _ hpos.ne'
    push_cast
    generalize -(w.b:ℝ)/w.a = t at *
    linarith [mul_nonneg ha (sq_nonneg (u-t)), congrArg (· * (u-t)) he]

theorem energy_bounds {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (w.low:ℝ) ≤ w.energy u v ∧ w.energy u v ≤ (w.high:ℝ) := by
  have ha : (0:ℝ) ≤ w.a := by exact_mod_cast w.convex
  have hd : (0:ℝ) ≤ w.d := by exact_mod_cast w.increasing.1
  have he : (0:ℝ) ≤ w.e := by exact_mod_cast w.increasing.2.1
  have hf : (0:ℝ) ≤ w.f := by exact_mod_cast w.increasing.2.2
  have hu₀ := hu.1
  have hv₀ := hv.1
  unfold energy
  constructor
  · refine (w.min_base hu).trans ?_
    exact le_add_of_nonneg_right (by positivity) |>.trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  · have l : (w.c:ℝ) + 2*w.d + w.f ≤ w.high := by exact_mod_cast (le_max_left _ _ :
        w.c + 2*w.d + w.f ≤ w.high)
    have r : (w.a:ℝ) + 2*w.b + w.c + 2*w.d + 2*w.e + w.f ≤ w.high := by
      exact_mod_cast (le_max_right _ _ : w.a + 2*w.b + w.c + 2*w.d + 2*w.e + w.f ≤ w.high)
    linarith [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hu.2),
      mul_le_mul_of_nonneg_left r hu₀, mul_le_mul_of_nonneg_left (sq_le hu₀ hu.2) ha,
      mul_le_mul_of_nonneg_left hv.2 hd, mul_le_mul_of_nonneg_left (pow_le_one₀ hv₀ hv.2 (n := 2)) hf,
      mul_le_mul_of_nonneg_left hv.2 (mul_nonneg he hu₀)]

theorem ordered : w.low ≤ w.high := by
  have he := w.energy_bounds (Set.left_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
  exact_mod_cast he.1.trans he.2

/-- The centered polynomial used for the face calculation. The exponential
of the removed real constant and the unit phase are applied afterwards. -/
def leaf (N : ℕ) : Leaf where
  dim := 2
  A := !![⟨-w.a, 0⟩, ⟨-w.e, 0⟩; ⟨-w.e, 0⟩, ⟨-w.f, 0⟩]
  symm := by ext i j <;> fin_cases i <;> fin_cases j <;> rfl
  u := ![⟨-2*w.b, 2*w.s⟩, ⟨-2*w.d, 0⟩]
  c := ⟨w.center-w.c, -w.s⟩
  square := 1
  phase := 0
  degree := N

def centered (x : Fin 2 → ℝ) : ℂ :=
  ⟨w.center - w.energy (x 0) (x 1), w.s * (2*x 0 - 1)⟩

theorem leaf_q (N : ℕ) (x : Fin 2 → ℝ) :
    (w.leaf N).q x = w.centered x := by
  dsimp only [Leaf.q, leaf, quadratic]
  simp only [Fin.sum_univ_two]
  apply Complex.ext <;>
    simp [centered, energy, realize, ModularIntegral.asComplex, Complex.mul_re, Complex.mul_im] <;> ring

theorem radius (x : Fin 2 → ℝ) (hx : x ∈ Set.Icc 0 1) :
    ‖w.centered x‖ ≤ Real.sqrt w.radiusSq := by
  obtain ⟨hl, hh⟩ := w.energy_bounds ⟨hx.1 0, hx.2 0⟩ ⟨hx.1 1, hx.2 1⟩
  have hr : ((w.centered x).re)^2 ≤ (((w.high:ℝ)-w.low)/2)^2 := by
    change ((w.center:ℝ)-w.energy (x 0) (x 1))^2 ≤ _
    unfold center
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]
  have hi : ((w.centered x).im)^2 ≤ (w.s:ℝ)^2 := by
    change ((w.s:ℝ) * (2 * x 0 - 1))^2 ≤ _
    rw [mul_pow]
    have h : x 0 ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1 0, hx.2 0⟩
    apply mul_le_of_le_one_right (sq_nonneg _)
    nlinarith [sq_le h.1 h.2]
  apply Real.le_sqrt_of_sq_le
  rw [Complex.sq_norm, Complex.normSq_apply, radiusSq]
  push_cast
  simpa only [pow_two] using add_le_add hr hi

/-- Actual normalized integrand after removing its constant unit phase. -/
noncomputable def exponent (x : Fin 2 → ℝ) : ℂ :=
  (Real.pi : ℂ) * ⟨-w.energy (x 0) (x 1), w.s * (2*x 0 - 1)⟩

/-- The cutoff test in the mixed-box experiment. No upper bound on the
Taylor polynomial or on its total integral is assumed. -/
theorem error (N : ℕ) :
    ‖(∫ x in Set.Icc (0 : Fin 2 → ℝ) 1, Complex.exp (w.exponent x)) -
      Complex.exp (-(Real.pi : ℂ) * w.center) * valueAt (w.leaf N) Real.pi‖ ≤
      Real.exp (-Real.pi*w.low) *
        ((Real.pi * Real.sqrt w.radiusSq)^(N+1) / (N+1).factorial) := by
  have he (x : Fin 2 → ℝ) :
      -(Real.pi:ℂ)*w.center + Real.pi * (w.leaf N).q x = w.exponent x := by
    rw [leaf_q]
    apply Complex.ext <;> simp [centered, exponent, Complex.mul_re, Complex.mul_im]
    ring
  have hc : (w.low:ℝ) ≤ w.center := by
    exact_mod_cast (show w.low ≤ w.center by unfold center; linarith [w.ordered])
  have h₁ : (-(Real.pi:ℂ)*w.center).re ≤ -Real.pi*w.low := by
    simpa [Complex.mul_re, neg_mul] using
      neg_le_neg (mul_le_mul_of_nonneg_left hc Real.pi_pos.le)
  have h₂ (x : Fin 2 → ℝ) (hx : x ∈ Set.Icc 0 1) :
      (-(Real.pi:ℂ)*w.center + Real.pi * (w.leaf N).q x).re ≤ -Real.pi*w.low := by
    rw [he]
    have h := (w.energy_bounds ⟨hx.1 0, hx.2 0⟩ ⟨hx.1 1, hx.2 1⟩).1
    simpa [exponent, Complex.mul_re, neg_mul] using
      neg_le_neg (mul_le_mul_of_nonneg_left h Real.pi_pos.le)
  have h₃ (x : Fin 2 → ℝ) (hx : x ∈ Set.Icc 0 1) :
      ‖(w.leaf N).q x‖ ≤ Real.sqrt w.radiusSq := by rw [leaf_q]; exact w.radius x hx
  have h := integrated (w.leaf N) _ _ h₁ h₂ h₃
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
  simp_rw [← he]
  exact h

end Mixed

end DLog.MomentError
