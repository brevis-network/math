import DLog.Polyspace.MomentError

/-!
# Independent series for cells with two moving axes

Each pair of variables consists of a moving coordinate and an auxiliary
Gaussian coordinate. Expand only the imaginary bilinear coupling about
the midpoint. The remaining factors can be arbitrary continuous complex
functions of their own pairs, with a bound on their product.
-/

namespace Coupled

open MeasureTheory Set DLog.IntegralError
noncomputable section

abbrev Pair := Fin 2 → ℝ
def square : Set Pair := Icc 0 1

def offset (x : Pair) : ℂ := ((x 0 - 1/2 : ℝ) : ℂ)
def frequency (c : ℝ) : ℂ := ((2 * Real.pi * c : ℝ) : ℂ) * Complex.I
def phase (c : ℝ) (x y : Pair) : ℂ := frequency c * offset x * offset y

theorem midpoint {x : Pair} (hx : x ∈ square) : ‖offset x‖ ≤ 1/2 := by
  rw [offset, Complex.norm_real, Real.norm_eq_abs]
  have hl : 0 ≤ x 0 := hx.1 0
  have hu : x 0 ≤ 1 := hx.2 0
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem argument (c : ℝ) {x y : Pair} (hx : x ∈ square) (hy : y ∈ square) :
    (phase c x y).re = 0 ∧ ‖phase c x y‖ ≤ Real.pi * |c| / 2 := by
  constructor
  · simp [phase, frequency, offset, Complex.mul_re]
  · rw [phase, norm_mul, norm_mul]
    have hf : ‖frequency c‖ = 2 * Real.pi * |c| := by
      rw [frequency, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)]
    rw [hf]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (midpoint hx) (by positivity))
      (midpoint hy) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring

def factor (f : Pair → ℂ) (j : ℕ) (x : Pair) := f x * offset x ^ j

def coeff (c : ℝ) (j : ℕ) := frequency c ^ j / j.factorial

def series (c : ℝ) (N : ℕ) (f g : Pair → ℂ) :=
  ∑ j ∈ Finset.range (N+1), coeff c j *
    ((∫ x in square, factor f j x) * (∫ y in square, factor g j y))

def exact (c : ℝ) (f g : Pair → ℂ) :=
  ∫ z in square ×ˢ square, (f z.1 * g z.2) * Complex.exp (phase c z.1 z.2)
    ∂(volume.prod volume)

theorem separate (c : ℝ) (N : ℕ) {f g : Pair → ℂ} (hf : Continuous f) (hg : Continuous g) :
    series c N f g = ∫ z in square ×ˢ square,
      (f z.1 * g z.2) * partialExp N (phase c z.1 z.2) ∂(volume.prod volume) := by
  let term (j : ℕ) (z : Pair × Pair) :=
    coeff c j * (factor f j z.1 * factor g j z.2)
  have ht (j : ℕ) : Continuous (term j) := by
    unfold term factor offset
    fun_prop
  have hsum (z : Pair × Pair) : (f z.1 * g z.2) * partialExp N (phase c z.1 z.2) =
      ∑ j ∈ Finset.range (N+1), term j z := by
    rw [partialExp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [term, coeff, factor, phase, mul_pow, div_eq_mul_inv]
    ring
  have hc : IsCompact (square ×ˢ square) := isCompact_Icc.prod isCompact_Icc
  simp_rw [show (fun z : Pair × Pair =>
    (f z.1 * g z.2) * partialExp N (phase c z.1 z.2)) = _ from funext hsum]
  rw [integral_finsetSum _ (fun j _ => (ht j).continuousOn.integrableOn_compact hc)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold term
  rw [integral_const_mul, ← Measure.prod_restrict, integral_prod_mul]

theorem error (c : ℝ) (N : ℕ) {f g : Pair → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ square, ∀ y ∈ square, ‖f x * g y‖ ≤ 1) :
    ‖exact c f g - series c N f g‖ ≤
      (Real.pi * |c| / 2)^(N+1) / (N+1).factorial := by
  have hc : IsCompact (square ×ˢ square) := isCompact_Icc.prod isCompact_Icc
  have he : Continuous (fun z : Pair × Pair =>
      (f z.1 * g z.2) * Complex.exp (phase c z.1 z.2)) := by
    unfold phase offset
    fun_prop
  have ht : Continuous (fun z : Pair × Pair =>
      (f z.1 * g z.2) * partialExp N (phase c z.1 z.2)) := by
    unfold partialExp phase offset
    fun_prop
  have hv : volume square = 1 := by simp [square, Real.volume_Icc_pi]
  have hvol : (volume.prod volume) (square ×ˢ square) = 1 := by
    rw [Measure.prod_prod, hv, mul_one]
  rw [exact, separate c N hf hg,
    ← integral_sub (he.continuousOn.integrableOn_compact hc)
      (ht.continuousOn.integrableOn_compact hc)]
  refine (norm_setIntegral_le_of_norm_le_const (μ := volume.prod volume)
    (by rw [hvol]; simp) (C := (Real.pi * |c| / 2)^(N+1) / (N+1).factorial) ?_).trans_eq
      (by simp [measureReal_def, hvol])
  intro z hz
  obtain ⟨h₁,h₂⟩ := argument c hz.1 hz.2
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h _ hz.1 _ hz.2)).trans
    ((remainder_bound h₁.le N).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) h₂ _) (by positivity)))

#print axioms argument
#print axioms separate
#print axioms error

end
end Coupled
