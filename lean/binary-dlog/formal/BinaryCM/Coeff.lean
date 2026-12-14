import BinaryCM.Half
import BinaryCM.TorusCurve

/-! Coefficients of the short Weierstrass equation after adjoining a half-period
or scaling the lattice. -/

noncomputable section
namespace BinaryCM

open Filter Topology

variable {L M : PeriodPair} {T μ z : ℂ}

/-- Substitution in the short equation at a point off the kernel. -/
private lemma step_substitute {u v h a b : ℂ} (hroot : h ^ 3 + a * h + b = 0)
    (heq : v ^ 2 = u ^ 3 + a * u + b) (hne : u ≠ h) :
    let c := 3 * h ^ 2 + a
    let w := u + c / (u - h)
    (v * (1 - c / (u - h) ^ 2)) ^ 2 =
      w ^ 3 + (a - 5 * c) * w + (b - 7 * h * c) := by
  dsimp only
  rw [mul_pow, heq, show b = -(h ^ 3 + a * h) by linear_combination hroot]
  field_simp [sub_ne_zero.mpr hne]
  ring

/-- Two distinct horizontal coordinates determine both short coefficients. -/
private lemma coeff_unique {a b : ℂ}
    (h : ∀ w : ℂ, w ∉ M.lattice → y M w ^ 2 = x M w ^ 3 + a * x M w + b) :
    A M = a ∧ B M = b := by
  obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩ := (infinite_image_x M).nontrivial
  have eu := (y_sq M hu).symm.trans (h u hu)
  have ev := (y_sq M hv).symm.trans (h v hv)
  have ha : A M = a := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr huv)
    linear_combination eu - ev
  rw [ha] at eu
  exact ⟨ha, add_left_cancel eu⟩

/-- The slope of the short cubic at the kernel root is nonzero. -/
lemma Step.c_ne (s : Step L M T) : 3 * x L T ^ 2 + A L ≠ 0 :=
  half_root_simple L s.1 s.2.1

/-- Differentiating the rational horizontal map gives its vertical coordinate. -/
lemma Step.y_eq (s : Step L M T) (hz : z ∉ M.lattice) :
    y M z = y L z * (1 - (3 * x L T ^ 2 + A L) / (x L z - x L T) ^ 2) := by
  have hx := hasDerivAt_x L (s.notMem_left hz)
  have hn := sub_ne_zero.mpr (s.x_ne hz)
  have hd := hx.add ((hasDerivAt_const z (3 * x L T ^ 2 + A L)).fun_div
    (hx.sub_const (x L T)) hn)
  have he : 2 * y M z = _ := (hasDerivAt_x M hz).unique (hd.congr_of_eventuallyEq (by
    filter_upwards [M.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    exact s.x_eq hw))
  linear_combination he / 2

/-- The vertical coordinate transforms with weight three. -/
lemma Scale.y_eq (s : Scale L M μ) (hz : z ∉ M.lattice) :
    y M z = μ ^ 3 * y L (μ * z) := by
  have hμ : μ * z ∉ L.lattice := (s.2 z).not.mp hz
  have hd := ((hasDerivAt_x L hμ).comp z ((hasDerivAt_id' z).const_mul μ)).const_mul (μ ^ 2)
  have he := (hasDerivAt_x M hz).unique
    (hd.congr_of_eventuallyEq (Eventually.of_forall s.x_eq))
  linear_combination he / 2

/-- Short coefficients of the quotient by the half-period. -/
lemma Step.coeff (s : Step L M T) :
    A M = A L - 5 * (3 * x L T ^ 2 + A L) ∧
    B M = B L - 7 * x L T * (3 * x L T ^ 2 + A L) := by
  apply coeff_unique
  intro w hw
  rw [s.y_eq hw, s.x_eq hw]
  exact step_substitute (half_root L s.1 s.2.1) (y_sq L (s.notMem_left hw)) (s.x_ne hw)

/-- Short coefficients after scaling a period lattice. -/
lemma Scale.coeff (s : Scale L M μ) :
    A M = μ ^ 4 * A L ∧ B M = μ ^ 6 * B L := by
  apply coeff_unique
  intro w hw
  have hwL : μ * w ∉ L.lattice := (s.2 w).not.mp hw
  rw [s.y_eq hw, s.x_eq w, mul_pow, y_sq L hwL]
  ring

lemma Step.A_eq (s : Step L M T) :
    A M = A L - 5 * (3 * x L T ^ 2 + A L) :=
  s.coeff.1

lemma Step.B_eq (s : Step L M T) :
    B M = B L - 7 * x L T * (3 * x L T ^ 2 + A L) :=
  s.coeff.2

lemma Scale.A_eq (s : Scale L M μ) : A M = μ ^ 4 * A L :=
  s.coeff.1

lemma Scale.B_eq (s : Scale L M μ) : B M = μ ^ 6 * B L :=
  s.coeff.2

end BinaryCM
