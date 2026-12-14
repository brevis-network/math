import BinaryCircle.FourNorm
import BinaryCircle.FourFinite

/-!
# Local orders of the norm

For a section with nonzero ordinate coefficient, a repeated point has
nonzero abscissa. The shifted norm coefficients through order three then
vanish by the jet equations. For a vertical section its norm is a square.
-/

namespace BinaryCircle.Plane.Quartic

open BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A C : k} [CharP K 2]

omit [CharP K 2] in
theorem y_nonzero (hc : algebraMap k K C ≠ 0) {P : Point K A C} (hp : P ≠ 0)
    (hx : x P = 0) : y P ≠ 0 := by
  intro he
  have h := affine P hp
  simp [BinaryHecke.Kloosterman.eqn,hx,he] at h
  exact pow_ne_zero 2 hc h.symm

theorem norm_zero (B : Raw K) {P : Point K A C} (hp : P ≠ 0)
    (h : hit B (quartic P 0) = 0) :
    constant (algebraMap k K A) (algebraMap k K C) B (x P) = 0 := by
  rw [hit₀ _ hp] at h
  have hcurve := affine P hp
  unfold BinaryHecke.Kloosterman.eqn at hcurve
  unfold constant
  have hh := congrArg (fun z => z^2) h
  grind

omit [CharP K 2] in
theorem repeated_ne (B : Raw K) (hc : algebraMap k K C ≠ 0) (ht : B.t ≠ 0)
    {P : Point K A C} (hp : P ≠ 0) (h : hit B (quartic P 1) = 0) : x P ≠ 0 := by
  intro hx
  rw [hit₁ _ hp] at h
  simp [hx,ht,y_nonzero hc hp hx] at h

theorem nonvertical_order (B : Raw K) (hc : algebraMap k K C ≠ 0) (ht : B.t ≠ 0)
    {P : Point K A C} (hp : P ≠ 0) {n : ℕ} (hn : n ≤ 4)
    (hv : ∀ j, j < n → hit B (quartic P j) = 0) :
    n ≤ (norm (algebraMap k K A) (algebraMap k K C) B).rootMultiplicity (x P) := by
  have h₂ : 2 < n → quadratic (algebraMap k K A) B (x P) = 0 := by
    intro h
    have h₁ := hv 1 (by omega)
    have hx := repeated_ne B hc ht hp h₁
    have h₂ := hv 2 h
    rw [hit₁ _ hp] at h₁
    rw [hit₂ _ hp] at h₂
    apply mul_left_cancel₀ hx
    unfold quadratic
    grind
  refine multiplicity _ _ _ _ (Or.inr (Or.inl ht)) hn (fun h => norm_zero B hp (hv 0 h)) ?_ h₂ ?_
  · intro h
    have h₀ := hv 0 (by omega)
    have h₁ := hv 1 h
    rw [hit₀ _ hp] at h₀
    rw [hit₁ _ hp] at h₁
    unfold linear
    grind
  · intro h
    have h₁ := hv 1 (by omega)
    have hx := repeated_ne B hc ht hp h₁
    have h₂' := h₂ (by omega)
    have h₃ := hv 3 h
    rw [hit₁ _ hp] at h₁
    rw [hit₃ _ hp] at h₃
    unfold quadratic at h₂'
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    unfold cubic
    grind

theorem vertical_order (B : Raw K) (hB : B.Nonzero) (ht : B.t = 0)
    {P : Point K A C} (hp : P ≠ 0) {n : ℕ} (hn : n ≤ 4)
    (hv : hit B (quartic P 0) = 0) (hu : 2 < n → B.u = 0) :
    n ≤ (norm (algebraMap k K A) (algebraMap k K C) B).rootMultiplicity (x P) := by
  apply multiplicity _ _ _ _ hB hn (fun _ => norm_zero B hp hv)
  · simp [linear,ht]
  · intro h
    simp [quadratic,ht,hu h]
  · simp [cubic,ht]

end BinaryCircle.Plane.Quartic
