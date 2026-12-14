import Stationary
import Mathlib.Tactic.NoncommRing

/-!
# Algebra behind the adaptive table algorithm

We separate the two precisions in the test on three labels. No global
rank hypothesis on the grid family is used. The geometric data and the
translation from powers to scalar minors are supplied by the manuscript.
The last two sections treat a batch and a generalized inverse correction.
-/

namespace Adaptive

section Precision

variable {S R X Y I : Type*} [CommRing S] [CommRing R]
    [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]

/-- Pair a residual of precision f with a residual of precision e. -/
theorem two_errors (W : Y →ₗ[S] Y →ₗ[S] S) (P x y s t : Y) (a d e f k : S)
    (hp : W P P = e*k) (hx : W x P = 0) (hy : W P y = 0)
    (hl : x-a • P = f • s) (hr : y-d • P = e • t) :
    W x y + a*d*(e*k) = e*f*W s t := by
  have h : W (x-a • P) (y-d • P) = W (f • s) (e • t) := by rw [hl, hr]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hx, hy, hp] at h
  linear_combination h

/-- The unknown need only satisfy the equations on a chosen set of grids. -/
def Fits (M : I → X →ₗ[S] Y) (P : Y) (f : S) (x : X) (a : I → S) (i : I) :=
  ∃ s, M i x - a i • P = f • s

theorem two_grids (red : S →+* R) (e f k : S)
    (cancel : ∀ z, e*z = 0 → red z = 0) (hf : red f = 0) (hk : IsUnit (red k))
    (M : I → X →ₗ[S] Y) (P : Y) (W : Y →ₗ[S] Y →ₗ[S] S)
    (hp : W P P = e*k) (hl : ∀ i x, W (M i x) P = 0) (hr : ∀ i y, W P (M i y) = 0)
    (cross : ∀ i j x y, W (M i x) (M j y) = W (M j x) (M i y))
    (a d : I → S) (x v : X) (truth : ∀ i, Fits M P e v d i)
    (i j : I) (hi : Fits M P f x a i) (hj : Fits M P f x a j) :
    red (a i) * red (d j) = red (a j) * red (d i) := by
  obtain ⟨s, hs⟩ := hi
  obtain ⟨t, ht⟩ := hj
  obtain ⟨u, hu⟩ := truth i
  obtain ⟨w, hw⟩ := truth j
  have h₁ := two_errors W P _ _ s w _ _ _ _ _ hp (hl i x) (hr j v) hs hw
  have h₂ := two_errors W P _ _ t u _ _ _ _ _ hp (hl j x) (hr i v) ht hu
  rw [cross i j] at h₁
  have h := cancel ((a i*d j-a j*d i)*k - f*(W s w-W t u)) (by
    linear_combination h₁ - h₂)
  rw [map_sub, map_mul, map_mul, hf, zero_mul, sub_zero] at h
  have heq := hk.mul_left_injective (h.trans (zero_mul _).symm)
  simpa only [map_sub, map_mul, sub_eq_zero] using heq

/-- Concrete three-grid test, with true precision L and tested precision
D dividing L. A failure of the displayed minor forces a nonzero residual. -/
theorem three_grids {D L : ℕ} [NeZero L] (hd : D ∣ L)
    {U V : Type*} [AddCommGroup U] [Module (ZMod (L*L)) U]
    [AddCommGroup V] [Module (ZMod (L*L)) V]
    (k : ZMod (L*L)) (M : I → U →ₗ[ZMod (L*L)] V) (P : V)
    (W : V →ₗ[ZMod (L*L)] V →ₗ[ZMod (L*L)] ZMod (L*L))
    (hp : W P P = (L : ZMod (L*L))*k)
    (hl : ∀ i x, W (M i x) P = 0) (hr : ∀ i y, W P (M i y) = 0)
    (cross : ∀ i j x y, W (M i x) (M j y) = W (M j x) (M i y))
    (a d : I → ZMod (L*L)) (x v : U)
    (truth : ∀ i, Fits M P (L : ZMod (L*L)) v d i) (i j z : I) :
    let red := ZMod.castHom (dvd_mul_of_dvd_left hd L) (ZMod D)
    IsUnit (red k) →
    red (a i-a z)*red (d j-d z) ≠ red (a j-a z)*red (d i-d z) →
    ¬ Fits M P (D : ZMod (L*L)) x a i ∨ ¬ Fits M P (D : ZMod (L*L)) x a j ∨
        ¬ Fits M P (D : ZMod (L*L)) x a z := by
  intro red hk fail
  have hf : red (D : ZMod (L*L)) = 0 := by rw [map_natCast, ZMod.natCast_self]
  have minor := two_grids red _ _ k (Stationary.cancel_to_divisor hd) hf hk
    M P W hp hl hr cross a d x v truth
  by_contra! h
  apply fail
  simp only [map_sub]
  linear_combination minor i j h.1 h.2.1 - minor i z h.1 h.2.2 + minor j z h.2.1 h.2.2

end Precision

section Batch

variable {R A B V X : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup V] [Module R V] [AddCommGroup X] [Module R X]

/-- The triangular correction of a pair of normalized batches is a right inverse. -/
theorem batch_inverse (r : V →ₗ[R] A) (s : V →ₗ[R] B)
    (u : A →ₗ[R] V) (v : B →ₗ[R] V)
    (hu : ∀ a, r (u a) = a) (hv : ∀ b, s (v b) = b) (hz : ∀ b, r (v b) = 0)
    (a : A) (b : B) :
    r (u a - v (s (u a)) + v b) = a ∧ s (u a - v (s (u a)) + v b) = b := by
  simp only [map_add, map_sub, hu, hv, hz, sub_zero, add_zero, sub_self, zero_add, and_self]

/-- Projecting a spanning family works even with redundant columns. -/
theorem restricted_image (Z : X →ₗ[R] V) (r : V →ₗ[R] A) (u : A →ₗ[R] V)
    (hu : ∀ a, r (u a) = a) (hz : LinearMap.range u ≤ LinearMap.range Z) :
    LinearMap.range ((LinearMap.id - u.comp r).comp Z) =
        LinearMap.range Z ⊓ LinearMap.ker r := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    change Z x - u (r (Z x)) ∈ LinearMap.range Z ∧ r (Z x - u (r (Z x))) = 0
    exact ⟨(LinearMap.range Z).sub_mem ⟨x,rfl⟩ (hz ⟨_,rfl⟩), by rw [map_sub, hu, sub_self]⟩
  · rintro ⟨⟨x,rfl⟩,h⟩
    change r (Z x) = 0 at h
    exact ⟨x, by simp [h]⟩

end Batch

section Correction

variable {A : Type*} [Ring A]

/-- A generalized inverse leaves only the unrepresented directions. -/
theorem kernel_correction (a k g l : A)
    (hg : (l*a*k)*g*(l*a*k) = l*a*k) :
    (1-k*g*l*a)*k*g*(l*a*k) = 0 := by
  calc
    _ = k*g*(l*a*k) - k*g*((l*a*k)*g*(l*a*k)) := by noncomm_ring
    _ = 0 := by rw [hg, sub_self]

/-- The correction need only invert the residual, with no symmetry condition. -/
theorem correction (a q u : A)
    (h : (a*(1-q*a))*u*(a*(1-q*a)) = a*(1-q*a)) :
    a * (q+(1-q*a)*u*(1-a*q)) * a = a := by
  calc
    _ = a*q*a + (a*(1-q*a))*u*(a*(1-q*a)) := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

end Correction

#print axioms two_grids
#print axioms three_grids
#print axioms batch_inverse
#print axioms restricted_image
#print axioms kernel_correction
#print axioms correction
end Adaptive
