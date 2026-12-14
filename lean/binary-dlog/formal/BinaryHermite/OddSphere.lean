import BinaryHermite.OddSums
import BinaryCircle.NuCharacter
import BinaryHermite.SquareLift

/-!
# Spherical values from Hom dimensions

This is a pointwise construction of the spherical table from determinant
labels and the dimensions of the spaces of maps from geometric lines.
The unstable and distinct-rational cases both have constant dimensions
on the norm fiber. The latter constant is zero. The construction uses
the actual quadratic group, without assuming that it is cyclic.
-/

namespace BinaryHermite.OddHecke

open BinaryCircle BinaryHecke.Spherical

variable {R Γ X : Type*} [CommRing R] [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  [DecidableEq X] {q : ℕ} {u : Rˣ}

/-- The rational labels in the quadratic point group. -/
def fixed (σ : Γ →+ Γ) : Finset Γ :=
  Finset.univ.filter fun t => σ t = t

@[simp] theorem mem_fixed {σ : Γ →+ Γ} {t : Γ} : t ∈ fixed σ ↔ σ t = t := by
  simp only [fixed,Finset.mem_filter,Finset.mem_univ,true_and]

omit [Fintype Γ] [DecidableEq Γ] in
/-- A character trivial on rational labels takes inverse values on
a conjugate pair. -/
theorem conjugate {σ : Γ →+ Γ} (χ : Γ → Rˣ)
    (hadd : ∀ x y, χ (x+y) = χ x * χ y) (hinv : Function.Involutive σ)
    (htr : ∀ x, σ x = x → χ x = 1) (x : Γ) : χ (σ x) = (χ x)⁻¹ := by
  have he := htr (σ x + x) (by rw [map_add,hinv,add_comm])
  rw [hadd] at he
  exact eq_inv_of_mul_eq_one_left he

/-- The geometric classification of the finite list. A vertex not
represented by any of the three families has constant Hom dimension
on its norm fiber. This includes the unused zero rows. -/
structure Shape (σ : Γ →+ Γ) (X : Type*) where
  invol : Function.Involutive σ
  det : X → Γ
  m : X → Γ → ℕ
  split : Γ → X
  jordan : Γ → X
  pair : Γ → X
  split_inj : Set.InjOn split (fixed σ)
  jordan_inj : Set.InjOn jordan (fixed σ)
  pair_iff : ∀ x, σ x ≠ x → ∀ y, σ y ≠ y → (pair y = pair x ↔ y = x ∨ y = σ x)
  distinct : ∀ x, σ x = x → ∀ y, σ y = y → split x ≠ jordan y
  separate : ∀ x, σ x = x → ∀ y, σ y ≠ y → split x ≠ pair y ∧ jordan x ≠ pair y
  cover : ∀ v, (∃ r, ∀ t ∈ normFiber σ (det v), m v t = r) ∨
    (∃ x, σ x = x ∧ split x = v) ∨ (∃ x, σ x = x ∧ jordan x = v) ∨
      (∃ x, σ x ≠ x ∧ pair x = v)
  split_dim : ∀ x, σ x = x → det (split x) = x+x ∧ m (split x) x = 2 ∧
    ∀ t, t ≠ x → m (split x) t = 0
  jordan_dim : ∀ x, σ x = x → det (jordan x) = x+x ∧ m (jordan x) x = 1 ∧
    ∀ t, t ≠ x → m (jordan x) t = 0
  pair_dim : ∀ x, σ x ≠ x → det (pair x) = x+σ x ∧ m (pair x) x = 1 ∧
    m (pair x) (σ x) = 1 ∧ ∀ t, t ≠ x → t ≠ σ x → m (pair x) t = 0

namespace Shape

variable {σ : Γ →+ Γ} (D : Shape σ X)

/-- The explicit dimension sum, also valid when the bundle is unstable. -/
def value (q : R) (χ : Γ → Rˣ) (v : X) : R := phi q χ σ (D.det v) (D.m v)

omit [DecidableEq X] in
theorem classified (q : R) (χ : Γ → Rˣ)
    (hz : ∀ δ, ∑ t ∈ normFiber σ δ, (χ t).val = 0) :
    Classified (fixed σ) D.split D.jordan D.pair σ (D.value q χ) where
  fixed _ := mem_fixed
  square := D.invol
  split := D.split_inj
  jordan := D.jordan_inj
  pair x hx y hy := D.pair_iff x (mt mem_fixed.mpr hx) y (mt mem_fixed.mpr hy)
  distinct x hx y hy := D.distinct x (mem_fixed.mp hx) y (mem_fixed.mp hy)
  separate x hx y hy := D.separate x (mem_fixed.mp hx) y (mt mem_fixed.mpr hy)
  cover v hv := by
    rcases D.cover v with ⟨r,hr⟩|h
    · exact False.elim (hv (phi_unstable q χ σ _ _ (hz _) hr))
    · simpa only [mem_fixed] using h

/-- Assemble the exact table with no assumed function values or
eigen-equations. The three weight identities are reciprocal automorphism
counts for the labeled families. -/
def sphere (q : ℕ) (χ : Γ → Rˣ) (A : Γ) (u : Rˣ)
    (hadd : ∀ x y, χ (x+y) = χ x * χ y) (htr : ∀ x, σ x = x → χ x = 1)
    (ha : σ A = -A) (hm : χ A = u^2 ∨ (χ A)⁻¹ = u^2) (hu : IsUnit (u.val^2 - 1))
    (b : X → R)
    (hs : ∀ x, σ x = x → (q:R) * (q-1) * (q^2-1) * b (D.split x) = 1)
    (hj : ∀ x, σ x = x → (q:R) * (q-1) * b (D.jordan x) = 1)
    (hp : ∀ x, σ x ≠ x → ((q:R)^2-1) * b (D.pair x) = 1) :
    Sphere Γ X q u where
  F := D.value (q:R) χ
  b := b
  η := χ
  add := hadd
  marked := ⟨A,hm⟩
  rational := fixed σ
  origin := mem_fixed.mpr (map_zero _)
  trivial x hx := htr x (mem_fixed.mp hx)
  τ := σ
  split := D.split
  jordan := D.jordan
  pair := D.pair
  classified := D.classified _ _ (zero_sum χ hadd σ ha (marked_unit hm hu))
  split_weight x hx := hs x (mem_fixed.mp hx)
  jordan_weight x hx := hj x (mem_fixed.mp hx)
  pair_weight x hx := hp x (mt mem_fixed.mpr hx)
  split_value x hx := by
    have h := mem_fixed.mp hx
    obtain ⟨hd,he,hz⟩ := D.split_dim x h
    rw [value,hd,phi_split _ χ σ x _ h (htr x h) he hz]
  jordan_value x hx := by
    have h := mem_fixed.mp hx
    obtain ⟨hd,he,hz⟩ := D.jordan_dim x h
    rw [value,hd,phi_jordan _ χ σ x _ h (htr x h) he hz]
  pair_value x hx := by
    have h := mt mem_fixed.mpr hx
    obtain ⟨hd,he,he',hz⟩ := D.pair_dim x h
    rw [value,hd,phi_pair _ χ σ x _ D.invol h (conjugate χ hadd D.invol htr x) he he' hz]
    rfl

end Shape
section Curve

open BinaryHecke.Elliptic BinaryCircle.Nu BinaryHermite.Square

variable {E E' K : Type*} [AddCommGroup E] [AddCommGroup E'] [Field K]
  {n a d : ℕ} {D : Data q d E K} (P : Square n a q d) (U : Quotient D E')
  (hs : Function.Surjective U.φ) [Fintype (Gamma U.π')] [DecidableEq (Gamma U.π')]

/-- The character used in the circle equations is inverse to one
orientation of the spherical character. Its inverse and itself give
the same spherical values. -/
noncomputable def quotientSphere (S : Shape (sigma U.π') X)
    (b : X → ZMod ((remaining n q)^2))
    (hS : ∀ x, sigma U.π' x = x → (q:ZMod ((remaining n q)^2)) *
      ((q:ZMod ((remaining n q)^2))-1) * ((q:ZMod ((remaining n q)^2))^2-1) * b (S.split x) = 1)
    (hJ : ∀ x, sigma U.π' x = x → (q:ZMod ((remaining n q)^2)) *
      ((q:ZMod ((remaining n q)^2))-1) * b (S.jordan x) = 1)
    (hC : ∀ x, sigma U.π' x ≠ x → ((q:ZMod ((remaining n q)^2))^2-1) *
      b (S.pair x) = 1) : Sphere (Gamma U.π') X q P.lift.u := by
  let _ : NeZero d := ⟨P.N_pos.ne'⟩
  refine S.sphere q (χ U hs P.lift.u) (mark U) P.lift.u
    (χ_add U hs _ P.lift.period) ?_ (mark_anti U) (Or.inr ?_) P.lift.two b hS hJ hC
  · intro x hx
    obtain ⟨y,rfl⟩ := ((geometry U.π').fixed x).mp hx
    exact χ_trivial U hs _ y
  · rw [χ_marked U hs _ P.lift.period,← inv_pow,inv_inv]

end Curve
end BinaryHermite.OddHecke
