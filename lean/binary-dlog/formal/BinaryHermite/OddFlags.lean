import BinaryHecke.SphericalCount

/-!
# Exact norm on the finite flag rows

This file starts from the four elementary degree-zero bundle values.
It uses no lattice of cusp forms. The only degree-two modification
count needed is the one on the support of the unflagged function.
The coefficient of the first split value is q−1, so a normalization
requiring some spherical value to equal one is unnecessary.
-/

namespace BinaryHermite.OddHecke

open BinaryHecke BinaryHecke.Old BinaryHecke.Spherical

variable {R Γ X E H : Type*} [CommRing R] [AddCommGroup Γ]
  [Fintype Γ] [DecidableEq Γ] [Fintype X] [DecidableEq X]
  [Fintype E] [DecidableEq E] [Fintype H] {q : ℕ} {u : Rˣ}

/-- The spherical function Φ, using full automorphism weights and
all degree-zero twists. The remaining classes have value zero by
the support clause of classified. -/
structure Sphere (Γ X : Type*) [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    [DecidableEq X] (q : ℕ) (u : Rˣ) where
  F : X → R
  b : X → R
  η : Γ → Rˣ
  add : ∀ x y, η (x+y) = η x * η y
  marked : ∃ z, η z = u^2 ∨ (η z)⁻¹ = u^2
  rational : Finset Γ
  origin : 0 ∈ rational
  trivial : ∀ x ∈ rational, η x = 1
  τ : Γ → Γ
  split : Γ → X
  jordan : Γ → X
  pair : Γ → X
  classified : Classified rational split jordan pair τ F
  split_weight : ∀ x ∈ rational, (q:R) * (q-1) * (q^2-1) * b (split x) = 1
  jordan_weight : ∀ x ∈ rational, (q:R) * (q-1) * b (jordan x) = 1
  pair_weight : ∀ x ∉ rational, ((q:R)^2-1) * b (pair x) = 1
  split_value : ∀ x ∈ rational, F (split x) = (q:R)-1
  jordan_value : ∀ x ∈ rational, F (jordan x) = -1
  pair_value : ∀ x ∉ rational, F (pair x) = -tr η x

/-- The elementary table satisfies the three equations used by the
character orthogonality proof. -/
def Sphere.table (D : Sphere Γ X q u) : Table Γ (q:R) 1 D.b D.F where
  η := D.η
  add := D.add
  rational := D.rational
  origin := D.origin
  trivial := D.trivial
  split := D.split
  jordan := D.jordan
  pair := D.pair
  counted := D.classified.counted
  split_weight := D.split_weight
  jordan_weight := D.jordan_weight
  pair_weight := D.pair_weight
  constant x hx := by rw [D.split_value x hx,D.jordan_value x hx]; ring
  first x hx := by rw [D.split_value x hx,D.jordan_value x hx]; ring
  degree_two x hx := by rw [D.pair_value x hx,D.split_value _ D.origin]; ring

namespace Sphere

variable (D : Sphere Γ X q u)

omit [Fintype X] in
theorem marked_square (hu : IsUnit (u.val^4 - 1)) :
    ∃ z, IsUnit ((D.η z:R)^2 - 1) := by
  obtain ⟨z,hz|hz⟩ := D.marked
  · exact ⟨z, by rw [hz,Units.val_pow_eq_pow_val,← pow_mul]; exact hu⟩
  · have hm : (D.η z:R)^2 * (u.val^4 - 1) = -((D.η z:R)^2 - 1) := by
      rw [show 4 = 2*2 by rfl,pow_mul,← Units.val_pow_eq_pow_val u 2,← hz,
        mul_sub,← mul_pow,Units.mul_inv,one_pow,mul_one,neg_sub]
    have h := ((D.η z).isUnit.pow 2).mul hu
    rw [hm] at h
    exact ⟨z,by simpa only [neg_neg] using h.neg⟩

theorem norm (hq : IsUnit (q:R)) (h₁ : IsUnit ((q:R)-1)) (h₂ : IsUnit (2:R))
    (hu : IsUnit (u.val^4 - 1)) :
    ((q:R)^2-1) * weighted D.b D.F D.F = (Fintype.card Γ:R) := by
  obtain ⟨z,hz⟩ := D.marked_square hu
  simpa only [one_pow,one_mul] using D.table.norm hq h₁ h₂ (z:=z) hz

theorem norm_unit (hq : IsUnit (q:R)) (h₁ : IsUnit ((q:R)-1)) (h₂ : IsUnit (2:R))
    (hu : IsUnit (u.val^4 - 1)) (hΓ : IsUnit (Fintype.card Γ:R)) :
    IsUnit (weighted D.b D.F D.F) := by
  rw [← D.norm hq h₁ h₂ hu] at hΓ
  exact (IsUnit.mul_iff.mp hΓ).2

end Sphere

/-- Every direction of the degree-two residue space contributes.
The cardinality of a fiber of m is the orbit multiplicity. The
degree-two equation is only required where Φ is nonzero. -/
structure Flags (Γ X E H : Type*) [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    [DecidableEq X] [DecidableEq E] [Fintype H] (q : ℕ) (u : Rˣ) where
  data : Sphere Γ X q u
  w : E → R
  src : E → X
  flip : E ≃ E
  σ : E → R
  invol : Function.Involutive flip
  inv_weight : ∀ z, w (flip z) = w z
  inv_sign : ∀ z, σ (flip z) = σ z
  sign_sq : ∀ z, σ z ^ 2 = 1
  card : Fintype.card H = q^2 + 1
  fibers : ∀ x, data.F x ≠ 0 → ∃ m : H → E, (∀ d, src (m d) = x) ∧
    (∀ z, src z = x → w z = ((Finset.univ.filter fun d => m d = z).card:R) * data.b x) ∧
    (∑ d, σ (m d) * data.F (src (flip (m d)))) =
      Parameters.eigen (q:R) u 1 * data.F x

namespace Flags

variable (P : Flags Γ X E H q u)

def reverse : Module.End R (E → R) where
  toFun f z := P.σ z * f (P.flip z)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- The signed pullback difference h. -/
def old : E → R := P.data.F ∘ P.src - P.reverse (P.data.F ∘ P.src)

omit [Fintype E] [Fintype X] in
theorem reverse_involutive : Function.Involutive P.reverse := by
  intro f
  funext z
  change P.σ z * (P.σ (P.flip z) * f (P.flip (P.flip z))) = f z
  rw [P.inv_sign,P.invol,← mul_assoc,← sq,P.sign_sq,one_mul]

omit [Fintype X] in
theorem reverse_adjoint (f g : E → R) :
    weighted P.w (P.reverse f) g = weighted P.w f (P.reverse g) :=
  signed_swap P.w P.σ P.flip P.invol (fun z => by rw [P.inv_weight,P.inv_sign]) f g

/-- Diagonal and cross terms follow by counting directions with
multiplicity on the support of the spherical vector. -/
theorem self_formula :
    weighted P.w P.old P.old =
      2 * ((q:R)^2 + 1 - Parameters.eigen (q:R) u 1) *
        weighted P.data.b P.data.F P.data.F := by
  obtain ⟨hdiag,hcross⟩ := signed_degeneracy H P.w P.data.b P.src (P.src ∘ P.flip)
    P.σ P.data.F (Parameters.eigen (q:R) u 1) P.fibers
  rw [P.card,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hdiag
  exact degeneracy_self (weighted P.w) P.reverse P.reverse_adjoint P.reverse_involutive
    hdiag hcross

/-- Denominator-cleared exact norm on the marked-level rows. -/
theorem norm (hq : IsUnit (q:R)) (h₁ : IsUnit ((q:R)-1)) (h₂ : IsUnit (2:R))
    (hu : IsUnit (u.val^4 - 1)) :
    ((q:R)^2-1) * weighted P.w P.old P.old =
      2 * ((q:R) - u.val^2) * ((q:R) - (u⁻¹).val^2) * (Fintype.card Γ:R) := by
  rw [P.self_formula,← P.data.norm hq h₁ h₂ hu]
  have h : (q:R)^2 + 1 - Parameters.eigen (q:R) u 1 =
      ((q:R) - u.val^2) * ((q:R) - (u⁻¹).val^2) :=
    raising_factor (q:R) u
  rw [h]
  ring

end Flags
end BinaryHermite.OddHecke
