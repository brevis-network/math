import BinaryHermite.OddMaps
import BinaryHermite.OddSphere

/-!
# A geometric presentation of the finite flag table

The atlas records dimensions of Hom spaces, the orders of the actual
automorphism groups and the orbit-stabilizer equality at each relevant
vertex. The reversal uses the normalization by the degree-one line.
The construction works over the square modulus. Inverse weights and the
local Hecke eigenvalue are derived from these data.
-/

noncomputable section

namespace BinaryCircle

open BinaryHermite BinaryHermite.OddHecke BinaryHermite.Square

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- All directions are counted individually, including different directions
in the same flag orbit. The last condition matches the actual geometric
evaluation spaces to the dimension table. -/
structure FlagAtlas (q : ℕ) (σ : Γ →+ Γ) (A : Γ) (V U k : Type)
    [DecidableEq U] [Field k] where
  shape : Shape σ V
  aut : V → ℕ
  split : ∀ t, σ t = t → aut (shape.split t) = q * (q-1) * (q^2-1)
  jordan : ∀ t, σ t = t → aut (shape.jordan t) = q * (q-1)
  pair : ∀ t, σ t ≠ t → aut (shape.pair t) = q^2-1
  stabilizer : U → ℕ
  src : U → V
  flip : U ≃ U
  invol : Function.Involutive flip
  reverse : ∀ e, stabilizer (flip e) = stabilizer e
  ρ : Fin (q+1) → Option k
  injective : Function.Injective ρ
  rational : ∀ x, x ∈ Set.range ρ ↔ Rank.σ q x = x
  ρ₂ : Fin (q^2+1) → Option k
  injective₂ : Function.Injective ρ₂
  quadratic : ∀ x, x ∈ Set.range ρ₂ ↔ Rank.σ q (Rank.σ q x) = x
  directions : ∀ v, ¬(∃ r, ∀ t ∈ normFiber σ (shape.det v), shape.m v t = r) →
    ∃ (route : Fin (q^2+1) → U) (W : Option k → Option k → Γ → ℕ),
      (∀ j, src (route j) = v) ∧
      (∀ e, src e = v → (Finset.univ.filter fun i => route i = e).card * stabilizer e = aut v) ∧
      (∀ i, shape.det (src (flip (route i))) = shape.det v ∧
        shape.m (src (flip (route i))) = W (ρ₂ i) (Rank.σ q (ρ₂ i))) ∧
      DoubleModel.{0} q σ (shape.det v) A (shape.m v) W

namespace FlagAtlas

variable {n a q d : ℕ} {σ : Γ →+ Γ} {A : Γ} {V U k : Type}
  [DecidableEq V] [DecidableEq U] [Field k]
  (P : FlagAtlas q σ A V U k) (s : Square n a q d)

local notation "R" => ZMod ((remaining n q)^2)

private theorem sq_sub (s : Square n a q d) :
    IsUnit ((q:R)^2-1) := by
  rw [show (q:R)^2-1 = ((q:R)-1) * ((q:R)+1) by ring]
  exact s.unit_q_sub.mul s.unit_q_add

private theorem split_cast (s : Square n a q d) :
    ((q * (q-1) * (q^2-1) : ℕ) : R) = (q:R) * (q-1) * (q^2-1) := by
  have h := s.q_pos
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ q),
    Nat.cast_sub (show 1 ≤ q^2 from Nat.pow_pos h),Nat.cast_one,Nat.cast_pow]

private theorem jordan_cast (s : Square n a q d) :
    ((q * (q-1) : ℕ) : R) = (q:R) * (q-1) := by
  rw [Nat.cast_mul,Nat.cast_sub s.q_pos,Nat.cast_one]

private theorem pair_cast (s : Square n a q d) :
    ((q^2-1 : ℕ) : R) = (q:R)^2-1 := by
  have h := s.q_pos
  rw [Nat.cast_sub (show 1 ≤ q^2 from Nat.pow_pos h),Nat.cast_one,Nat.cast_pow]

omit [DecidableEq V] in
theorem aut_unit (s : Square n a q d) (v : V)
    (hv : ¬(∃ r, ∀ t ∈ normFiber σ (P.shape.det v), P.shape.m v t = r)) :
    IsUnit ((P.aut v):R) := by
  rcases P.shape.cover v with h|⟨t,ht,rfl⟩|⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
  · exact (hv h).elim
  · rw [P.split t ht,split_cast s]
    exact (s.unit_q.mul s.unit_q_sub).mul (sq_sub s)
  · rw [P.jordan t ht,jordan_cast s]
    exact s.unit_q.mul s.unit_q_sub
  · rw [P.pair t ht,pair_cast s]
    exact sq_sub s

/-- The geometric character is taken with the positive exponent. -/
structure Character (σ : Γ →+ Γ) (A : Γ) (u : Rˣ) where
  χ : Γ → Rˣ
  add : ∀ x y, χ (x+y) = χ x * χ y
  trivial : ∀ x, σ x = x → χ x = 1
  anti : σ A = -A
  marked : χ A = u^2

variable (C : Character σ A s.lift.u)

/-- The degree-zero table is computed using only the dimension profile. -/
def sphere (s : Square n a q d) (C : Character σ A s.lift.u) : Sphere Γ V q s.lift.u := by
  refine P.shape.sphere q C.χ A s.lift.u C.add C.trivial C.anti (Or.inl C.marked)
    s.lift.two (fun v => ((P.aut v):R)⁻¹) ?_ ?_ ?_
  · intro t ht
    rw [P.split t ht,split_cast s]
    exact ZMod.mul_inv_of_unit _ ((s.unit_q.mul s.unit_q_sub).mul (sq_sub s))
  · intro t ht
    rw [P.jordan t ht,jordan_cast s]
    exact ZMod.mul_inv_of_unit _ (s.unit_q.mul s.unit_q_sub)
  · intro t ht
    rw [P.pair t ht,pair_cast s]
    exact ZMod.mul_inv_of_unit _ (sq_sub s)


omit [DecidableEq V] in
private theorem orbit_weight {r b c : ℕ} (h : r*b = c) (hu : IsUnit (c:R)) :
    (b:R)⁻¹ = (r:R) * (c:R)⁻¹ := by
  have hi := hu
  rw [← h,Nat.cast_mul] at hi
  apply (IsUnit.mul_iff.mp hi).2.mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ (IsUnit.mul_iff.mp hi).2,← mul_assoc,mul_comm (b:R),
    ← Nat.cast_mul,h,ZMod.mul_inv_of_unit _ hu]

variable [CharP k 2] [IsAlgClosed k]

/-- The sign in the normalized reversal is minus one. -/
def flags (s : Square n a q d) (C : Character σ A s.lift.u) :
    Flags Γ V U (Fin (q^2+1)) q s.lift.u := by
  refine (P.sphere s C).flagsOfMaps.{0} σ A C.anti (Or.inl C.marked) s.lift.two
    (fun e => ((P.stabilizer e):R)⁻¹) P.src P.flip P.invol (fun e => by rw [P.reverse])
    (Fintype.card_fin _) (by have := s.q_large; omega) ⟨_,s.q_power⟩
    P.ρ₂ P.injective₂ P.quadratic ?_
  intro v hv
  have hnc : ¬(∃ r, ∀ t ∈ normFiber σ (P.shape.det v), P.shape.m v t = r) := by
    rintro ⟨r,hr⟩
    exact hv (phi_unstable (q:R) C.χ σ _ _
      (zero_sum C.χ C.add σ C.anti (marked_unit (Or.inl C.marked) s.lift.two) _) hr)
  obtain ⟨route,W,hsrc,hcount,hflip,hW⟩ := P.directions v hnc
  refine ⟨route,hsrc,fun e he => orbit_weight (hcount e he) (P.aut_unit s v hnc),
    P.shape.det v,P.shape.m v,W,rfl,?_,hW⟩
  intro i
  change phi (q:R) C.χ σ (P.shape.det _) (P.shape.m _) =
    phi (q:R) C.χ σ _ _
  rw [(hflip i).1,(hflip i).2]

/-- The old vector is the sum of the two spherical values. -/
theorem old (e : U) :
    (P.flags s C).old e =
      phi (q:R) C.χ σ (P.shape.det (P.src e)) (P.shape.m (P.src e)) +
      phi (q:R) C.χ σ (P.shape.det (P.src (P.flip e))) (P.shape.m (P.src (P.flip e))) := by
  change _ - (-1:R) * _ = _
  rw [neg_one_mul,sub_neg_eq_add]
  rfl

/-- The lower modifications on both ends of a flag use the same
direction at the rational place. -/
def Rational (route : Fin (q+1) → U) : Prop :=
  ∃ (δ : Γ) (W W' : Option k → Γ → ℕ),
    SingleModel.{0} q σ δ W ∧ SingleModel.{0} q σ δ W' ∧
    ∀ i, P.shape.det (P.src (route i)) = δ ∧
      P.shape.det (P.src (P.flip (route i))) = δ ∧
      P.shape.m (P.src (route i)) = W (P.ρ i) ∧
      P.shape.m (P.src (P.flip (route i))) = W' (P.ρ i)

theorem geometric {route : Fin (q+1) → U} (h : P.Rational route) :
    (P.flags s C).GeometricRow.{0} σ P.ρ (fun i => some (route i)) := by
  obtain ⟨δ,W,W',hW,hW',hr⟩ := h
  refine ⟨δ,δ,W,W',hW,hW',?_⟩
  intro i
  rw [Option.elim_some,P.old]
  rw [(hr i).1,(hr i).2.1,(hr i).2.2.1,(hr i).2.2.2]
  rfl

end FlagAtlas
end BinaryCircle
