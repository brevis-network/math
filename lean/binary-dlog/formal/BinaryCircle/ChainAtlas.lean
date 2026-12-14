import BinaryHermite.OddChains
import BinaryHermite.SquareStabilizer

/-!
# Integral data for chain reversal

The input consists of ordinary orbit labels, stabilizer orders and
integer cardinalities. The coefficient ring is introduced only in the
proof passing to the two weighted incidence matrices.
-/

noncomputable section

namespace BinaryCircle

open BinaryHermite BinaryHermite.OddHecke BinaryHermite.Square

/-- The elementary bound furnished by reduction to a rational fiber. -/
def AutOrder (q c : ℕ) : Prop :=
  ∃ j : ℕ, c ∣ 2^j * (q*(q-1)*(q^2-1))

variable {n a d q : ℕ}

/-- A faithful action in a local frame implies the order condition. -/
theorem AutOrder.of_frame {k B G : Type*} [Field k] [CharP k 2] [Fintype k]
    [CommRing B] [IsLocalRing B] [Group G] [Finite G] (hk : Fintype.card k = q)
    (φ : B →+* k) (hφ : Function.Surjective φ)
    (ι : G →* Matrix (Fin 2) (Fin 2) B) (hi : Function.Injective ι) :
    AutOrder q (Nat.card G) := by
  obtain ⟨j,r,he,_,hr⟩ := BinaryHecke.Stabilizer.order_decomposition φ hφ ι hi
  have hg : Nat.card (Matrix (Fin 2) (Fin 2) k)ˣ = q*(q-1)*(q^2-1) := by
    have hq : 0 < q := hk ▸ Fintype.card_pos
    apply Nat.cast_injective (R:=ℤ)
    rw [Square.card_gl_two ℤ hk,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hq,
      Nat.cast_sub (show 1 ≤ q^2 from Nat.pow_pos hq),Nat.cast_one,Nat.cast_pow]
  refine ⟨j,?_⟩
  rw [he,← hg]
  exact Nat.mul_dvd_mul_left _ hr

theorem AutOrder.unit {c : ℕ} (h : AutOrder q c) (s : Square n a q d) :
    IsUnit (c : ZMod ((remaining n q)^2)) := by
  obtain ⟨j,hj⟩ := h
  apply isUnit_of_dvd_unit (Nat.cast_dvd_cast hj)
  have hq := s.q_pos
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,
    Nat.cast_sub hq,Nat.cast_sub (show 1 ≤ q^2 from Nat.pow_pos hq),
    Nat.cast_one,Nat.cast_pow]
  have hu := s.unit_q_add.mul s.unit_q_sub
  rw [← sq_sub_sq,one_pow] at hu
  exact (s.unit_two.pow j).mul ((s.unit_q.mul s.unit_q_sub).mul hu)

variable {U V C : Type*} [Fintype U] [Fintype V] [DecidableEq C]

/-- One orientation of a chain. Its automorphism order refers to
the initial vertex, while the stabilizer is attached to the chain. -/
structure ChainSide (q : ℕ) (aut : U → ℕ) (stab : C → ℕ) where
  orbit : U → C
  size : C → ℕ
  order : ∀ z, AutOrder q (size z)
  base : ∀ i, size (orbit i) = aut i
  count : ∀ z, (Finset.univ.filter fun i => orbit i = z).card * stab z = size z

/-- Reverse chains use a common label and common stabilizer. -/
structure ChainAtlas (q : ℕ) (aut : U → ℕ) (back : V → ℕ) where
  Label : Type
  [fin : Fintype Label]
  [dec : DecidableEq Label]
  stab : Label → ℕ
  forward : ChainSide q aut stab
  backward : ChainSide q back stab

attribute [instance] ChainAtlas.fin ChainAtlas.dec

local notation "R" => ZMod ((remaining n q)^2)

def ChainSide.orbits {aut : U → ℕ} {stab : C → ℕ}
    (H : ChainSide q aut stab) (s : Square n a q d) :
    DirectionOrbits C (fun i => ((aut i):R)⁻¹) stab where
  orbit := H.orbit
  aut := H.size
  unit z := (H.order z).unit s
  weight i := by
    rw [← H.base i]
    exact ZMod.mul_inv_of_unit _ ((H.order _).unit s)
  count := H.count

def ChainAtlas.reversal {aut : U → ℕ} {back : V → ℕ}
    (H : ChainAtlas q aut back) (s : Square n a q d) :
    Reversal.{0} (fun i => ((aut i):R)⁻¹) (fun j => ((back j):R)⁻¹) where
  Label := H.Label
  stab := H.stab
  forward := H.forward.orbits s
  backward := H.backward.orbits s

end BinaryCircle
