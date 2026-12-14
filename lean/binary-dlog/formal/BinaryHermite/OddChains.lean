import BinaryHermite.OddStep

/-!
# Reciprocal automorphism weights on reversed lattice chains

The geometric input groups the choices of a direction into isomorphism
classes of chains. Reversing a chain may change its underlying bundle
by a degree-zero twist. The chain stabilizer is the same in both
orientations, while the bundle automorphism orders can differ. The
two orbit-stabilizer counts therefore give equal total mass.
-/

namespace BinaryHermite.OddHecke

open Matrix

universe u

variable {R U V C : Type*} [CommRing R] [Fintype U] [Fintype V] [DecidableEq C]

/-- One orientation of the chain classes. The weight of each direction
is the inverse order of the underlying bundle automorphism group. -/
structure DirectionOrbits (C : Type*) [DecidableEq C] (w : U → R) (stab : C → ℕ) where
  orbit : U → C
  aut : C → ℕ
  unit : ∀ z, IsUnit (aut z:R)
  weight : ∀ x, (aut (orbit x):R) * w x = 1
  count : ∀ z, (Finset.univ.filter fun x => orbit x = z).card * stab z = aut z

namespace DirectionOrbits

variable {w : U → R} {stab : C → ℕ} (H : DirectionOrbits C w stab)

include H

theorem stabilizer_unit (z : C) : IsUnit (stab z:R) := by
  have hu := H.unit z
  rw [← H.count,Nat.cast_mul] at hu
  exact (IsUnit.mul_iff.mp hu).2

theorem mass (z : C) :
    (stab z:R) * (∑ x with H.orbit x = z, w x) = 1 := by
  apply (H.unit z).mul_left_cancel
  rw [mul_left_comm,Finset.mul_sum,mul_one]
  have he : (∑ x with H.orbit x = z, (H.aut z:R) * w x) =
      ∑ _x with H.orbit _x = z, (1:R) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [← (Finset.mem_filter.mp hx).2,H.weight]
  rw [he,Finset.sum_const,nsmul_eq_mul,mul_one,mul_comm,← Nat.cast_mul,H.count]

end DirectionOrbits

/-- A common label for a chain and its reverse. -/
structure Reversal (w : U → R) (b : V → R) where
  Label : Type u
  [fin : Fintype Label]
  [dec : DecidableEq Label]
  stab : Label → ℕ
  forward : DirectionOrbits Label w stab
  backward : DirectionOrbits Label b stab

attribute [instance] Reversal.fin Reversal.dec

theorem Reversal.mass {w : U → R} {b : V → R} (H : Reversal w b) :
    ∑ i, w i = ∑ j, b j := by
  rw [← Finset.sum_fiberwise _ H.forward.orbit,← Finset.sum_fiberwise _ H.backward.orbit]
  apply Fintype.sum_congr
  intro z
  apply (H.forward.stabilizer_unit z).mul_left_cancel
  rw [H.forward.mass,H.backward.mass]

section Matrices

variable {E F T O W Y : Type*} [DecidableEq E] [DecidableEq F] {q L : ℕ}

/-- All upper directions leading to a chosen odd orbit. -/
def upward (tag : O → Option F) (source : E → W) (upper : T → W → Fin (q+1) → O)
    (a : T) (e : E) (g : F) : Finset (Fin (q+1)) :=
  Finset.univ.filter fun i => tag (upper a (source e) i) = some g

/-- All reverse directions from the full odd orbit leading to a
specified even class. -/
def downward (targets : F → Finset Y) (lower : T → Y → Fin (q+1) → Option E)
    (a : T) (e : E) (g : F) : Finset (Y × Fin (q+1)) :=
  (targets g ×ˢ Finset.univ).filter fun p => lower a p.1 p.2 = some e

/-- Reversal, stated only on the two relevant finite sets of directions. -/
def Chains (w : E → R) (c : Y → R) (tag : O → Option F) (source : E → W)
    (upper : T → W → Fin (q+1) → O) (targets : F → Finset Y)
    (lower : T → Y → Fin (q+1) → Option E) : Prop :=
  ∀ a e g, Nonempty (Reversal.{u}
    (fun _ : upward tag source upper a e g => w e)
    (fun z : downward targets lower a e g => c z.val.1))

/-- Entrywise balance includes the minus sign from the normalization
of the upper operator and the minus sign of the odd-degree pairing. -/
theorem Chains.balance {w : E → ZMod (L^2)} {c : Y → ZMod (L^2)} {tag : O → Option F}
    {source : E → W} {upper : T → W → Fin (q+1) → O} {targets : F → Finset Y}
    {lower : T → Y → Fin (q+1) → Option E}
    (D : Chains w c tag source upper targets lower) (a : T) (e : E) (g : F) :
    w e * upperMatrix L tag source upper a e g =
      (-1) * reverseMatrix targets c lower a g e := by
  obtain ⟨H⟩ := D a e g
  have he := H.mass
  rw [Finset.sum_coe_sort _ (fun _ => w e),Finset.sum_coe_sort (downward targets lower a e g) (fun z => c z.1)] at he
  rw [upward,downward,Finset.sum_filter,Finset.sum_filter,Finset.sum_product] at he
  rw [neg_one_mul]
  simp only [upperMatrix,reverseMatrix,Matrix.of_apply,mul_neg,Finset.mul_sum,
    mul_ite,mul_zero,mul_one]
  exact congrArg Neg.neg he

end Matrices
end BinaryHermite.OddHecke
