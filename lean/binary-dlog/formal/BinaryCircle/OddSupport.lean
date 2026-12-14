import BinaryCircle.Other
import BinaryHermite.OddCatalog

/-!
# Constructing the finite support of the odd variables

For a chosen determinant the nonzero labels are the projective points
of the stable class and the two transverse orbits for each quotient
line. The injectivity hypothesis only concerns these labels. Extending
by all twists gives a finite support, with the twist orbits counted
before extending the support.
-/

noncomputable section

namespace BinaryCircle

open BinaryHermite.OddHecke

variable {T X W O : Type*} {q : ℕ}

namespace Target

/-- Only the two affine orbits of a split target are retained. -/
def encode : {z : Target T X // z ≠ .zero} → X ⊕ (T × Bool)
  | ⟨.stable x,_⟩ => .inl x
  | ⟨.rational t,_⟩ => .inr (t,false)
  | ⟨.outside t,_⟩ => .inr (t,true)
  | ⟨.zero,h⟩ => False.elim (h rfl)

def decode : X ⊕ (T × Bool) → Target T X
  | .inl x => .stable x
  | .inr (t,false) => .rational t
  | .inr (t,true) => .outside t

theorem decode_encode (z : {z : Target T X // z ≠ .zero}) : decode (encode z) = z.val := by
  rcases z with ⟨_|_|_|_,h⟩
  · rfl
  · exact (h rfl).elim
  · rfl
  · rfl

end Target

namespace Modifications

variable [AddCommGroup T] [AddAction T W] [AddAction T O] (M : Modifications q T X W O)

/-- Classes labeled by one of the two representative determinants. -/
abbrev Named := {p : Bool × O // M.shape p.1 p.2 ≠ .zero}

/-- Each stable flag or split affine orbit at a fixed representative
determines an isomorphism class. The zero labels remain unrestricted. -/
def Distinct : Prop := ∀ j, Set.InjOn (M.shape j) {y | M.shape j y ≠ .zero}

def labelCode (p : M.Named) : Bool × (X ⊕ (T × Bool)) :=
  (p.val.1,Target.encode ⟨M.shape p.val.1 p.val.2,p.property⟩)

theorem label_injective (h : M.Distinct) : Function.Injective M.labelCode := by
  rintro ⟨⟨j,y⟩,hy⟩ ⟨⟨j',y'⟩,hy'⟩ he
  have hj : j = j' := congrArg Prod.fst he
  subst j'
  have hcode := congrArg (fun p => Target.decode p.2) he
  simp only [labelCode,Target.decode_encode] at hcode
  have hz := h j hy hy' hcode
  exact Subtype.ext (Prod.ext rfl hz)

/-- Include every actual twist of any named odd object. -/
def orbitMap (p : T × M.Named) : O := p.1 +ᵥ p.2.val.2

abbrev Support := Set.range M.orbitMap

def support : M.Support ↪ O := ⟨Subtype.val,Subtype.val_injective⟩

theorem supported : M.Supported M.support := by
  intro j t y hy
  by_contra h
  have he : M.orbitMap (-t,⟨(j,t +ᵥ y),h⟩) = y := neg_vadd_vadd t y
  exact hy ⟨⟨y,⟨_,he⟩⟩,rfl⟩

/-- Projection to the occupied labels from the representative classes. -/
def column (p : M.Named) : Twist.Label T M.support :=
  ⟨Twist.key T p.val.2,⟨⟨p.val.2,⟨(0,p),zero_vadd T _⟩⟩,rfl⟩⟩

theorem column_surjective : Function.Surjective M.column := by
  rintro ⟨g,⟨⟨y,⟨⟨t,p⟩,rfl⟩⟩,rfl⟩⟩
  exact ⟨p,Subtype.ext ((Twist.key_eq T).mpr ⟨t,rfl⟩).symm⟩

variable [Finite T] [Finite X]

theorem named_finite (h : M.Distinct) : Finite M.Named :=
  Finite.of_injective _ (M.label_injective h)

theorem support_finite (h : M.Distinct) : Finite M.Support := by
  let : Finite M.Named := M.named_finite h
  exact Set.finite_range M.orbitMap

theorem named_bound (h : M.Distinct) :
    Nat.card M.Named ≤ 2*(Nat.card X + 2*Nat.card T) := by
  have hi := Nat.card_le_card_of_injective _ (M.label_injective h)
  simpa only [Nat.card_prod,Nat.card_sum,Nat.card_eq_fintype_card (α:=Bool),
    Fintype.card_bool,Nat.mul_comm (Nat.card T)] using hi

theorem support_bound (h : M.Distinct) :
    Nat.card M.Support ≤ Nat.card T * (2*(Nat.card X + 2*Nat.card T)) := by
  let : Finite M.Named := M.named_finite h
  apply le_trans (Nat.card_le_card_of_surjective (Set.rangeFactorization M.orbitMap)
    Set.rangeFactorization_surjective)
  rw [Nat.card_prod]
  exact Nat.mul_le_mul_left _ (M.named_bound h)

/-- Averaging needs at most one odd column per named class, independent
of the number of twists of that class. -/
theorem column_bound (h : M.Distinct) :
    Nat.card (Twist.Label T M.support) ≤ 2*(Nat.card X + 2*Nat.card T) := by
  let : Finite M.Named := M.named_finite h
  exact (Nat.card_le_card_of_surjective _ M.column_surjective).trans (M.named_bound h)

end Modifications
end BinaryCircle
