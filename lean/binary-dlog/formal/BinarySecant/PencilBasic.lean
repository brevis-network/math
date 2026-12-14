import BinaryCircle.Basic
import Mathlib.Tactic.Abel

/-!
# The degree-two pencil over a non-double point

A finite row index labels an unordered rational pair at every prescribed
sum. The single pencil used here consists of the pairs of sum b true.
Its rational and conjugate labels are obtained by the same unique-index
operation. Translating by minus r selects a new index at sum b true − 2r.
-/

noncomputable section

namespace BinarySecant

open BinaryCircle

variable {T Γ X J R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]

abbrev Trace (D : Data T Γ X J R) := {x : Γ // D.tr x = D.b true}

/-- Point-group information about the actual pair enumeration. -/
structure Pencil (D : Data T Γ X J R) : Prop where
  odd : ∀ t : T, t+t ≠ D.b true
  anti : D.σ D.A = -D.A
  distinct : D.A ≠ -D.A
  sum : ∀ a i, (D.pair a i).1 + (D.pair a i).2 = D.ι a
  types : ∀ a i, let p := D.pair a i
    (D.σ p.1 = p.1 ∧ D.σ p.2 = p.2) ∨ (D.σ p.1 = p.2 ∧ D.σ p.2 = p.1)
  complete : ∀ a x y, x+y = D.ι a →
    ((D.σ x = x ∧ D.σ y = y) ∨ (D.σ x = y ∧ D.σ y = x)) →
    ∃! i, D.pair a i = (x,y) ∨ D.pair a i = (y,x)

namespace Pencil

variable {D : Data T Γ X J R} (P : Pencil D)

theorem fixed (D : Data T Γ X J R) (x : T) : D.σ (D.ι x) = D.ι x :=
  (D.fixed _).mpr ⟨x,rfl⟩

theorem tr_base (D : Data T Γ X J R) (x : T) : D.tr (D.ι x) = x+x := by
  apply D.inj
  rw [D.tr_spec,fixed,map_add]

theorem tr_conj (D : Data T Γ X J R) (x : Γ) : D.tr (D.σ x) = D.tr x := by
  apply D.inj
  rw [D.tr_spec,D.tr_spec,D.invol,add_comm]

include P in
theorem tr_mark : D.tr D.A = 0 := by
  apply D.inj
  rw [D.tr_spec,P.anti,add_neg_cancel,map_zero]

def conj (_P : Pencil D) (a : Trace D) : Trace D :=
  ⟨D.σ a.val,(tr_conj D _).trans a.property⟩

def shift : Trace D ≃ Trace D where
  toFun a := ⟨a.val - D.A,by rw [map_sub,P.tr_mark,sub_zero,a.property]⟩
  invFun a := ⟨a.val + D.A,by rw [map_add,P.tr_mark,add_zero,a.property]⟩
  left_inv a := Subtype.ext (sub_add_cancel _ _)
  right_inv a := Subtype.ext (add_sub_cancel_right _ _)

@[simp] theorem conj_val (a : Trace D) : (P.conj a).val = D.σ a.val := rfl
@[simp] theorem shift_val (a : Trace D) : (P.shift a).val = a.val - D.A := rfl

@[simp] theorem conj_conj (a : Trace D) : P.conj (P.conj a) = a :=
  Subtype.ext (D.invol _)

theorem conj_ne (a : Trace D) : P.conj a ≠ a := by
  intro h
  have he : D.σ a.val = a.val := congrArg Subtype.val h
  obtain ⟨t,ht⟩ := (D.fixed _).mp he
  exact P.odd t ((tr_base D t).symm.trans ((congrArg D.tr ht).trans a.property))

include P in
theorem base_spec (a : T) :
    ∃! i, D.pair (D.b true) i = (D.ι a,D.ι (D.b true - a)) ∨
      D.pair (D.b true) i = (D.ι (D.b true - a),D.ι a) :=
  P.complete _ _ _ (by rw [← map_add,add_sub_cancel]) (Or.inl ⟨fixed D _,fixed D _⟩)

include P in
theorem trace_spec (a : Trace D) :
    ∃! i, D.pair (D.b true) i = (a.val,D.σ a.val) ∨
      D.pair (D.b true) i = (D.σ a.val,a.val) :=
  P.complete _ _ _ (by rw [← D.tr_spec,a.property]) (Or.inr ⟨rfl,D.invol _⟩)

def v (a : T) : J := (P.base_spec a).exists.choose

def k (a : Trace D) : J := (P.trace_spec a).exists.choose

/-- Actual translation, before forgetting the order of the pair. -/
def translated (D : Data T Γ X J R) (r : T) (i : J) : Γ × Γ :=
  ((D.pair (D.b true) i).1 - D.ι r,(D.pair (D.b true) i).2 - D.ι r)

include P in
theorem shift_spec (r : T) (i : J) :
    ∃! j, D.pair (D.b true - 2 • r) j = translated D r i ∨
      D.pair (D.b true - 2 • r) j = (translated D r i).swap := by
  apply P.complete
  · simp only [two_nsmul,map_sub,map_add,sub_add_sub_comm,P.sum]
  · rcases P.types (D.b true) i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl (by simp only [map_sub,fixed,h₁,h₂,and_self])
    · exact Or.inr (by simp only [map_sub,fixed,h₁,h₂,true_and])

def τ (r : T) (i : J) : J := (P.shift_spec r i).exists.choose

theorem v_pair (a : T) :
    D.pair (D.b true) (P.v a) = (D.ι a,D.ι (D.b true - a)) ∨
      D.pair (D.b true) (P.v a) = (D.ι (D.b true - a),D.ι a) :=
  (P.base_spec a).exists.choose_spec

theorem k_pair (a : Trace D) :
    D.pair (D.b true) (P.k a) = (a.val,D.σ a.val) ∨
      D.pair (D.b true) (P.k a) = (D.σ a.val,a.val) :=
  (P.trace_spec a).exists.choose_spec

theorem τ_pair (r : T) (i : J) :
    D.pair (D.b true - 2 • r) (P.τ r i) = translated D r i ∨
      D.pair (D.b true - 2 • r) (P.τ r i) = (translated D r i).swap :=
  (P.shift_spec r i).exists.choose_spec

end Pencil
end BinarySecant
