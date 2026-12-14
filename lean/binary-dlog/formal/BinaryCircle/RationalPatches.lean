import BinaryCircle.RationalPaths

/-!
# Switching rational places by local lattice replacement

A lower modification changes a single rational component and leaves
the others and the flag unchanged. The upper operation is described as
a lower modification followed by tensoring with the line of the place.
Two replacements at distinct positions determine the intermediate
lattice uniquely and can be made in the opposite order. These facts
give the permutation needed in the comparison theorem even when the
representatives use different generic frames.
-/

noncomputable section
namespace BinaryCircle

open BinaryHermite.OddHecke

namespace Replacement

variable {T B : Type*} [DecidableEq T] {L : T → Type*}

abbrev System (B : Type*) (L : T → Type*) := B × (∀ a, L a)

/-- The first component keeps all external data, including the flag. -/
def At (cut : ∀ a, L a → L a → Prop) (a : T) (x y : System B L) : Prop :=
  ∃ v : L a, cut a (x.2 a) v ∧ y = (x.1, Function.update x.2 a v)

variable {a b : T} {x y y' z : System B L} {cut : ∀ a, L a → L a → Prop}

theorem middle (h : a ≠ b) (ha : At cut a x y) (hb : At cut b y z) :
    y = (x.1, Function.update x.2 a (z.2 a)) := by
  obtain ⟨u,_,rfl⟩ := ha
  obtain ⟨v,_,rfl⟩ := hb
  simp only [Function.update_of_ne h,Function.update_self]

theorem unique (h : a ≠ b) (ha : At cut a x y) (hb : At cut b y z)
    (ha' : At cut a x y') (hb' : At cut b y' z) : y = y' :=
  (middle h ha hb).trans (middle h ha' hb').symm

theorem switch (h : a ≠ b) (ha : At cut a x y) (hb : At cut b y z) :
    ∃ w, At cut b x w ∧ At cut a w z := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  simp only [Function.update_of_ne h.symm] at hv
  refine ⟨(x.1,Function.update x.2 b v),⟨v,hv,rfl⟩,u,?_,?_⟩
  · simpa only [Function.update_of_ne h] using hu
  · exact Prod.ext rfl (Function.update_comm h u v x.2)

end Replacement

namespace RationalFrames

variable {T U W O J : Type*} [AddCommGroup T] [AddAction T O] [DecidableEq T]
  {q : ℕ} {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]
  {ι : J ↪ O} {source : U → W} {upper : T → W → Fin (q+1) → O}
  {lower : T → Twist.Seen T ι → Fin (q+1) → U}

/-- The top, middle and bottom objects have degrees one, zero and
minus one. The change of degree from top to bottom at b is tensoring
by the line of the negative divisor [b]. Only the lower neighbors
of occupied odd objects must belong to the chosen middle atlas. -/
structure Patches (P : RationalFrames q G X Y ι source upper lower) where
  B : Type
  L : T → Type
  Z : Type
  low : ∀ a, L a → L a → Prop
  top : Y → Replacement.System B L
  mid : X ↪ Replacement.System B L
  bot : Z → Replacement.System B L
  shift : T → Y ≃ Z
  twist : ∀ a b y, P.odd y = (b-a) +ᵥ P.odd ((shift a).symm (shift b y))
  first : ∀ a x y, P.adjacent a x y ↔ Replacement.At low a (top y) (mid x)
  second : ∀ a x y, P.adjacent a x y ↔ Replacement.At low a (mid x) (bot (shift a y))
  retain : ∀ a z w, Replacement.At low a (top (P.repO z)) w → w ∈ Set.range mid

namespace Patches

variable {P : RationalFrames q G X Y ι source upper lower} (H : P.Patches)

include H in
theorem unique (a b : T) (h : a ≠ b) (z : Twist.Seen T ι) :
    P.UniqueMiddle a b z := by
  intro w x x' ha hb ha' hb'
  apply H.mid.injective
  exact Replacement.unique h ((H.first _ _ _).mp ha) ((H.second _ _ _).mp hb)
    ((H.first _ _ _).mp ha') ((H.second _ _ _).mp hb')

theorem opposite (a b : T) (h : a ≠ b) (z : Twist.Seen T ι) (w : Y)
    (hw : P.Path a b z w) : P.Path b a z ((H.shift a).symm (H.shift b w)) := by
  obtain ⟨x,ha,hb⟩ := hw
  obtain ⟨t,ht,ht'⟩ := Replacement.switch h ((H.first _ _ _).mp ha) ((H.second _ _ _).mp hb)
  obtain ⟨x',rfl⟩ := H.retain b z t ht
  refine ⟨x',(H.first _ _ _).mpr ht,(H.second _ _ _).mpr ?_⟩
  rw [Equiv.apply_symm_apply]
  exact ht'

include H in
theorem swap : ∀ a b, a ≠ b → ∀ z, ∃ π : Equiv.Perm (Pair q), ∀ i, ∃ t : T,
    upper b (source (lower a z i.1)) i.2 =
      t +ᵥ upper a (source (lower b z (π i).1)) (π i).2 := by
  intro a b h z
  exact P.exchange a b z (H.unique a b h z) ((H.shift b).trans (H.shift a).symm)
    ((H.shift b).trans (H.shift a).symm).injective (H.opposite a b h z) (H.twist a b)

end Patches
end RationalFrames
end BinaryCircle
