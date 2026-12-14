import BinaryHermite.OddSwitch

/-!
# Switching two rational modifications in local coordinates

Fix the odd source and keep every component outside the rational
places unchanged. A lower modification replaces the lattice at its
place. A subsequent upper modification is a second lower modification
followed by tensoring with the line of the second place.

The frame of the intermediate object can depend on the first direction.
It suffices that returning to the original frame is injective on
directions. The resulting permutation of pairs and the final twist
are derived here.
-/

namespace BinaryHermite.OddHecke

universe u

variable {E W O T Y F : Type*} {q : ℕ}
  [AddCommGroup T] [DecidableEq T] [AddAction T O]

/-- Coordinates centered at an odd source. The normalizing operation
keeps the remaining lattices and the marked flag fixed, and tensors
the twice-lowered bundle with the degree-one reference line. -/
structure LocalCoordinates (source : E → W) (upper : T → W → Fin (q+1) → O)
    (lower : T → Y → Fin (q+1) → E) (y : Y) where
  L : T → Type u
  original : ∀ a, L a
  cut : ∀ a, Fin (q+1) → L a
  normalize : (∀ a, L a) → O
  frame : ∀ a b : T, a ≠ b → Fin (q+1) → Fin (q+1) → Fin (q+1)
  injective : ∀ a b h i, Function.Injective (frame a b h i)
  evaluate : ∀ a b h i j, upper b (source (lower a y i)) j =
    b +ᵥ normalize (Function.update (Function.update original a (cut a i))
      b (cut b (frame a b h i j)))

namespace LocalCoordinates

variable {source : E → W} {upper : T → W → Fin (q+1) → O}
  {lower : T → Y → Fin (q+1) → E} {y : Y}
  (P : LocalCoordinates.{u} source upper lower y)

noncomputable def change (a b : T) (h : a ≠ b) (i : Fin (q+1)) : Equiv.Perm (Fin (q+1)) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (P.injective a b h i))

/-- Convert the second choice to the original frame, interchange
the independent choices and return to the other intermediate frame. -/
noncomputable def exchange (a b : T) (h : a ≠ b) : Equiv.Perm (Fin (q+1) × Fin (q+1)) :=
  ((Equiv.prodShear (Equiv.refl _) (P.change a b h)).trans (Equiv.prodComm _ _)).trans
    (Equiv.prodShear (Equiv.refl _) (fun i => (P.change b a h.symm i).symm))

theorem exchange_twist (a b : T) (h : a ≠ b) (i : Fin (q+1) × Fin (q+1)) :
    upper b (source (lower a y i.1)) i.2 =
      (b-a) +ᵥ upper a (source (lower b y (P.exchange a b h i).1))
        (P.exchange a b h i).2 := by
  let j := P.change a b h i.1 i.2
  change upper b (source (lower a y i.1)) i.2 =
    (b-a) +ᵥ upper a (source (lower b y j)) ((P.change b a h.symm j).symm i.1)
  have hj : P.frame b a h.symm j ((P.change b a h.symm j).symm i.1) = i.1 :=
    (P.change b a h.symm j).apply_symm_apply _
  rw [P.evaluate a b h,P.evaluate b a h.symm,hj,← add_vadd,sub_add_cancel,
    Function.update_comm h]
  rfl

/-- This form is independent of the choice of degree-one reference
in the specification of the switch. -/
theorem matching (data : ∀ z, Nonempty (LocalCoordinates.{u} source upper lower z)) :
    ∀ a b, a ≠ b → ∀ z, ∃ π : Equiv.Perm (Fin (q+1) × Fin (q+1)),
      ∀ i, ∃ t : T, upper b (source (lower a z i.1)) i.2 =
        t +ᵥ upper a (source (lower b z (π i).1)) (π i).2 := by
  intro a b h z
  obtain ⟨Q⟩ := data z
  exact ⟨Q.exchange a b h,fun i => ⟨b-a,Q.exchange_twist a b h i⟩⟩

theorem switch (tag : O → Option F) (ht : ∀ (t : T) z, tag (t +ᵥ z) = tag z)
    (data : ∀ z, Nonempty (LocalCoordinates.{u} source upper lower z)) :
    Switch tag source upper (fun a z i => some (lower a z i)) :=
  switch_of_twist tag source upper lower ht (matching data)

end LocalCoordinates
end BinaryHermite.OddHecke
