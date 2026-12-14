import BinaryHermite.OddSquareRun

/-!
# The scalar projection

The auxiliary point variables can have a kernel. The projected module
is nevertheless isomorphic to the coefficient ring, with no assumption
that a single coordinate of the reference solution is a unit.
-/

namespace BinaryCircle.Data
open BinaryHecke BinaryKummer.Presentation

variable {T Γ X I : Type*} [AddCommGroup T] [AddCommGroup Γ] [Fintype T]
  [Fintype X] [DecidableEq X] [DecidableEq T] {L : ℕ}
  (B : Data T Γ X I (ZMod L))

/-- The set of scalar vectors admitting point variables. -/
def projected : Submodule (ZMod L) (T → ZMod L) where
  carrier := {v | ∃ p, B.Solves v p}
  zero_mem' := by
    refine ⟨0,(B.vector_iff _ _).mp ?_⟩
    have hz : Matrix.vector (0 : T → ZMod L) (0 : Bool → X → ZMod L) = 0 := by
      ext (t|t) <;> rfl
    rw [hz]
    exact fun _ => dotProduct_zero _
  add_mem' := by
    rintro v w ⟨p,hp⟩ ⟨r,hr⟩
    refine ⟨p+r,(B.vector_iff _ _).mp ?_⟩
    have he : Matrix.vector (v+w) (p+r) = Matrix.vector v p + Matrix.vector w r := by
      ext (t|t) <;> rfl
    intro j
    rw [he,dotProduct_add,(B.vector_iff _ _).mpr hp j,(B.vector_iff _ _).mpr hr j,add_zero]
  smul_mem' := by
    rintro a v ⟨p,hp⟩
    refine ⟨a • p,(B.vector_iff _ _).mp ?_⟩
    have he : Matrix.vector (a • v) (a • p) = a • Matrix.vector v p := by
      ext (t|t) <;> rfl
    intro j
    rw [he,dotProduct_smul,(B.vector_iff _ _).mpr hp j,smul_zero]

variable [NeZero L] {B} {v : T → ZMod L} {p : Bool → X → ZMod L}

/-- A primitive reference solution gives every scalar vector in
one and only one way. -/
theorem Solves.coordinate (h : B.Solves v p) (hprim : Primitive v) (hc : B.Crosses)
    (w : B.projected) : ∃! a : ZMod L, ∀ i, w.val i = a * v i := by
  obtain ⟨r,hr⟩ := w.property
  exact OddPairing.multiple_of_primitive (hc _ _ _ _ h hr) hprim

/-- Freeness of the projection over the composite ring. -/
noncomputable def Solves.equivalence (h : B.Solves v p) (hprim : Primitive v)
    (hc : B.Crosses) : ZMod L ≃ₗ[ZMod L] B.projected :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (ZMod L) B.projected (⟨v,p,h⟩ : B.projected)) (by
      constructor
      · intro a b he
        have hm : ∀ i, a * v i = b * v i :=
          fun i => congrArg (fun z : B.projected => z.val i) he
        obtain ⟨w,hw⟩ := OddPairing.primitive_certificate hprim
        have hs : a • v = b • v := funext hm
        have hr := congrArg (fun z => w ⬝ᵥ z) hs
        simpa only [dotProduct_smul,hw,smul_eq_mul,mul_one] using hr
      · intro w
        obtain ⟨a,ha,_⟩ := h.coordinate hprim hc w
        exact ⟨a,Subtype.ext (funext ha).symm⟩)

theorem Solves.projected_card (h : B.Solves v p) (hprim : Primitive v)
    (hc : B.Crosses) : Nat.card B.projected = L :=
  (Nat.card_congr (h.equivalence hprim hc).symm.toEquiv).trans
    (Nat.card_eq_fintype_card.trans (ZMod.card L))

end BinaryCircle.Data
