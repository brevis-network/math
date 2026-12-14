import BinaryCircle.Double
import BinaryCircle.SectionData
import BinaryHecke.LangClosed

/-!
# Lifting projective labels to the double covers

The adjugate inverts a projective change of coordinate. Over the
algebraic closure every finite abscissa has an ordinate, and the
origin realizes infinity. Thus every requested label has both
branches, with the same point repeated on a ramified fiber.
-/

noncomputable section
namespace BinaryCircle

open BinaryHecke.Model

namespace Plane

variable {k L : Type*} [Field k] [Field L]

def Mobius.adjugate (M : Mobius L) : Mobius L :=
  ⟨M.d,-M.b,-M.c,M.a,by rw [mul_comm M.d,neg_mul_neg]; exact M.nz⟩

theorem Mobius.apply_adjugate (M : Mobius L) (v : L × L) :
    M.apply (M.adjugate.apply v) = (M.a*M.d-M.b*M.c) • v := by
  ext <;> simp only [apply,adjugate,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem direction_witness [DecidableEq L] (x : Option L) :
    ∃ v : L × L, v ≠ 0 ∧ direction v = x := by
  cases x with
  | none => exact ⟨(1,0),by simp,by simp [direction]⟩
  | some x => exact ⟨(x,1),by simp,by simp [direction]⟩

variable [Algebra k L] [DecidableEq L] [CharP k 2] [IsAlgClosed L] {A C : k}

theorem abscissa_surjective (hc : C ≠ 0) :
    Function.Surjective fun U : Point L A C => direction (abscissa U) := by
  rintro (_|x)
  · exact ⟨0,by simp [direction]⟩
  · obtain ⟨w,hw⟩ := ordinate (algebraMap k L A) (algebraMap k L C) x
    obtain ⟨U,hu,hx,_⟩ := realize hc x w hw
    exact ⟨U,by simp [abscissa_of_ne_zero hu,hx,direction]⟩

/-- Translation, the abscissa map, then an invertible projective
transformation are jointly surjective. -/
theorem cover_surjective (hc : C ≠ 0) (M : Mobius L) (H : Point L A C) :
    Function.Surjective (cover M H) := by
  intro x
  obtain ⟨v,hv,hx⟩ := direction_witness x
  obtain ⟨U,hu⟩ := abscissa_surjective (A:=A) hc (direction (M.adjugate.apply v))
  refine ⟨U+H,?_⟩
  rw [cover,add_sub_cancel_right,
    (M.direction_eq_iff (abscissa_ne_zero U) (M.adjugate.apply_ne_zero hv)).mpr hu,
    M.apply_adjugate,direction_smul M.nz,hx]

end Plane

namespace Weight.DoubleCover

variable {T Γ X I R k L : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [Field k] [Field L] [Algebra k L] [DecidableEq L] [CharP k 2] [IsAlgClosed L]
  {A C : k} {q : ℕ}

/-- Build the complete double-cover interface using the two half-points
and their coordinate matrices. Surjectivity and the fiber equations are
consequences of these choices. -/
def of_halves (D : Data T Γ X I R) (emb : Γ →+ Point L A C)
    (π₁ : Point L A C →+ Point L A C) (q : ℕ) (hc : C ≠ 0)
    (center : Bool → Γ) (trace : ∀ j, D.tr (center j) = D.b j)
    (label : X → Option L) (infinity : X) (hinf : label infinity = none)
    (M : Bool → Plane.Mobius L) (H : Bool → Point L A C)
    (hh : ∀ j, 2 • H j = branch D emb (center j) j)
    (hl : ∀ j t, Plane.cover (M j) (H j) (emb (t-center j)) = label (D.label j t))
    (hf : ∀ j U, Plane.cover (M j) (H j) (π₁ U) =
      Plane.frob q (Plane.cover (M j) (H j) U)) :
    DoubleCover D emb π₁ L q where
  center := center
  trace := trace
  label := label
  infinity := infinity
  infinity_eq := hinf
  proj j := Plane.cover (M j) (H j)
  onto j x := Plane.cover_surjective hc (M j) (H j) (label x)
  fiber_iff j U V := Plane.cover_fiber _ _ U V (hh j)
  at_label := hl
  frob := hf

/-- The rational matrices computed from the halves supply Frobenius
compatibility without an additional hypothesis on the projection. -/
def of_model [Fintype k] [CharP L 2]
    (D : Data T Γ X I R) (emb : Γ →+ Point L A C) (hc : C ≠ 0)
    (center : Bool → Γ) (trace : ∀ j, D.tr (center j) = D.b j)
    (label : X → Option L) (infinity : X) (hinf : label infinity = none)
    (H : Bool → Point L A C) (hh : ∀ j, 2 • H j = branch D emb (center j) j)
    (hfix : ∀ j, π L A C (branch D emb (center j) j) = branch D emb (center j) j)
    (hl : ∀ j t, Plane.cover (Plane.coverMatrix (H j) hc) (H j) (emb (t-center j)) =
      label (D.label j t)) :
    DoubleCover D emb (π L A C) L (Fintype.card k) :=
  of_halves D emb _ _ hc center trace label infinity hinf (fun j => Plane.coverMatrix (H j) hc)
    H hh hl (fun j => (Plane.coverMatrix_spec (H j) hc (by rw [hh,hfix])).2)

end Weight.DoubleCover
end BinaryCircle
