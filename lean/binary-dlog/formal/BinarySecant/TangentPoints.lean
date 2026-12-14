import BinarySecant.Tangency
import BinarySecant.Active

/-!
# The points of tangency on the finite quadric

The point in a special row avoids the boundary because its label pair
cannot contain a rational tag. Equality at two distinct trace parameters
would force four times the translation to vanish.
-/

namespace BinarySecant.Tangent.Section

open BinaryCircle Plane

variable {T Γ K I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [Field K] [CommRing R]
  {D : Data T Γ (Option K) I R} {q : ℕ} [DecidableEq Γ] [DecidableEq K]
  {U : Covers Γ K} (S : Section D q U) (P : Pencil D) (r : Active T)
include S P

theorem tangent_interior (t : Trace D) :
    D.label true (t.val-D.ι r.val) ∉ Set.range (D.z true) := by
  rintro ⟨v,hv⟩
  have he := (S.tangent_eval P r t (D.z true v) (frob q (D.z true v))).mpr (Or.inl hv)
  have h := (S.boundary_eval P r _ v).mp he
  exact h.elim (separate P _ t) (separate P _ (P.shift t))

theorem tangent_injective (W : Window (D.b true)) :
    Function.Injective (fun t : Trace D => D.label true (t.val-D.ι r.val)) := by
  intro t w he
  dsimp only at he
  have ha := U.left.nz (t.val-D.ι r.val)
  have hb := U.left.nz (w.val-D.ι r.val)
  rw [← S.first,← S.first,direction_eq_iff ha hb,U.left.pair,S.left] at he
  rcases he with h|h
  · exact Subtype.ext (sub_left_inj.mp h).symm
  have hs : w.val+t.val = D.ι (D.b true)+D.A+(D.ι r.val+D.ι r.val) := by
    calc
      _ = (w.val-D.ι r.val)+(t.val-D.ι r.val)+(D.ι r.val+D.ι r.val) := by abel
      _ = _ := by rw [h,sub_add_cancel]
  have hf := congrArg D.tr hs
  rw [map_add,map_add,map_add,map_add,w.property,t.property,P.tr_mark,
    Pencil.tr_base,Pencil.tr_base,add_zero,eq_comm,add_eq_left] at hf
  exact (W.four_ne r (by rw [show (4:ℕ) = 2+2 by decide,add_nsmul,two_nsmul]; exact hf)).elim

theorem tangent_entry {Z : Type*} [CommRing Z] [Fintype K] (hK : Fintype.card K = q^2)
    (M : Matrix (I × I) (Option K) Z)
    (interior : ∀ a x, x ∉ Set.range (D.z true) →
      M a x = if (form P U r a).eval x (frob q x) = 0 then 1 else 0)
    (x : Option K) (hx : x ∉ Set.range (D.z true)) (t : Trace D) :
    M (P.k t,P.k (P.shift t)) x = if x = D.label true (t.val-D.ι r.val) then 1 else 0 := by
  rw [interior _ _ hx]
  simp only [S.tangent_point P r hK t x]

end BinarySecant.Tangent.Section
