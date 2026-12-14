import BinarySecant.ChartGrid
import BinarySecant.TangentBasic
import BinarySecant.PlaneRow
import BinarySecant.DualUnique
import BinaryCircle.PlaneBaseChange

/-!
# Agreement with the finite cofactor planes

A pair is enumerated before translation. The order returned by the pair
search can be either order. The secant comparison uses the resulting
projective coordinates, so this ambiguity has no effect. The theorem
also permits an arbitrary nonzero factor relating the geometric point
matrix to its rational representative.
-/

namespace BinarySecant.Dual.Chart.Grid

open BinaryCircle Plane

variable {T Γ I R k K L : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
    [Field k] [Field K] [Field L] {D : Data T Γ (Option K) I R} {q : ℕ}
    {C : Chart Γ L} {ρ : K →+* L} {ι : k →+* L} {e : I ≃ Option k}

variable (B : Grid D q C ρ ι e)

include B in
theorem shifted (P : Pencil D) (r : T) (i : I) :
    let p := Tangent.pair P r i
    C.h (p.1+D.ι r) = (e i).map ι ∧ C.h (p.2+D.ι r) = (e i).map ι := by
  rcases P.τ_pair r i with h|h
  · simpa only [Tangent.pair,h,Pencil.translated,sub_add_cancel] using
      And.intro (B.he i) (B.right P i)
  · simpa only [Tangent.pair,h,Pencil.translated,Prod.fst_swap,Prod.snd_swap,
      sub_add_cancel] using And.intro (B.right P i) (B.he i)

variable [DecidableEq Γ] [DecidableEq K] [CharP L 2] {U : Covers Γ K}
  {F : M L →ₗ[L] M L}

include B in
/-- A point of the rational quadric is on the translated cofactor plane
exactly when the corresponding grid entry of its matrix vanishes. -/
theorem plane_zero (P : Pencil D) (W : Window (D.b true)) (S : Tangent.Section D q U)
    (r : Active T) (H : C.Presents (D.ι r.val) F) (hi : Function.Injective F)
    (x : Option K) (a : I × I) :
    (raw (F (point (x.map ρ) ((frob q x).map ρ)))).eval
      ((e a.1).map ι) ((e a.2).map ι) = 0 ↔
    (Tangent.form P U r a).eval x (frob q x) = 0 := by
  let p := Tangent.pair P r.val a.1
  let p' := Tangent.pair P (-r.val) a.2
  let A := Tangent.form P U r a
  have hr : (4:ℕ) • D.ι r.val ≠ 0 := by
    rw [← map_nsmul]
    exact fun h => W.four_ne r (D.inj (h.trans (map_zero _).symm))
  have hA : (A.map ρ).Nonzero := (A.map_nonzero ρ).mpr (Tangent.form_ne P U r a)
  have van (t : Γ) (ht : (t=p.1 ∨ t=p.2) ∨ (t=p'.1 ∨ t=p'.2)) :
      (A.map ρ).eval (C.u t) (C.v t) = 0 := by
    rw [B.hu,B.hv,Raw.map_eval,map_eq_zero_iff _ ρ.injective]
    exact (S.on_curve P r a t).mpr ht
  have l := B.shifted P r.val a.1
  have u := B.shifted P (-r.val) a.2
  dsimp only at l u
  rw [map_neg,← sub_eq_add_neg,← sub_eq_add_neg] at u
  have hm : (A.map ρ).eval (x.map ρ) ((frob q x).map ρ) = 0 ↔ A.eval x (frob q x) = 0 := by
    rw [Raw.map_eval,map_eq_zero_iff _ ρ.injective]
  refine Iff.trans ?_ hm
  exact PlaneRow.four H hi hr hA
    (P.pair_ne r.val (P.τ r.val a.1))
    (P.pair_ne (-r.val) (P.τ (-r.val) a.2)) l.1 l.2 u.1 u.2
    (van p.1 (.inl (.inl rfl))) (van p.2 (.inl (.inr rfl)))
    (van p'.1 (.inr (.inl rfl))) (van p'.2 (.inr (.inr rfl))) _ _

include B in
/-- Descend the vanishing statement to the ground field. -/
theorem ground_zero (P : Pencil D) (W : Window (D.b true)) (S : Tangent.Section D q U)
    (r : Active T) (H : C.Presents (D.ι r.val) F) (hi : Function.Injective F)
    (x : Option K) (M₀ : M k)
    (h : ∃ a : L, F (point (x.map ρ) ((frob q x).map ρ)) = a • ι.mapMatrix M₀)
    (a : I × I) :
    (raw M₀).eval (e a.1) (e a.2) = 0 ↔
    (Tangent.form P U r a).eval x (frob q x) = 0 := by
  obtain ⟨c,hc⟩ := h
  have hn : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hc
    exact point_ne _ _ (hi (hc.trans (map_zero F).symm))
  rw [← B.plane_zero P W S r H hi x a, hc,eval_scale,eval_map,
    mul_eq_zero,or_iff_right hn,map_eq_zero_iff ι ι.injective]

include B in
theorem ground_value [DecidableEq k] (Z : Type*) [Zero Z] [One Z]
    (P : Pencil D) (W : Window (D.b true)) (S : Tangent.Section D q U)
    (r : Active T) (H : C.Presents (D.ι r.val) F) (hi : Function.Injective F)
    (x : Option K) (M₀ : M k)
    (h : ∃ a : L, F (point (x.map ρ) ((frob q x).map ρ)) = a • ι.mapMatrix M₀)
    (a : I × I) :
    (if (Tangent.form P U r a).eval x (frob q x) = 0 then (1:Z) else 0) =
      if (raw M₀).eval (e a.1) (e a.2) = 0 then 1 else 0 := by
  simp only [B.ground_zero P W S r H hi x M₀ h a]

end BinarySecant.Dual.Chart.Grid
