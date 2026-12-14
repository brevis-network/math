import BinarySecant.Direction
import BinarySecant.ChartGrid
import BinaryCircle.CoverGeometry

/-!
# Three compatible geometric pencils and their restriction to the grid

The two outer directions are the translated degree-two cover of the
circle calculation. The middle direction is the normalized rational
pencil. All three preserve the finite labels under scalar extension.
-/

noncomputable section

namespace BinarySecant.Direction

open BinaryCircle BinaryCircle.Weight BinaryCircle.Plane BinarySecant.Dual

variable {T Γ X I R G k L : Type*}
  [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [AddCommGroup G] [Field k] [Field L] [Algebra k L] [Fintype k]
  {D : Data T Γ X I R} {ed : Γ →+ G} {φ : G →+ G} {q : ℕ}

theorem middle (W : Direction D k G L ed φ) (t w : G) :
    W.ν t = W.ν w ↔ t = w ∨ t+w = ed (D.ι (D.b true)) := by
  rw [W.fiber, eq_comm (a := w) (b := t), eq_sub_iff_add_eq, add_comm w]

variable (W : Direction D k G L ed (-φ)) (B : DoubleCover D ed φ L q)

/-- The three degree-two pencils in the common parameter t. -/
def chart : Chart G L where
  b := ed (D.ι (D.b true))
  A := ed D.A
  u t := B.proj true (t-ed (B.center true))
  v t := B.proj true (t-ed (B.center true)+ed D.A)
  h := W.ν
  plus t w := by
    rw [B.fiber_iff,sub_left_inj,eq_comm (a:=w) (b:=t),eq_sub_iff_add_eq,branch,
      map_sub, map_nsmul, map_add]
    have h : w-ed (B.center true)+(t-ed (B.center true)) =
        t+w-2 • ed (B.center true) := by abel
    rw [h,sub_left_inj]
  minus t w := by
    rw [B.fiber_iff,add_left_inj,sub_left_inj,eq_comm (a:=w) (b:=t),
      eq_sub_iff_add_eq,branch,map_sub,map_nsmul,map_add]
    have h : w-ed (B.center true)+ed D.A+(t-ed (B.center true)+ed D.A) =
        t+w+ed D.A+ed D.A-2 • ed (B.center true) := by abel
    rw [h,sub_left_inj,add_left_inj,eq_sub_iff_add_eq]
  middle := W.middle

/-- Restriction to the finite quadratic point group. -/
def small (hi : Function.Injective ed) : Chart Γ L where
  b := D.ι (D.b true)
  A := D.A
  u t := (W.chart B).u (ed t)
  v t := (W.chart B).v (ed t)
  h t := W.ν (ed t)
  plus t w := by
    rw [(W.chart B).plus]
    change ed t = ed w ∨ ed t + ed w = ed (D.ι (D.b true)) + ed D.A ↔ _
    rw [← map_add, ← map_add, hi.eq_iff, hi.eq_iff]
  minus t w := by
    rw [(W.chart B).minus]
    change ed t = ed w ∨ ed t + ed w = ed (D.ι (D.b true)) - ed D.A ↔ _
    rw [← map_add, ← map_sub, hi.eq_iff, hi.eq_iff]
  middle t w := by rw [W.middle, ← map_add, hi.eq_iff, hi.eq_iff]

theorem small_presents (hi : Function.Injective ed) {r : Γ} {F : M L →ₗ[L] M L}
    (h : (W.chart B).Presents (ed r) F) : (W.small B hi).Presents r F := by
  intro t
  simpa only [Chart.j, small, chart, map_add, map_sub] using h (ed t)

section Frobenius

variable (hs : ∀ t, ed (D.σ t) = -φ (ed t))

include hs in
theorem centre_twist : ed (D.ι (D.b true)) = ed (B.center true) - φ (ed (B.center true)) := by
  rw [← B.trace,D.tr_spec,map_add,hs,sub_eq_add_neg]

include hs in
theorem marked_fixed (P : Pencil D) : φ (ed D.A) = ed D.A := by
  have h := hs D.A
  rw [P.anti,map_neg,neg_inj] at h
  exact h.symm

include hs in
theorem chart_left_frob (P : Pencil D) (t : G) :
    (W.chart B).u ((-φ) t) = Plane.frob q ((W.chart B).v t) := by
  change B.proj true (-φ t-ed (B.center true)) =
    Plane.frob q (B.proj true (t-ed (B.center true)+ed D.A))
  rw [← B.frob,eq_comm,B.fiber_iff]
  right
  rw [branch, map_sub ed, map_add ed, map_nsmul,
    centre_twist B hs, map_add φ,map_sub φ,marked_fixed hs P]
  abel

include hs in
theorem chart_right_frob (t : G) :
    (W.chart B).v ((-φ) t) = Plane.frob q ((W.chart B).u t) := by
  change B.proj true (-φ t-ed (B.center true)+ed D.A) =
    Plane.frob q (B.proj true (t-ed (B.center true)))
  rw [← B.frob,eq_comm,B.fiber_iff]
  right
  rw [branch, map_sub ed, map_add ed, map_nsmul,centre_twist B hs,map_sub φ]
  abel

end Frobenius

section Grid

variable {K : Type*} [Field K] {D : Data T Γ (Option K) I R}
    (W : Direction D k G L ed (-φ)) (B : DoubleCover D ed φ L q)

theorem small_grid (hi : Function.Injective ed) (hs : ∀ t, ed (D.σ t) = -φ (ed t))
    (ρ : K →+* L) (hl : ∀ x, B.label x = x.map ρ) :
    (W.small B hi).Grid D q ρ (algebraMap k L) W.e := by
  refine ⟨rfl,rfl,?_,?_,fun i => (W.pair i).1⟩
  · intro t
    change B.proj true (ed t - ed (B.center true)) = _
    rw [← map_sub, B.at_label, hl]
  · intro t
    change (W.chart B).v (ed t) = _
    have hv : (-φ) (ed (D.σ t)) = ed t := (hs (D.σ t)).symm.trans (congrArg ed (D.invol t))
    rw [← hv, W.chart_right_frob B hs]
    change Plane.frob q (B.proj true (ed (D.σ t) - ed (B.center true))) = _
    rw [← map_sub, B.at_label, hl]
    exact Rank.lift_sigma ρ q _

end Grid
end BinarySecant.Direction

