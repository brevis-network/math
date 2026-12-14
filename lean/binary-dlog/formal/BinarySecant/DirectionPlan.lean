import BinarySecant.DirectionCharts
import BinarySecant.DirectionCurve
import BinaryCircle.GeometricSection

/-!
# Application to the actual lifted row system

In the coordinates of rowCover, write ω for the centre and H for
the point used to translate the horizontal map. For any half V of
the marked point, Z = ω + H − V is a half of the rational pencil
sum. This one choice of Z puts all three pencils into compatible
translated horizontal charts.
-/

noncomputable section

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryHermite Weight Plane BinarySecant

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
    [CharP k 2] [CharP J 2] [CharP L 2]
    [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
    [IsScalarTower k K L] [IsScalarTower k J L]
    [Fintype k] [Fintype J] [DecidableEq k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A C : k} {q d a n : ℕ} {D : Elliptic.Data q d (Point K A C) K}
    (S : Extension L D n) (P : Square n a q d)
    (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
    (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)
    [IsAlgClosed L]

abbrev SecantDirection := Direction (S.geometricPlan P base enc ι hι hc).data
    k (Point L A S.R.C₁) L S.Quadratic.subtype (-S.R.Z.π')

def secantHalf (V : Point L A S.R.C₁) : Point L A S.R.C₁ :=
  ((S.rowCover P base enc ι hι hc).center true).val +
    S.rowHalf P base enc ι hι hc true - V

abbrev secantMatrix := coverMatrix (S.rowHalf P base enc ι hι hc true) S.R.ne

omit [IsAlgClosed L] in
theorem secant_comm (t : S.Quadratic) :
    S.Quadratic.subtype ((S.geometricPlan P base enc ι hι hc).data.σ t)
      = -S.R.Z.π' (S.Quadratic.subtype t) := rfl

variable {V : Point L A S.R.C₁}

theorem secantHalf_twice (hV : 2 • V = (Nu.mark S.R.Z).val) :
    let D' := (S.geometricPlan P base enc ι hι hc).data
    2 • S.secantHalf P base enc ι hι hc V = S.Quadratic.subtype (D'.ι (D'.b true)) := by
  let D' := (S.geometricPlan P base enc ι hι hc).data
  have he : (Nu.mark S.R.Z).val = S.Quadratic.subtype D'.A := rfl
  dsimp only
  rw [secantHalf,smul_sub,smul_add,S.rowHalf_twice,branch,map_sub,map_add,map_nsmul,hV,he]
  change 2 • S.Quadratic.subtype ((S.rowCover P base enc ι hι hc).center true) +
      (S.Quadratic.subtype (D'.ι (D'.b true)) + S.Quadratic.subtype D'.A -
      2 • S.Quadratic.subtype ((S.rowCover P base enc ι hι hc).center true)) -
      S.Quadratic.subtype D'.A = _
  abel

theorem secant_left (W : S.SecantDirection P base enc ι hι hc) (V : Point L A S.R.C₁) :
    (W.chart (S.rowCover P base enc ι hι hc)).u =
      Plane.cover (S.secantMatrix P base enc ι hι hc) (S.secantHalf P base enc ι hι hc V + V) := by
  funext t
  change (S.rowCover P base enc ι hι hc).proj true
    (t-((S.rowCover P base enc ι hι hc).center true).val) = _
  rw [S.rowCover_proj, secantHalf,sub_add_cancel,secantMatrix,Plane.cover,Plane.cover,sub_add_eq_sub_sub]

theorem secant_right (W : S.SecantDirection P base enc ι hι hc)
    (hV : 2 • V = (Nu.mark S.R.Z).val) :
    (W.chart (S.rowCover P base enc ι hι hc)).v =
      Plane.cover (S.secantMatrix P base enc ι hι hc) (S.secantHalf P base enc ι hι hc V - V) := by
  funext t
  change (S.rowCover P base enc ι hι hc).proj true
    (t-((S.rowCover P base enc ι hι hc).center true).val+(Nu.mark S.R.Z).val) = _
  rw [S.rowCover_proj,secantHalf,← hV,secantMatrix,Plane.cover,Plane.cover]
  have he (u v : Point L A S.R.C₁) : t-u+2 • V-v = t-(u+v-V-V) := by abel
  rw [he]

theorem secant_grid (W : S.SecantDirection P base enc ι hι hc) :
    let B := S.rowCover P base enc ι hι hc
    let D' := (S.geometricPlan P base enc ι hι hc).data
    (W.small B Subtype.val_injective).Grid D' q (algebraMap J L) (algebraMap k L) W.e :=
  W.small_grid _ Subtype.val_injective (S.secant_comm P base enc ι hι hc)
    (algebraMap J L) (S.rowCover_label P base enc ι hι hc)

/-- The half of the marked point may be shared with other frame choices. -/
theorem secantDirection_at (hp : Pencil (S.geometricPlan P base enc ι hι hc).data)
    (hV : 2 • V = (Nu.mark S.R.Z).val) :
    let B := S.rowCover P base enc ι hι hc
    let Z := S.secantHalf P base enc ι hι hc V
    let M := S.secantMatrix P base enc ι hι hc
    ∃ (W : S.SecantDirection P base enc ι hι hc) (N : Mobius L),
      N.Quadratic q ∧ (W.chart B).u = cover M (Z+V) ∧
      (W.chart B).v = cover M (Z-V) ∧ (W.chart B).h = cover N Z := by
  let D' := (S.geometricPlan P base enc ι hι hc).data
  let Z := S.secantHalf P base enc ι hι hc V
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have hI : Fintype.card (Fin (q+1)) = Fintype.card k + 1 := by rw [Fintype.card_fin,hk]
  have hs (t : S.Quadratic) :
      S.Quadratic.subtype (D'.σ t) = -π L A S.R.C₁ (S.Quadratic.subtype t) := by
    rw [← S.R.target_frob]
    exact S.secant_comm P base enc ι hι hc t
  obtain ⟨N,W,hN,hw⟩ := Direction.realize_half (H:=Z) hp S.R.ne Subtype.val_injective
    hs hI (S.secantHalf_twice P base enc ι hι hc hV)
  let W' : S.SecantDirection P base enc ι hι hc :=
    ⟨W.ν, W.e, fun t => by
      rw [AddMonoidHom.neg_apply,S.R.target_frob]
      exact W.frob t, W.fiber, W.pair⟩
  rw [hk] at hN
  exact ⟨W',N,hN,S.secant_left P base enc ι hι hc W' V,
    S.secant_right P base enc ι hι hc W' hV,hw⟩

theorem secantDirection (hp : Pencil (S.geometricPlan P base enc ι hι hc).data) :
    let B := S.rowCover P base enc ι hι hc
    let M := S.secantMatrix P base enc ι hι hc
    ∃ (V : Point L A S.R.C₁) (W : S.SecantDirection P base enc ι hι hc) (N : Mobius L),
      let Z := S.secantHalf P base enc ι hι hc V
      2 • V = (Nu.mark S.R.Z).val ∧ N.Quadratic q ∧
      (W.chart B).u = cover M (Z+V) ∧ (W.chart B).v = cover M (Z-V) ∧
      (W.chart B).h = cover N Z := by
  have hn : (Nu.mark S.R.Z).val ≠ 0 := by
    intro he
    apply Nu.mark_distinct S.R.Z
    apply Subtype.ext
    rw [AddSubgroup.coe_neg,he,neg_zero]
  obtain ⟨V,hV⟩ := half_point S.R.ne _ hn
  obtain ⟨W,N,hN,h₁,h₂,h₃⟩ := S.secantDirection_at P base enc ι hι hc hp hV
  exact ⟨V,W,N,hV,hN,h₁,h₂,h₃⟩

end BinaryCircle.Nu.Extension

