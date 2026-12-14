import BinaryCircle.GeometricPlan
import BinaryCircle.BoundaryWitness
import BinaryCircle.PlaneRelabel
import BinaryCircle.PairLabels

/-!
# The actual computed planes in the incidence witness

The finite chart at a determinant representative uses a half chosen
over the quadratic field. Transporting its parameter by the alignment
with the geometric point group retains its three rows, even when the
first three entries have repetitions. Consequently the witness may
refer to the two geometric arrows and the individual directions only.
-/

noncomputable section

namespace BinaryCircle

open BinaryHecke BinaryHecke.Model BinaryHermite

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {A C : k} {q d a n : ℕ} {D : Elliptic.Data q d (Point K A C) K}

def Plane.Computed {T Γ R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
    [DecidableEq Γ] {J : Type*} [Field J] [DecidableEq J]
    (q : ℕ) (D' : Data T Γ (Option J) (Fin (q+1)) R) (U : Bool → Plane.Covers Γ J) : Prop :=
  ∀ j t i r,
    let p := D'.pair (D'.b j-t) i
    let p' := D'.pair (D'.b j+t) r
    D'.mult j t i r = ((U j).through p.1 p.2 p'.1).mult q

namespace ChoicePlan.Tracks

variable {T : Type*} [AddCommGroup T] [DecidableEq T] [CharP J 2]
  {S : Nu.Extension L D n}
  {B : ChoicePlan D T (Point J A S.R.C₁) (Option J) (Fin (q+1))}
  (e : B.Tracks S)

/-- The charts use the same quadratic-field coordinates as the finite
row calculation. Only the group indexing the Taylor jets is relabeled. -/
def incidenceCharts (j : Bool) : Plane.Covers S.Quadratic J :=
  (B.toPointChoices.charts S.R.ne j e.toAlignment.marked_distinct).relabel e.β.toEquiv

omit [Algebra J L] [IsScalarTower k J L] in
theorem computed (P : Square n a q d)
    (hp : B.pair = B.toPointChoices.divisor q)
    (hm : B.mult = B.toPointChoices.multiplicities S.R.ne q)
    (j : Bool) (t : S.Twist) (i r : Fin (q+1)) :
    let D' := (e.geometric P).data
    let p := D'.pair (D'.b j-t) i
    let p' := D'.pair (D'.b j+t) r
    D'.mult j t i r = ((e.incidenceCharts j).through p.1 p.2 p'.1).mult q := by
  change B.mult j (e.α.symm t) i r = ((e.incidenceCharts j).through
    (e.β (B.pair (e.α.symm (e.α (B.representative j)-t)) i).1)
    (e.β (B.pair (e.α.symm (e.α (B.representative j)-t)) i).2)
    (e.β (B.pair (e.α.symm (e.α (B.representative j)+t)) r).1)).mult q
  rw [hm,hp,map_sub,map_add,e.α.symm_apply_apply,
    B.toPointChoices.multiplicities_eq _ _ _ _ _ _ e.toAlignment.marked_distinct]
  let p := B.toPointChoices.divisor q (B.representative j - e.α.symm t) i
  let p' := B.toPointChoices.divisor q (B.representative j + e.α.symm t) r
  exact congrArg (fun h => h.mult q)
    ((B.toPointChoices.charts S.R.ne j e.toAlignment.marked_distinct).relabel_through
      e.β.toEquiv p.1 p.2 p'.1).symm

omit [Algebra J L] [IsScalarTower k J L] in
theorem computes (P : Square n a q d)
    (hp : B.pair = B.toPointChoices.divisor q)
    (hm : B.mult = B.toPointChoices.multiplicities S.R.ne q) :
    Plane.Computed q (e.geometric P).data e.incidenceCharts :=
  e.computed P hp hm

end ChoicePlan.Tracks

namespace Nu.Extension

variable [CharP k 2] [CharP J 2] [CharP L 2] [Fintype J] [DecidableEq k]
  (S : Extension L D n) (P : Square n a q d) (base : k ≃ Fin q)
  (enc : J ≃ Fin (q^2)) (ι : J →+* K)
  (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)

/-- Both chosen determinant classes cover the geometric twist group. -/
theorem geometric_representatives (c : S.Twist) :
    ∃ j t, c + 2 • t = (S.geometricPlan P base enc ι hι hc).data.b j := by
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  exact (S.frame P base enc ι hι hc).representatives P
    (NuImages.scalar_cover base enc ι D hc S.R.ne hk hJ) c

def geometricCharts : Bool → Plane.Covers S.Quadratic J :=
  ChoicePlan.Tracks.incidenceCharts (J:=J) (D:=D) (S:=S)
    (T:=Nu.T (π J A S.R.C₁))
    (B:=FinitePlan.rows base enc ι D hc S.R.ne
      ((Fintype.card_congr base).trans (Fintype.card_fin _))
      ((Fintype.card_congr enc).trans (Fintype.card_fin _)))
    (S.frame P base enc ι hι hc)

private def alignedRows :=
  FinitePlan.rows base enc ι D hc S.R.ne
    ((Fintype.card_congr base).trans (Fintype.card_fin _))
    ((Fintype.card_congr enc).trans (Fintype.card_fin _))

omit [Algebra J L] [IsScalarTower k J L] [CharP L 2] [DecidableEq k] in
private theorem aligned_pair :
    (S.alignedRows base enc ι hc).pair =
      (S.alignedRows base enc ι hc).toPointChoices.divisor q := by
  dsimp only [alignedRows,FinitePlan.rows,NuImages.withRows]

omit [Algebra J L] [IsScalarTower k J L] [CharP L 2] [DecidableEq k] in
private theorem aligned_mult :
    (S.alignedRows base enc ι hc).mult =
      (S.alignedRows base enc ι hc).toPointChoices.multiplicities S.R.ne q := by
  dsimp only [alignedRows,FinitePlan.rows,NuImages.withRows]

/-- The exact transported row is calculated from the transported jets. -/
theorem geometric_computed :
    Plane.Computed q (S.geometricPlan P base enc ι hι hc).data
      (S.geometricCharts P base enc ι hι hc) :=
  ChoicePlan.Tracks.computes (J:=J) (D:=D) (S:=S)
    (T:=Nu.T (π J A S.R.C₁))
    (B:=S.alignedRows base enc ι hc)
    (S.frame P base enc ι hι hc) P
    (S.aligned_pair base enc ι hc) (S.aligned_mult base enc ι hc)

/-- The two geometric factor pairs uniquely determine the required
ordered-list indices, up to the irrelevant exchange within each pair. -/
theorem geometric_factors [IsAlgClosed L] :
    (S.geometricPlan P base enc ι hι hc).data.FactorIndex := by
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have hJ := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  exact (S.frame P base enc ι hι hc).factors P hk
    (NuImages.scalar_cover base enc ι D hc S.R.ne hk hJ)
    (NuImages.quadratic_cover base enc ι D hc S.R.ne hk hJ)
    (S.aligned_pair base enc ι hc)

variable {W O : Type} [AddAction S.Twist W] [AddAction S.Twist O]
  (M : Modifications q S.Twist (Option J) W O) (m m' : W → S.Quadratic → ℕ)

/-- Use the two actual choices of representative, cover, and plane.
Only the degree-zero twist law and the pointwise modification data
are still required to construct the plane field of the map witness. -/
theorem geometric_plane [IsAlgClosed L]
    (twist : ∀ t x y, m (t +ᵥ x) (y+inclT S.R.Z.π' t) = m x y)
    (twist' : ∀ t x y, m' (t +ᵥ x) (y+inclT S.R.Z.π' t) = m' x y)
    (rows : ∀ j t x, M.detEven x + t = (S.geometricPlan P base enc ι hι hc).data.b j →
      M.DirectionRow (S.geometricPlan P base enc ι hι hc).data (algebraMap k J)
        m m' ((S.geometricCharts P base enc ι hι hc) j) j t x) :
    M.PlaneData (S.geometricPlan P base enc ι hι hc).data (algebraMap k J) m m' :=
  Modifications.PlaneData.of_directions
    (S.geometricCharts P base enc ι hι hc) ⟨_,P.q_power⟩
    ((Fintype.card_congr base).trans (Fintype.card_fin _))
    ((Fintype.card_congr enc).trans (Fintype.card_fin _))
    (S.geometric_representatives P base enc ι hι hc) twist twist'
    (S.geometric_factors P base enc ι hι hc)
    (S.geometric_computed P base enc ι hι hc) rows

end Nu.Extension
end BinaryCircle
