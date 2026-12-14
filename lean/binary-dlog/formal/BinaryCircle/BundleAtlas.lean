import BinaryCircle.IncidencePlan
import BinaryCircle.LatticeIncidence
import BinaryCircle.MapTruncate
import BinaryCircle.OddSupport

/-!
# The incidence certificate on unrestricted geometric classes

The even classes are the actual flagged objects, so the two profiles
are read by forgetting the flag before and after reversal. The odd
columns are chosen from the stable and transverse affine labels. All
sets of bundle classes may be infinite. The proof constructs the two
finite restrictions and the integer chain counts.
-/

noncomputable section

namespace BinaryCircle

open BinaryHermite BinaryHermite.Square BinaryHermite.OddHecke

variable {q n a d : ℕ} {T Γ I K : Type*} {k : Type}
  [AddCommGroup T] [AddCommGroup Γ] [Fintype T] [Fintype Γ]
  [DecidableEq T] [DecidableEq Γ]
  [Field K] [Fintype K] [DecidableEq K] [Field k] [Fintype k]

/-- The two chart models are the particular ones chosen for row
evaluation. Frame representatives are needed only for the geometric
incidences, independently of the modulus used in the comparison. -/
structure BundleAtlas (q n : ℕ)
    (D : Data T Γ (Option K) (Fin (q+1)) (ZMod (remaining n q))) (ι : k →+* K)
    (charts : Bool → Plane.Covers Γ K)
    (V U O F G X Y : Type) [DecidableEq V] [DecidableEq U] [AddAction T U]
    [AddAction T O] [DecidableEq O] [Field F] [Group G] [MulAction G X] [MulAction G Y]
    where
  flags : FlagAtlas q D.σ D.A V U F
  M : Modifications q T (Option K) U O
  distinct : M.Distinct
  det : ∀ e, flags.shape.det (flags.src e) = D.ι (M.detEven e)
  flip_det : ∀ e, M.detEven (flags.flip e) = M.detEven e
  twist : ∀ t e z, flags.shape.m (flags.src (t +ᵥ e)) (z+D.ι t) =
    flags.shape.m (flags.src e) z
  flip_twist : ∀ (t : T) e, flags.flip (t +ᵥ e) = t +ᵥ flags.flip e
  rows : ∀ j a e, M.detEven e + a = D.b j →
    M.DirectionRow D ι (fun u => flags.shape.m (flags.src u))
      (fun u => flags.shape.m (flags.src (flags.flip u))) (charts j) j a e
  lower : T → Twist.Seen T M.support → Fin (q+1) → U
  rational : ∀ t y, flags.Rational (lower t y)
  frames : RationalFrames q G X Y M.support id M.upper lower
  order : ∀ e, flags.stabilizer e = frames.evenOrder e
  patches : frames.Patches

variable {V U O F G X Y : Type} [DecidableEq V] [DecidableEq U] [AddAction T U]
  [AddAction T O] [DecidableEq O] [Field F] [Group G] [MulAction G X] [MulAction G Y]
  {ι : k →+* K} {charts : Bool → Plane.Covers Γ K} [CharP K 2]

namespace BundleAtlas

variable {D : Data T Γ (Option K) (Fin (q+1)) (ZMod (remaining n q))}
  (H : BundleAtlas q n D ι charts V U O F G X Y)

/-- The common twist applied before or after the flag transfer gives
the same second dimension profile. -/
def toMapData (P : Square n a q d) (base : Fintype.card k=q) (extension : Fintype.card K=q^2)
    (rep : ∀ c : T, ∃ j : Bool, ∃ t : T, c + 2 • t = D.b j)
    (hf : D.FactorIndex) (hc : Plane.Computed q D charts) :
    MapData q n D ι V U U O H.M.Support F := by
  let m := fun e => H.flags.shape.m (H.flags.src e)
  let m' := fun e => m (H.flags.flip e)
  have ht' : ∀ t e z, m' (t +ᵥ e) (z+D.ι t) = m' e z := by
    intro t e z
    unfold m'
    rw [H.flip_twist]
    exact H.twist _ _ _
  have hplane : H.M.PlaneData D ι m m' :=
    Modifications.PlaneData.of_directions charts ⟨_,P.q_power⟩ base extension rep H.twist ht'
      hf hc H.rows
  refine MapData.of_frames H.flags H.M H.M.support H.M.supported id m m' hplane ?_
    H.lower H.rational H.frames H.order H.patches
  intro e
  exact ⟨H.det e,(H.det _).trans (congrArg D.ι (H.flip_det e)),rfl,rfl⟩

end BundleAtlas

namespace Plan.MapWitness

open BinaryHecke

variable {E L : Type*} [AddCommGroup E] [Field L] {D : Elliptic.Data q d E L}
  {B : Plan n D T Γ (Option K) (Fin (q+1))} [IsAlgClosed F] [CharP F 2]

/-- The point-group inputs are all available for the geometric plan. -/
theorem of_bundles (P : Square n a q d)
    (base : Fintype.card k=q) (extension : Fintype.card K=q^2)
    (rep : ∀ c : T, ∃ j : Bool, ∃ t : T, c + 2 • t = B.data.b j)
    (hf : B.data.FactorIndex) (hc : Plane.Computed q B.data charts)
    (H : BundleAtlas q n B.data ι charts V U O F G X Y) :
    B.MapWitness := by
  let : Finite H.M.Support := H.M.support_finite H.distinct
  exact of_all (H.toMapData P base extension rep hf hc)

end Plan.MapWitness
end BinaryCircle

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryHermite

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
  [CharP k 2] [CharP J 2] [CharP L 2]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra K L] [Algebra J L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [Fintype J] [DecidableEq k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {A C : k} {q d a n : ℕ} {D : Elliptic.Data q d (Point K A C) K}
  (S : Extension L D n) (P : Square n a q d)
  (base : k ≃ Fin q) (enc : J ≃ Fin (q^2)) (ι : J →+* K)
  (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z) (hc : C ≠ 0)
  {V U O G X Y : Type} [DecidableEq V] [DecidableEq U] [AddAction S.Twist U]
  [AddAction S.Twist O] [DecidableEq O] [Group G] [MulAction G X] [MulAction G Y]
  [Fintype S.Twist] [Fintype S.Quadratic] [IsAlgClosed L]

/-- For the concrete finite algorithm the indexing and point-group
hypotheses of the bundle comparison are automatic. -/
theorem geometric_maps
    (H : BundleAtlas q n (S.geometricPlan P base enc ι hι hc).data (algebraMap k J)
      (S.geometricCharts P base enc ι hι hc) V U O L G X Y) :
    (S.geometricPlan P base enc ι hι hc).MapWitness :=
  Plan.MapWitness.of_bundles P
    ((Fintype.card_congr base).trans (Fintype.card_fin _))
    ((Fintype.card_congr enc).trans (Fintype.card_fin _))
    (S.geometric_representatives P base enc ι hι hc)
    (S.geometric_factors P base enc ι hι hc)
    (S.geometric_computed P base enc ι hι hc) H

end BinaryCircle.Nu.Extension
