import BinaryCircle.NuCompute
import BinaryCircle.NuSections
import BinaryCircle.Reindex
import BinaryCircle.Double

/-!
# Finite choices for the circle plan

Representatives, trace preimages, rational half-points and the character
are obtained from lists. An additive correspondence with the geometric
point groups transports the entire plan without evaluating the geometric
quotient map inside the matrix algorithm.
-/

namespace BinaryCircle

open BinaryHecke BinaryHecke.Model BinaryHermite
open BinaryHermite.Square (remaining)

variable {T Γ X I E F : Type*} [AddCommGroup T] [AddCommGroup Γ]
    [AddCommGroup E] [Field F] {q d n a : ℕ}

/-- Point data needed before constructing the two projective label maps. -/
structure PointChoices (T Γ : Type*) [AddCommGroup T] [AddCommGroup Γ] where
  geometry : Geometry T Γ
  marked : Γ
  images : List Γ
  scalar : List T
  quadratic : List Γ

namespace PointChoices

variable (B : PointChoices T Γ) [DecidableEq T]

def representative : Bool → T := Representatives.choose B.scalar

/-- A bounded preimage search, with zero as the default on invalid lists. -/
def preimage {Y Z : Type*} [Zero Y] [DecidableEq Z] (xs : List Y) (f : Y → Z) (z : Z) : Y :=
  (xs.find? fun x => decide (f x = z)).getD 0

theorem preimage_spec {Y Z : Type*} [Zero Y] [DecidableEq Z]
    (xs : List Y) (f : Y → Z) (z : Z) (cover : ∀ x, x ∈ xs) (hz : ∃ y, f y = z) :
    f (preimage xs f z) = z := by
  unfold preimage
  cases h : xs.find? fun x => decide (f x = z) with
  | none =>
    obtain ⟨y, hy⟩ := hz
    exact (List.find?_eq_none.mp h y (cover y) (decide_eq_true hy)).elim
  | some y =>
    have hv := List.find?_some h
    exact of_decide_eq_true hv

def center (j : Bool) : Γ := preimage B.quadratic B.geometry.tr (B.representative j)

def axis (j : Bool) : Γ :=
  B.geometry.ι (B.representative j) + B.marked - 2 • B.center j

def half [DecidableEq Γ] (j : Bool) : Γ :=
  preimage B.quadratic (fun z => 2 • z) (B.axis j)

theorem center_spec (cover : ∀ z, z ∈ B.quadratic) (hs : Function.Surjective B.geometry.tr)
    (j : Bool) : B.geometry.tr (B.center j) = B.representative j :=
  preimage_spec _ _ _ cover (hs _)

theorem axis_anti (cover : ∀ z, z ∈ B.quadratic) (hs : Function.Surjective B.geometry.tr)
    (ha : B.geometry.σ B.marked = -B.marked) (j : Bool) :
    B.geometry.σ (B.axis j) = -B.axis j := by
  rw [axis, ← B.center_spec cover hs, B.geometry.tr_spec, map_sub, map_add, map_add,
    B.geometry.invol, ha, map_nsmul]
  simp only [two_nsmul]
  abel

theorem representative_cover [Finite T] (ht : Representatives.Thin T)
    (cover : ∀ t, t ∈ B.scalar) :
    ∀ c : T, ∃ j : Bool, ∃ t : T, c + 2 • t = B.representative j :=
  Representatives.covers ht cover

end PointChoices

/-- The remaining finite data for a plan. The label map may be built
from the two centers and half-points selected by the point data. -/
structure ChoicePlan (D : Elliptic.Data q d E F) (T Γ X I : Type*)
    [AddCommGroup T] [AddCommGroup Γ] extends PointChoices T Γ where
  map : D.twist → T
  label : Bool → Γ → X
  pair : T → I → Γ × Γ
  mult : Bool → T → I → I → X → ℕ
  projective : List X
  indices : List I

namespace ChoicePlan

variable {D : Elliptic.Data q d E F} (B : ChoicePlan D T Γ X I)
    [DecidableEq T] [DecidableEq Γ]

/-- Finite assembly using the reduced parameter and the image search. -/
def plan (P : Square n a q d) : Plan n D T Γ X I where
  data := NuCompute.assemble d B.geometry id B.images B.marked P.residueUnit
    B.representative B.label B.pair B.mult
  map := B.map
  scalar := B.scalar
  quadratic := B.quadratic
  projective := B.projective
  pair := B.indices

theorem covers (P : Square n a q d) (ht : ∀ t, t ∈ B.scalar)
    (hg : ∀ z, z ∈ B.quadratic) (hx : ∀ x, x ∈ B.projective)
    (hi : ∀ i, i ∈ B.indices) : (B.plan P).Covers :=
  ⟨ht,hg,hx,hi⟩

end ChoicePlan

section Compare

variable {k J L : Type} [Field k] [Field J] [Field L]
  [Algebra k J] [Algebra k L] [Algebra J L] [IsScalarTower k J L]
  [Fintype k] [DecidableEq J] [DecidableEq L] {A C : k}
  {D₀ : Elliptic.Data q d (Point J A C) J}

namespace PointChoices

/-- The finite model agrees with the geometric subgroups on inclusion,
the involution, the distinguished point and the rational image. -/
structure Alignment (B : PointChoices T Γ) (S : Nu.Extension L D₀ n) where
  α : T ≃+ S.Twist
  β : Γ ≃+ S.Quadratic
  incl : ∀ t, β (B.geometry.ι t) = Nu.inclT S.R.Z.π' (α t)
  sigma : ∀ z, β (B.geometry.σ z) = Nu.sigma S.R.Z.π' (β z)
  mark : β B.marked = Nu.mark S.R.Z
  image : ∀ z, z ∈ B.images ↔ (β z).val ∈ Nu.K₀ S.R.Z

namespace Alignment

variable {B : PointChoices T Γ} {S : Nu.Extension L D₀ n} (e : Alignment B S)

theorem trace (z : Γ) :
    e.α (B.geometry.tr z) = Nu.tr S.R.Z.π' (e.β z) := by
  apply (Nu.geometry S.R.Z.π').inj
  change Nu.inclT _ (e.α (B.geometry.tr z)) = _
  rw [← e.incl, B.geometry.tr_spec, map_add, e.sigma]
  exact ((Nu.geometry S.R.Z.π').tr_spec (e.β z)).symm

include e in
theorem marked_anti : B.geometry.σ B.marked = -B.marked := by
  apply e.β.injective
  rw [e.sigma, map_neg, e.mark, Nu.mark_anti]

theorem character [NeZero d] [DecidableEq Γ] {R : Type*} [CommRing R]
    (u : Rˣ) (z : Γ) :
    NuCompute.character d B.images B.marked (z-B.geometry.σ z) u =
      Nu.χ S.R.Z S.onto u (e.β z) := by
  have hy (V : S.Quadratic) :
      e.β.symm.toAddMonoidHom V ∈ B.images ↔ V.val ∈ Nu.K₀ S.R.Z := by
    change e.β.symm V ∈ B.images ↔ _
    rw [e.image, e.β.apply_symm_apply]
  have h := NuCompute.j_eq S.R.Z S.onto e.β.symm.toAddMonoidHom hy (e.β z)
  change NuCompute.classIndex d B.images (e.β.symm (Nu.mark S.R.Z))
    (e.β.symm (e.β z-Nu.sigma S.R.Z.π' (e.β z))) = _ at h
  rw [← e.mark, ← e.sigma, ← map_sub, e.β.symm_apply_apply, e.β.symm_apply_apply] at h
  rw [NuCompute.character, h]
  rfl

variable [CharP k 2] [CharP L 2] [IsAlgClosed L]

include e in
theorem trace_onto : Function.Surjective B.geometry.tr := by
  intro t
  obtain ⟨z, hz⟩ := S.trace_onto (e.α t)
  obtain ⟨w, rfl⟩ := e.β.surjective z
  exact ⟨w, e.α.injective ((e.trace w).trans hz)⟩

variable [DecidableEq T]

include e in
omit [CharP k 2] [IsAlgClosed L] in
theorem representatives (cover : ∀ t, t ∈ B.scalar) :
    ∀ c : T, ∃ j : Bool, ∃ t : T, c + 2 • t = B.representative j := by
  let : Finite S.Twist := S.finite_twist
  let : Finite T := Finite.of_injective e.α e.α.injective
  let f := S.Twist.subtype.comp e.α.toAddMonoidHom
  exact B.representative_cover (Representatives.thin_of_embedding f
    (Subtype.val_injective.comp e.α.injective)) cover

include e in
theorem trace_center (cover : ∀ z, z ∈ B.quadratic) (j : Bool) :
    B.geometry.tr (B.center j) = B.representative j := B.center_spec cover e.trace_onto j

theorem axis_fixed (cover : ∀ z, z ∈ B.quadratic) (j : Bool) :
    π L A S.R.C₁ (e.β (B.axis j)).val = (e.β (B.axis j)).val := by
  have h := congrArg e.β (B.axis_anti cover e.trace_onto e.marked_anti j)
  rw [e.sigma, map_neg] at h
  have hv := congrArg Subtype.val h
  rw [Nu.sigma_val, AddSubgroup.coe_neg, neg_inj] at hv
  rw [← S.R.target_frob]
  exact hv

include e in
theorem half_spec [DecidableEq Γ] (cover : ∀ z, z ∈ B.quadratic) (j : Bool) :
    2 • B.half j = B.axis j := by
  apply preimage_spec _ _ _ cover
  obtain ⟨H, _, he, hq, _⟩ := Plane.exists_cover S.R.ne _ (e.axis_fixed cover j)
  have hmem : H ∈ S.Quadratic := by
    apply (Nu.mem_Gamma _ _).mpr
    rw [S.R.target_frob]
    exact hq
  obtain ⟨z, hz⟩ := e.β.surjective ⟨H, hmem⟩
  refine ⟨z, e.β.injective ?_⟩
  rw [map_nsmul, hz]
  exact Subtype.ext he

end Alignment
end PointChoices

namespace ChoicePlan

variable {X₀ I₀ : Type} {B : ChoicePlan D₀ T Γ X₀ I₀} {S : Nu.Extension L D₀ n}

/-- The map on source points is compatible with the same relabeling. -/
structure Tracks (B : ChoicePlan D₀ T Γ X₀ I₀) (S : Nu.Extension L D₀ n)
    extends PointChoices.Alignment B.toPointChoices S where
  map : ⇑S.ψ = α ∘ B.map

namespace Tracks

variable (e : B.Tracks S) [DecidableEq T]

/-- Apply the same enumerated projective and divisor labels on the
geometric side. This plan is only used in proofs. -/
noncomputable def geometric (P : Square n a q d) : Plan n D₀ S.Twist S.Quadratic X₀ I₀ :=
  S.plan P.residueUnit (fun j => e.α (B.representative j))
    (fun j z => B.label j (e.β.symm z))
    (fun t i => (e.β (B.pair (e.α.symm t) i).1, e.β (B.pair (e.α.symm t) i).2))
    (fun j t => B.mult j (e.α.symm t))
    (B.scalar.map e.α) (B.quadratic.map e.β) B.projective B.indices

variable [DecidableEq Γ] [NeZero d]

/-- The computed row system is the geometric one with both additive
point groups relabeled. The auxiliary labels and their order are fixed. -/
noncomputable def reindex (P : Square n a q d) :
    Reindex (B.plan P).data (e.geometric P).data where
  scalar := e.α
  quadratic := e.β
  line := Equiv.refl X₀
  pair _ := Equiv.refl I₀
  representative _ := rfl
  trace := e.toAlignment.trace
  character := e.toAlignment.character P.residueUnit
  partner j z := by
    change e.β (B.geometry.ι (B.representative j) + B.marked - z) =
      Nu.inclT _ (e.α (B.representative j)) + Nu.mark S.R.Z - e.β z
    rw [map_sub, map_add, e.incl, e.mark]
  label j z := by
    change B.label j z = B.label j (e.β.symm (e.β z))
    rw [e.β.symm_apply_apply]
  divisor t i := by
    left
    change _ = (e.β (B.pair (e.α.symm (e.α t)) i).1, e.β (B.pair (e.α.symm (e.α t)) i).2)
    rw [e.α.symm_apply_apply]
    rfl
  mult j t i h x := by
    change B.mult j t i h x = B.mult j (e.α.symm (e.α t)) i h x
    rw [e.α.symm_apply_apply]

theorem relations [Fintype X₀] (P : Square n a q d)
    (h : (e.geometric P).Relations) : (B.plan P).Relations :=
  h.reindex (e.reindex P) e.map

end Tracks
end ChoicePlan

end Compare
end BinaryCircle
