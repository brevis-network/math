import BinaryCircle.ChoicePlan
import BinaryCircle.CoverGeometry
import BinaryCircle.CoverOnto

/-!
# Geometric covers from the finite plan

The selected centers and halves are transported to the geometric point
group. The cover equations identify the label fibers; the additive
correspondence handles the degree-two divisor sums. Section and incidence
certificates then transfer to the finite labels.
-/

namespace BinaryCircle.ChoicePlan.Tracks

open BinaryHecke BinaryHecke.Model BinaryHermite Weight

variable {k J L X I : Type} {T Γ : Type*} [AddCommGroup T] [AddCommGroup Γ]
    [Field k] [Field J] [Field L] [Algebra k J] [Algebra k L] [Algebra J L]
    [IsScalarTower k J L] [Fintype k] [DecidableEq J] [DecidableEq L]
    {A C : k} {q d n a : ℕ} {D₀ : Elliptic.Data q d (Point J A C) J}
    {B : ChoicePlan D₀ T Γ X I} {S : Nu.Extension L D₀ n} (e : B.Tracks S)
    [DecidableEq T] (P : Square n a q d)

def center (j : Bool) : S.Quadratic := e.β (B.center j)

theorem branch_eq (j : Bool) :
    branch (e.geometric P).data S.Quadratic.subtype (e.center j) j =
      (e.β (B.axis j)).val := by
  change (Nu.inclT _ (e.α (B.representative j)) + Nu.mark S.R.Z -
    2 • e.β (B.center j)).val = _
  rw [PointChoices.axis, map_sub, map_add, map_nsmul, e.mark, e.incl]

theorem pair_sum
    (hp : ∀ t i, (B.pair t i).1 + (B.pair t i).2 = B.geometry.ι t) :
    ∀ t i, ((e.geometric P).data.pair t i).1 + ((e.geometric P).data.pair t i).2 =
      (e.geometric P).data.ι t := by
  intro t i
  change e.β (B.pair (e.α.symm t) i).1 + e.β (B.pair (e.α.symm t) i).2 = Nu.inclT _ t
  rw [← map_add, hp, e.incl, e.α.apply_symm_apply]

theorem valid [NeZero d]
    (D : DoubleCover (e.geometric P).data S.Quadratic.subtype S.R.Z.π' L q)
    (hi : Function.Injective D.label)
    (hp : ∀ t i, (B.pair t i).1 + (B.pair t i).2 = B.geometry.ι t) :
    (e.geometric P).data.Valid q P.residueUnit := by
  refine S.plan_valid _ _ _ _ _ _ _ _ _ P.residueUnit_period P.residueUnit_square ?_ ?_
  · exact D.labels Subtype.val_injective hi
  · exact e.pair_sum P hp

variable [CharP L 2]

theorem representatives (ht : ∀ t, t ∈ B.scalar) :
    ∀ c : S.Twist, ∃ j : Bool, ∃ t : S.Twist, c + 2 • t = (e.geometric P).data.b j := by
  intro c
  obtain ⟨j, t, h⟩ := e.toAlignment.representatives ht (e.α.symm c)
  refine ⟨j, e.α t, ?_⟩
  have hh := congrArg e.α h
  rw [map_add, e.α.apply_symm_apply, map_nsmul] at hh
  exact hh

variable [CharP k 2] [IsAlgClosed L] (hg : ∀ z, z ∈ B.quadratic)

include hg in
theorem trace_center (j : Bool) :
    (e.geometric P).data.tr (e.center j) = (e.geometric P).data.b j := by
  change Nu.tr _ (e.β (B.center j)) = e.α (B.representative j)
  rw [← e.toAlignment.trace, e.toAlignment.trace_center hg]

variable [DecidableEq Γ]

def half (j : Bool) : Point L A S.R.C₁ := (e.β (B.half j)).val

include hg in
theorem twice_half (j : Bool) :
    2 • e.half j = branch (e.geometric P).data S.Quadratic.subtype (e.center j) j := by
  rw [e.branch_eq, ← e.toAlignment.half_spec hg, map_nsmul]
  rfl

include hg in
theorem half_fixed (j : Bool) : π L A S.R.C₁ (2 • e.half j) = 2 • e.half j := by
  have h := e.toAlignment.axis_fixed hg j
  rw [← e.toAlignment.half_spec hg, map_nsmul] at h
  exact h

/-- Geometric expression at a finite quadratic point. -/
noncomputable def projection (j : Bool) (z : Γ) : Option L :=
  Plane.cover (Plane.coverMatrix (e.half j) S.R.ne) (e.half j) (e.β (z-B.center j)).val

/-- Use the finite choices for the cover rather than a separate
existential choice of centers or geometric halves. -/
noncomputable def cover (hg : ∀ z, z ∈ B.quadratic) (hk : Fintype.card k = q)
    (label : X → Option L) (infinity : X) (hinf : label infinity = none)
    (hl : ∀ j z, e.projection j z = label (B.label j z)) :
    DoubleCover (e.geometric P).data S.Quadratic.subtype S.R.Z.π' L q := by
  refine DoubleCover.of_halves _ _ _ _ S.R.ne e.center (e.trace_center P hg)
    label infinity hinf (fun j => Plane.coverMatrix (e.half j) S.R.ne) e.half
    (e.twice_half P hg) ?_ ?_
  · intro j z
    obtain ⟨t, rfl⟩ := e.β.surjective z
    change Plane.cover _ _ (e.β t - e.β (B.center j)).val =
      label (B.label j (e.β.symm (e.β t)))
    rw [e.β.symm_apply_apply, ← map_sub]
    exact hl j t
  · intro j U
    have hf := (Plane.coverMatrix_spec (e.half j) S.R.ne (e.half_fixed hg j)).2 U
    rw [hk] at hf
    change Plane.cover _ _ (S.R.Z.π' U) = _
    exact (congrArg (Plane.cover (Plane.coverMatrix (e.half j) S.R.ne) (e.half j))
      (congrArg (fun f => f U) (congrArg DFunLike.coe S.R.target_frob))).trans hf

variable [Fintype X] [Fintype S.Twist] [Fintype S.Quadratic] [DecidableEq S.Quadratic]

omit [DecidableEq Γ] [CharP k 2] [IsAlgClosed L] in
/-- Use precisely the geometric interface of the extended finite model. -/
theorem geometryInput (hk : Fintype.card k = q)
    (hv : (e.geometric P).data.Valid q P.residueUnit)
    (hs : (e.geometric P).Sections P.residueUnit)
    (hi : (e.geometric P).Incidence P) :
    Nonempty ((e.geometric P).GeometryInput P) := by
  exact S.geometryInput _ _ _ _ _ _ _ _ _ hk P hv hs hi

omit [Fintype X] [Fintype S.Twist] [Fintype S.Quadratic] [DecidableEq S.Quadratic] in
/-- Compatibility of the computed labels with the chosen double cover
is enough to check the fiber condition and hence the full validity
predicate. -/
theorem cover_valid (hg : ∀ z, z ∈ B.quadratic) (hk : Fintype.card k = q)
    (label : X → Option L) (hi : Function.Injective label)
    (infinity : X) (hinf : label infinity = none)
    (hl : ∀ j z, e.projection j z = label (B.label j z))
    (hp : ∀ t i, (B.pair t i).1 + (B.pair t i).2 = B.geometry.ι t) :
    (e.geometric P).data.Valid q P.residueUnit := by
  let : NeZero d := ⟨P.N_pos.ne'⟩
  exact e.valid P (e.cover P hg hk label infinity hinf hl) hi hp

omit [CharP k 2] [IsAlgClosed L] in
/-- The computed plan inherits the two geometric conclusions. All
nontrivial geometric work can be omitted at retained modulus one. -/
theorem relations_of (hk : Fintype.card k = q)
    (hv : 1 < Square.remaining n q → (e.geometric P).data.Valid q P.residueUnit)
    (hs : 1 < Square.remaining n q → (e.geometric P).Sections P.residueUnit)
    (hi : 1 < Square.remaining n q → (e.geometric P).Incidence P) :
    (B.plan P).Relations := by
  let : NeZero d := ⟨P.N_pos.ne'⟩
  apply e.relations P
  exact Plan.relations (s:=P) fun hL => e.geometryInput P hk (hv hL) (hs hL) (hi hL)

end BinaryCircle.ChoicePlan.Tracks
