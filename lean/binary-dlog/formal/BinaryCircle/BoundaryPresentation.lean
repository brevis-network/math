import BinaryCircle.BoundaryDet
import BinaryCircle.PlaneJets
import BinaryCircle.PairLabels

/-!
# Constructing a general row from the two geometric arrows

The coefficient plane is recovered from three jet rows. At the rational
subline labels the evaluation maps provide the composite test. At the
modification parameters, singularity is identified with the image of a
rank-one matrix. The kernel of that matrix is transverse to the flag.
These hypotheses do not prescribe the multiplicities of the computed
circle or any count of the stable and unstable targets.
-/

noncomputable section

namespace BinaryCircle

namespace Boundary.Frame

open PlaneSection _root_.Matrix

variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v w : K × K}
    {B : Frame ι v w}

/-- A rank-one kernel transverse to the marked flag cannot kill it. -/
theorem flag_survives {b : Option k} {r : V K}
    (hker : (B.matrix (vec b)).mulVecLin.ker = Submodule.span K {r})
    (ht : wedge r B.flag ≠ 0) : B.matrix (vec b) *ᵥ B.flag ≠ 0 := by
  intro h
  have hf : B.flag ∈ (B.matrix (vec b)).mulVecLin.ker := LinearMap.mem_ker.mpr h
  rw [hker,Submodule.mem_span_singleton] at hf
  obtain ⟨c,hc⟩ := hf
  apply ht
  rw [← hc,wedge]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

variable [DecidableEq K] {x : Option K} {F G : k × k →ₗ[k] k × k}

theorem Arrows.image_iff (A : B.Arrows x F G) (hi : Function.Injective A.ev)
    (y : k × k) :
    F y = 0 ↔ (B.matrix y).mulVecLin.range ≤ Submodule.span K {A.line} := by
  rw [← adjugate_kills_iff A.line_ne,← A.eval,← map_zero A.ev]
  exact hi.eq_iff.symm

/-- Projection to the quotient line through the modified bundle is
a scalar. A nonzero section along the flag has nonzero projection,
so it normalizes to a splitting under the stated naturality condition. -/
theorem Arrows.section_iff (A : B.Arrows x F G) (hi : Function.Injective A.ev)
    {b : Option k} (ht : B.matrix (vec b) *ᵥ B.flag ≠ 0)
    (p : k × k →ₗ[k] k)
    (hp : ∀ z, p z = 0 → B.matrix (vec b) *ᵥ A.ev z = 0) :
    (∃ z, p z = 1 ∧ wedge (A.ev z) B.flag = 0) ↔ Module.finrank k G.ker ≠ 0 := by
  rw [ne_eq,Submodule.finrank_eq_zero]
  constructor
  · rintro ⟨z,hz,hw⟩ he
    have h : z ∈ G.ker := LinearMap.mem_ker.mpr ((A.quotient z).mpr hw)
    rw [he,Submodule.mem_bot] at h
    exact zero_ne_one (α:=k) (by simpa only [h,map_zero] using hz)
  · intro he
    obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
    rw [LinearMap.mem_ker] at hz
    have hv : A.ev z ≠ 0 := fun h => hn (hi (h.trans (map_zero _).symm))
    obtain ⟨c,hc⟩ := (wedge_zero hv _).mp ((A.quotient z).mp hz)
    have hpz : p z ≠ 0 := by
      intro h
      exact ht (by rw [hc,mulVec_smul,hp z h,smul_zero])
    refine ⟨(p z)⁻¹ • z, ?_, (A.quotient _).mp ?_⟩
    · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hpz]
    · rw [map_smul,hz,smul_zero]

end Boundary.Frame

namespace PlaneSection.Realization

open Boundary Plane

/-- The local determinant realization is one way to prove the four
contacts required of a general row. -/
theorem boundary_contacts {T Γ X I R K : Type*} [AddCommGroup T] [AddCommGroup Γ]
    [CommRing R] [Field K] [DecidableEq Γ] {D : Data T Γ X I R} {A B : Semistable T Γ}
    {U : Covers Γ K} {C : Raw K} {m m' : Γ → ℕ}
    (H : Realization U C m m') (ha : A.Profile D m) (hb : B.Profile D m') :
    ∀ p p', A.matches D p → B.matches D p' →
      U.Vanishes C (four p.1 p.2 p'.1 p'.2) :=
  fun _ _ h h' => profile_vanishes H ha hb h h'

end PlaneSection.Realization

namespace Modifications

open Boundary

variable {T Γ I R E O : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
    [AddAction T E] [AddAction T O] {q : ℕ}
    {k K : Type*} [Field k] [Field K] [DecidableEq K] [DecidableEq Γ]
    (M : Modifications q T (Option K) E O)
    (D : Data T Γ (Option K) I R) (ι : k →+* K) (m m' : E → Γ → ℕ)

open scoped Classical in
/-- Input at an ordinary semistable row of the bridge. Restriction to A
of a rational map into a degree-one semistable bundle is injective on
the relevant space of sections. The field k is the base field and K
its quadratic extension. The flag and the local evaluation matrices
are over K, and the two Hom arrows are over k. The determinant bundle
evaluates a one-dimensional space of sections. The rational fiber is
coordinatized by directions. Its evaluation pencil determines which
modification corresponds to each projective map. On the unstable
targets the quotient coordinate tests an actual normalized splitting. -/
structure ArrowPlane (j : Bool) (a : T) (x : E) (U : Plane.Covers Γ K) where
  A : Semistable T Γ
  B : Semistable T Γ
  first_det : A.det D = D.ι (D.b j-a)
  second_det : B.det D = D.ι (D.b j+a)
  source : A.Profile D (m x)
  modified : B.Profile D (moved D a (m' x))
  simple : ∀ t, A ≠ .self t true
  v : K × K
  w : K × K
  sectionData : ∀ p p', A.matches D p → B.matches D p' →
    U.Vanishes (Plane.plane q v w) (Plane.four p.1 p.2 p'.1 p'.2)
  F : T → k × k →ₗ[k] k × k
  G : T → k × k →ₗ[k] k × k
  first_dim : ∀ t, Module.finrank k (F t).ker = m x (D.ι t)
  second_dim : ∀ t, Module.finrank k (G t).ker = moved D a (m' x) (D.ι t)
  frame : Frame ι v w
  determinants : ∃ (u : K) (r s t : k), frame.first.det = ι r * u ∧
    frame.second.det = ι s * u ∧ (frame.first+frame.second).det = ι t * u
  arrows : ∀ t, frame.Arrows (D.z j t) (F t) (G t)
  faithful : ∀ t, Function.Injective (arrows t).ev
  singular_lines : ∀ b, (frame.matrix (vec b)).det = 0 →
    (∃ t, (frame.matrix (vec b)).mulVecLin.range = Submodule.span K {(arrows t).line}) ∧
    ∃ r, (frame.matrix (vec b)).mulVecLin.ker = Submodule.span K {r} ∧
      PlaneSection.wedge r frame.flag ≠ 0
  directions : Option k ≃ Fin (q+1)
  atPoint : k × k →ₗ[k] k × k →ₗ[k] k × k
  at_det : ∀ b, (atPoint (vec b)).det = 0
  scalar : ∀ b, (frame.matrix (vec b)).det ≠ 0 →
    ∀ y, atPoint (vec b) (vec y) = 0 →
    ∀ c, atPoint (vec c) (vec y) = 0 → ∃ u : k, u • vec b = vec c
  full : ∀ b y, atPoint (vec b) (vec y) = 0 → (frame.matrix (vec b)).det ≠ 0 →
    M.shape j (M.upper a x (directions y)) = .stable (Plane.direction (Plane.combine ι v w b))
  projection : ∀ b y t, atPoint (vec b) (vec y) = 0 → (frame.matrix (vec b)).det = 0 →
    (frame.matrix (vec b)).mulVecLin.range ≤ Submodule.span K {(arrows t).line} →
    ∃ p : k × k →ₗ[k] k, (∀ z, p z = 0 → (frame.matrix (vec b)).mulVecLin ((arrows t).ev z) = 0) ∧
      M.shape j (M.upper a x (directions y)) =
        if ∃ z, p z = 1 ∧ PlaneSection.wedge ((arrows t).ev z) frame.flag = 0
        then .rational t else .outside t

namespace ArrowPlane

variable {M D ι m m'} {j : Bool} {a : T} {x : E} {U : Plane.Covers Γ K}
    (P : M.ArrowPlane D ι m m' j a x U)

theorem full_rank (b : Option k) (h : ∀ t, P.F t (vec b) ≠ 0) :
    (P.frame.matrix (vec b)).det ≠ 0 := by
  intro he
  obtain ⟨t,ht⟩ := (P.singular_lines b he).1
  exact h t (((P.arrows t).image_iff (P.faithful t) (vec b)).mpr ht.le)

/-- Three determinants in one rational line suffice. -/
theorem rationalDet : P.frame.RationalDet := by
  obtain ⟨u,r,s,t,hr,hs,ht⟩ := P.determinants
  exact Frame.RationalDet.of_three hr hs ht

/-- At most two projective parameters can be singular. -/
theorem stable : ∃ b : Option k, (P.frame.matrix (vec b)).det ≠ 0 := by
  obtain ⟨b,hb⟩ := P.source.regular P.simple P.F P.first_dim
  exact ⟨b,P.full_rank b hb⟩

def pencil : Pencil k where
  atPoint := P.atPoint
  singular := P.at_det
  stable := P.stable.choose
  simple := P.scalar _ P.stable.choose_spec

/-- Rational splittings are detected by the kernel of the quotient
arrow even in the presence of repeated line factors. -/
theorem split (b y : Option k) (t : T) (hy : P.atPoint (vec b) (vec y) = 0)
    (hdet : (P.frame.matrix (vec b)).det = 0)
    (hr : (P.frame.matrix (vec b)).mulVecLin.range ≤ Submodule.span K {(P.arrows t).line}) :
    M.shape j (M.upper a x (P.directions y)) =
      if moved D a (m' x) (D.ι t) = 0 then .outside t else .rational t := by
  obtain ⟨p,hp,h⟩ := P.projection b y t hy hdet hr
  obtain ⟨r,hker,ht⟩ := (P.singular_lines b hdet).2
  have he := (P.arrows t).section_iff (P.faithful t) (Frame.flag_survives hker ht) p hp
  rw [P.second_dim] at he
  rw [h,he]
  split_ifs <;> first | rfl | contradiction

theorem survives (b : Option k) : Plane.combine ι P.v P.w b ≠ 0 := by
  refine P.frame.nonvanishing ?_ b
  intro c hc
  obtain ⟨r,hr,ht⟩ := (P.singular_lines c hc).2
  exact Frame.flag_survives hr ht

theorem nonzero [CharP K 2] : (Plane.plane q P.v P.w).Nonzero := by
  let := Fintype.ofInjective (fun x : k => P.directions (some x))
    (fun _ _ h => Option.some.inj (P.directions.injective h))
  have hc : Fintype.card k = q := by
    simpa using Fintype.card_congr P.directions
  exact Plane.plane_nonzero hc ι P.survives

/-- The first three jet rows and the two arrows suffice for all the
boundary calculations in the generic case. -/
def toGeneral [CharP K 2] [Finite k] (hf : D.FactorIndex)
    (computed : ∀ i i',
      let p := D.pair (D.b j-a) i
      let p' := D.pair (D.b j+a) i'
      D.mult j a i i' = (U.through p.1 p.2 p'.1).mult q) :
    M.GeneralPlane D ι m m' j a x where
  i := (hf _ _ P.first_det).exists.choose
  i' := (hf _ _ P.second_det).exists.choose
  A := P.A
  B := P.B
  first := (hf _ _ P.first_det).exists.choose_spec
  second := (hf _ _ P.second_det).exists.choose_spec
  source := P.source
  modified := P.modified
  simple := P.simple
  v := P.v
  w := P.w
  nonvanishing := P.survives
  plane := (computed _ _).trans (funext <| U.through_mult _ _ _ _ P.nonzero
    (P.sectionData _ _ (hf _ _ P.first_det).exists.choose_spec
      (hf _ _ P.second_det).exists.choose_spec))
  F := P.F
  G := P.G
  first_dim := P.first_dim
  second_dim := P.second_dim
  separate t := (P.arrows t).separate P.rationalDet P.survives P.stable.choose_spec
  test t := (P.arrows t).test
  index := P.pencil.index P.directions
  full b h := P.full b _ (P.pencil.kernel_kills b) (P.full_rank b h)
  singular t b he := P.split b _ t (P.pencil.kernel_kills b) ((P.arrows t).singular he)
    (((P.arrows t).image_iff (P.faithful t) (vec b)).mp he)

end ArrowPlane

end Modifications
end BinaryCircle
