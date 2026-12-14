import BinarySecant.Primitive
import BinarySecant.Reindex

/-!
# Exact structure of the active projection

The actual single-chart matrix may have auxiliary solutions. A
primitive projected column and the cross identities split its kernel
as a copy of the coefficient ring and the solutions with zero output.
The generators are exactly the primitive outputs. This holds even
when no single coordinate of a projected generator is a unit.
-/

noncomputable section

namespace BinarySecant.Projected

open BinaryHecke BinaryKummer.Presentation

section Splitting

variable {R J M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (A : M →ₗ[R] (J → R)) (x : M) (l : (J → R) →ₗ[R] R)
    (hl : l (A x) = 1) (hc : ∀ y, OddPairing.Cross (A x) (A y))

include hl hc in
theorem factor (y : M) : A y = l (A y) • A x :=
  funext (OddPairing.proportional_readout (hc y) hl)

/-- The inverse coordinate on the image is exactly the readout l. -/
def imageEquiv (hl : l (A x) = 1) (hc : ∀ y, OddPairing.Cross (A x) (A y)) :
    R ≃ₗ[R] A.range where
  toFun a := ⟨A (a • x),_,rfl⟩
  invFun v := l v.val
  map_add' a b := Subtype.ext ((congrArg A (add_smul a b x)).trans (map_add A _ _))
  map_smul' a b := Subtype.ext ((congrArg A (smul_assoc a b x)).trans (map_smul A _ _))
  left_inv a := by
    change l (A (a • x)) = a
    rw [map_smul,map_smul,hl,smul_eq_mul,mul_one]
  right_inv v := by
    obtain ⟨y,hy⟩ := v.property
    apply Subtype.ext
    change A (l v.val • x) = v.val
    rw [← hy,map_smul,← factor A x l hl hc y]

/-- The uncontrolled part of the solution module is precisely the
kernel of output, and has no effect on the projection. -/
def solutionEquiv (hl : l (A x) = 1) (hc : ∀ y, OddPairing.Cross (A x) (A y)) :
    M ≃ₗ[R] R × A.ker where
  toFun y := (l (A y),⟨y-l (A y) • x,LinearMap.mem_ker.mpr (by
    rw [map_sub,map_smul,← factor A x l hl hc y,sub_self])⟩)
  invFun t := t.2.val + t.1 • x
  map_add' y z := by
    apply Prod.ext
    · exact (congrArg l (map_add A y z)).trans (map_add l _ _)
    · apply Subtype.ext
      change y+z-l (A (y+z)) • x = (y-l (A y) • x) + (z-l (A z) • x)
      rw [map_add,map_add,add_smul]
      abel
  map_smul' a y := by
    apply Prod.ext
    · exact (congrArg l (map_smul A a y)).trans (map_smul l _ _)
    · apply Subtype.ext
      change a • y - l (A (a • y)) • x = a • (y - l (A y) • x)
      rw [map_smul,map_smul,smul_assoc,smul_sub]
  left_inv y := sub_add_cancel _ _
  right_inv t := by
    have h : l (A (t.2.val + t.1 • x)) = t.1 := by
      rw [map_add,LinearMap.mem_ker.mp t.2.property,zero_add,map_smul,map_smul,hl,
        smul_eq_mul,mul_one]
    apply Prod.ext h
    exact Subtype.ext (show t.2.val + t.1 • x - l (A (t.2.val + t.1 • x)) • x = _ by
      rw [h,add_sub_cancel_right])

end Splitting

section Matrix

variable {T Γ X I J R : Type*} [CommRing R] [AddCommGroup T] [AddCommGroup Γ]
    [Fintype T] [Fintype X] [Fintype J] [DecidableEq T] [DecidableEq X] [DecidableEq J]
    (D : BinaryCircle.Data T Γ X I R) (j : J → T)

/-- The kernel of the matrix with the copied output columns. -/
abbrev solutions := (matrix D j).mulVecLin.ker

def output : solutions D j →ₗ[R] (J → R) where
  toFun z := z.val ∘ Sum.inr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem range_iff (u : J → R) :
    u ∈ (output D j).range ↔ ∃ v p, Single D v p ∧ u = v ∘ j := by
  constructor
  · rintro ⟨z,rfl⟩
    have he : ∀ r, matrix D j r ⬝ᵥ z.val = 0 :=
      fun r => congrFun (LinearMap.mem_ker.mp z.property) r
    exact ⟨_,_,(matrix_iff D j z.val).mp he⟩
  · rintro ⟨v,p,hv,rfl⟩
    exact ⟨⟨vector j v p,LinearMap.mem_ker.mpr (funext ((vector_iff D j v p).mpr hv))⟩,rfl⟩

end Matrix

section Rank

variable {T Γ X I J : Type*} {L : ℕ} [NeZero L] [AddCommGroup T] [AddCommGroup Γ]
    [Fintype T] [Fintype X] [Fintype J] [DecidableEq T] [DecidableEq X] [DecidableEq J]
    (D : BinaryCircle.Data T Γ X I (ZMod L)) (j : J → T)
    (hc : ∀ v p w r, Single D v p → Single D w r → OddPairing.Cross (v ∘ j) (w ∘ j))

include hc in
omit [NeZero L] in
theorem cross_range {u v : J → ZMod L} (hu : u ∈ (output D j).range)
    (hv : v ∈ (output D j).range) : OddPairing.Cross u v := by
  obtain ⟨t,p,ht,rfl⟩ := (range_iff D j u).mp hu
  obtain ⟨s,r,hs,rfl⟩ := (range_iff D j v).mp hv
  exact hc _ _ _ _ ht hs

include hc in
theorem split {u : J → ZMod L} (hu : u ∈ (output D j).range) (hp : Primitive u) :
    (∃ e : ZMod L ≃ₗ[ZMod L] (output D j).range, (e 1).val = u) ∧
      Nonempty (solutions D j ≃ₗ[ZMod L] ZMod L × (output D j).ker) := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨w,hw⟩ := OddPairing.primitive_certificate hp
  have h : ∀ y, OddPairing.Cross (output D j x) (output D j y) := fun y =>
    cross_range D j hc ⟨x,rfl⟩ ⟨y,rfl⟩
  refine ⟨⟨imageEquiv _ _ (OddPairing.readout w) hw h,?_⟩,
    ⟨solutionEquiv _ _ (OddPairing.readout w) hw h⟩⟩
  exact congrArg (output D j) (one_smul (ZMod L) x)

include hc in
theorem cardinalities {u : J → ZMod L} (hu : u ∈ (output D j).range) (hp : Primitive u) :
    Nat.card (output D j).range = L ∧
    Nat.card (solutions D j) = L * Nat.card (output D j).ker := by
  obtain ⟨⟨e,_⟩,⟨f⟩⟩ := split D j hc hu hp
  rw [← Nat.card_congr e.toEquiv,Nat.card_congr f.toEquiv,Nat.card_prod,Nat.card_zmod]
  exact ⟨rfl,rfl⟩

include hc in
theorem primitive_iff_generator {u : J → ZMod L} (hu : u ∈ (output D j).range)
    (hp : Primitive u) (v : (output D j).range) :
    Primitive v.val ↔ ∃ a : (ZMod L)ˣ, v.val = a.val • u := by
  constructor
  · intro hv
    obtain ⟨a,ha,h⟩ := OddPairing.unit_of_primitive (cross_range D j hc hu v.property) hp hv
    exact ⟨ha.unit,funext h⟩
  · rintro ⟨a,he⟩ r hr
    apply hp
    intro i
    have h := hr i
    rw [he,Pi.smul_apply,smul_eq_mul,mul_assoc] at h
    exact a.isUnit.mul_right_eq_zero.mp h

/-- Exact rank information for a designated projected generator. -/
structure Generated (u : J → ZMod L) : Prop where
  primitive : Primitive u
  projection : u ∈ (output D j).range
  basis : ∃ e : ZMod L ≃ₗ[ZMod L] (output D j).range, (e 1).val = u
  decomposition : Nonempty (solutions D j ≃ₗ[ZMod L] ZMod L × (output D j).ker)
  card : Nat.card (output D j).range = L
  total : Nat.card (solutions D j) = L * Nat.card (output D j).ker
  generators : ∀ v : (output D j).range, Primitive v.val ↔ ∃ a : (ZMod L)ˣ, v.val = a.val • u

include hc in
theorem generated (ts : List T) (gs : List Γ) (xs : List X) (is : List I) (js : List J)
    (ht : ∀ t, t ∈ ts) (hg : ∀ t, t ∈ gs) (hx : ∀ x, x ∈ xs)
    (hi : ∀ i, i ∈ is) (hj : ∀ i, i ∈ js)
    {v : T → ZMod L} {p : X → ZMod L} (h : Single D v p) (hp : Primitive (v ∘ j)) :
    Generated D j (solve D j ts gs xs is js) := by
  obtain ⟨hu,w,r,hw,he⟩ := solve_spec D j ts gs xs is js ht hg hx hi hj v p h hp
  have hm := (range_iff D j _).mpr ⟨w,r,hw,he⟩
  obtain ⟨hb,hs⟩ := split D j hc hm hu
  obtain ⟨h₁,h₂⟩ := cardinalities D j hc hm hu
  exact ⟨hu,hm,hb,hs,h₁,h₂,primitive_iff_generator D j hc hm hu⟩

end Rank
end BinarySecant.Projected

namespace BinarySecant.Relations

open BinaryHecke BinaryKummer BinaryHermite

variable {d s n a : ℕ} {E K T Γ X I U : Type*} [Field K] [CharP K 2] [Fintype K]
    [DecidableEq K] [AddCommGroup E] [DecidableEq E] [AddCommGroup T] [Fintype T]
    [DecidableEq T] [AddCommGroup Γ] [Fintype X] [DecidableEq X] [Field U] [Fintype U]
    {A c : K} {mk : K → K → E} {μ : Finset K}
    {D : Elliptic.Data (s*s) d E K} {B : BinaryCircle.Plan n D T Γ X I}

/-- The computed active output is a basis of the entire projection.
The rank of the auxiliary kernel is unrestricted. -/
theorem active_rank (H : Relations B) (cover : B.Covers)
    (sz : BinaryTwo.Size d s) (P : Square n a (s*s) d)
    (model : Anti.Ordinary D A c) (M : UnitsAt (s*s) μ)
    (hK : Fintype.card K = (s*s)^d) (hA : A^(s*s) = A) (hc : c^(s*s) = c)
    (hmk : Finish.Represents D A c mk) (ι : U →+* K) (labels : U ≃ Fin ((s*s)^2)) :
    Projected.Generated B.data index
      (Projected.solve B.data index B.scalar B.quadratic B.projective B.pair (activeList B.scalar)) := by
  let _ : NeZero (Square.remaining n (s*s)) := ⟨P.remaining_pos.ne'⟩
  obtain ⟨W⟩ := P.projection_exists hK
  obtain ⟨v,p,h,hrel⟩ := H.reference W
  have hj := activeList_covers cover.scalar
  have hp := Sample.primitive sz P D model M hK hA hc hmk ι labels index
    (activeList B.scalar) hj H.neg H.cover h hrel
  exact Projected.generated B.data index H.crosses _ _ _ _ _ cover.scalar
    cover.quadratic cover.projective cover.pair hj h hp

end BinarySecant.Relations
