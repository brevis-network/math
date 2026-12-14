import BinaryCircle.BoundaryTypes
import BinaryCircle.BoundaryTargets

/-!
# From the geometric flag data to all the circle boundary conditions

The generic input records the two maps in the plane determinant, the
pointwise correspondence of modification directions, and the two
geometric line factors. No circle solution or numerical spherical
value occurs in these assumptions. The other input lists the flag
orbits in each exceptional case.
-/

namespace BinaryCircle.Modifications

open Boundary

variable {T Γ X I R S E O : Type*} [AddCommGroup T] [AddCommGroup Γ]
    [CommRing R] [CommRing S] [AddAction T E] [AddAction T O] {q : ℕ}
    {D : Data T Γ X I R} {u : Rˣ}

private theorem self_det {δ t : T} {m : Γ → ℕ} {b : Bool}
    (h : Realizes D δ m (some (.self t b))) : 2 • t = δ := by
  apply D.inj
  rw [two_nsmul,map_add]
  exact h.2

/-- The determinant fixes the boundary label of each self-extension.
This includes the opposite sign for the modified split bundle. -/
theorem Special.exception {A B : Option (Semistable T Γ)} {j : Bool} {a : T}
    {L : Multiset (Target T X)} {m m' : Γ → ℕ}
    (h : Special (q:=q) D j a A B L)
    (hA : Realizes D (D.b j-a) m A) (hB : Realizes D (D.b j+a) m' B) :
    Exceptional D q j a L (kindValue D q A + kindValue D q B) := by
  cases h with
  | alignedPair t w =>
    rw [kindValue,kindValue,add_zero]
    exact Exceptional.alignedPair t
  | alignedExtension t =>
    rw [kindValue,kindValue,add_zero]
    exact Exceptional.alignedExtension t (by rw [self_det hA,sub_sub_cancel])
  | alignedRepeated t =>
    rw [kindValue,kindValue,add_zero]
    exact Exceptional.alignedRepeated t (by rw [self_det hA,sub_sub_cancel])
  | transverseRepeated t =>
    exact Exceptional.transverseRepeated t (by rw [self_det hA,sub_sub_cancel])
  | vanishing =>
    rw [kindValue,zero_add]
    exact Exceptional.vanishing
  | transversePair t w =>
    rw [kindValue,zero_add]
    exact Exceptional.transversePair t
  | transverseSplit t =>
    rw [kindValue,zero_add]
    exact Exceptional.transverseSplit t (by rw [self_det hB]; abel)
  | transverseExtension t =>
    rw [kindValue,zero_add]
    exact Exceptional.transverseExtension t (by rw [self_det hB]; abel)

variable {k K : Type*} [Field k] [Field K] [DecidableEq K]
    (M : Modifications q T (Option K) E O)
    (D : Data T Γ (Option K) I R) (ι : k →+* K) (m m' : E → Γ → ℕ)

/-- Each of the three rational two-dimensional spaces is written in
a basis. The first map is induced by adjugates, the second by evaluation
modulo the marked flags. The two columns v,w evaluate a basis of maps
on the chosen flag. -/
structure GeneralPlane (j : Bool) (a : T) (x : E) where
  i : I
  i' : I
  A : Semistable T Γ
  B : Semistable T Γ
  first : A.matches D (D.pair (D.b j-a) i)
  second : B.matches D (D.pair (D.b j+a) i')
  source : A.Profile D (m x)
  modified : B.Profile D (moved D a (m' x))
  simple : ∀ t, A ≠ .self t true
  v : K × K
  w : K × K
  nonvanishing : ∀ b, Plane.combine ι v w b ≠ 0
  plane : D.mult j a i i' = (Plane.plane q v w).mult q
  F : T → k × k →ₗ[k] k × k
  G : T → k × k →ₗ[k] k × k
  first_dim : ∀ t, Module.finrank k (F t).ker = m x (D.ι t)
  second_dim : ∀ t, Module.finrank k (G t).ker = moved D a (m' x) (D.ι t)
  separate : ∀ t, ¬ Function.Injective (F t) → Disjoint (F t).range (G t).ker
  test : ∀ t b, G t (F t (vec b)) = 0 ↔ Plane.line (D.z j t) (Plane.combine ι v w b) = 0
  index : Option k ≃ Fin (q+1)
  full : ∀ b, (∀ t, F t (vec b) ≠ 0) →
    M.shape j (M.upper a x (index b)) = .stable (Plane.direction (Plane.combine ι v w b))
  singular : ∀ t b, F t (vec b) = 0 →
    M.shape j (M.upper a x (index b)) =
      if moved D a (m' x) (D.ι t) = 0 then .outside t else .rational t

variable [Fintype k] [Fintype K]

/-- The modified dimension profile is normalized at the same
determinant as the source. The shift by a is applied inside the row. -/
structure PlaneData : Prop where
  power : ∃ i : ℕ, q=2^i
  base : Fintype.card k=q
  extension : Fintype.card K=q^2
  representatives : ∀ c : T, ∃ j : Bool, ∃ t : T, c + 2 • t = D.b j
  twist : ∀ t x y, m (t +ᵥ x) (y+D.ι t) = m x y
  twist' : ∀ t x y, m' (t +ᵥ x) (y+D.ι t) = m' x y
  rows : ∀ j a x, M.detEven x + a = D.b j →
    (∃ A B : Option (Semistable T Γ), Realizes D (D.b j-a) (m x) A ∧
      Realizes D (D.b j+a) (moved D a (m' x)) B ∧
      Special (q:=q) D j a A B (M.targets j a x)) ∨
    Nonempty (M.GeneralPlane D ι m m' j a x)

variable {M D ι m m'} [Fintype T] [Fintype Γ] [DecidableEq Γ] [CharP K 2]

/-- The bridge receives its complete count hypotheses from geometric
data and a character lifting the inverse circle character. -/
theorem PlaneData.counts (P : M.PlaneData D ι m m') (H : D.Valid q u)
    (hu : IsUnit ((q:R)-1)) (ρ : S →+* R) (χ : Γ → Sˣ)
    (hχ : ∀ t, ρ (χ t).val = ((D.χ t)⁻¹).val) :
    M.Counts D (M.rhs D ρ χ m m') := by
  refine ⟨P.representatives,rhs_invariant H hχ P.twist P.twist',?_⟩
  intro j a x hx
  rw [rhs_of_det H hχ m m' hx]
  rcases P.rows j a x hx with ⟨A,B,hA,hB,hL⟩ | hL
  · rw [hA.reduced_eq H hu,hB.reduced_eq H hu]
    exact Or.inl (hL.exception hA hB)
  · obtain ⟨L⟩ := hL
    refine Or.inr ⟨L.i,L.i',L.A,L.B,L.first,L.second,?_⟩
    obtain ⟨hc,hg⟩ := L.source.targets_plane H L.modified L.simple j
      P.power P.base P.extension L.nonvanishing (by rw [Module.finrank_prod,Module.finrank_self])
      L.F L.G L.first_dim L.second_dim L.separate L.test L.index
      (fun i => M.shape j (M.upper a x i)) L.full L.singular
    rw [L.plane]
    refine ⟨hc,hg,?_⟩
    rw [reduced,reduced,← Semistable.det_eq H L.first,← Semistable.det_eq H L.second,
      L.source.phi_inv H,L.modified.phi_inv H]

end BinaryCircle.Modifications
