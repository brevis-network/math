import BinaryCircle.Pairs
import BinaryCircle.Translated
import BinaryCircle.PlaneExtract
import BinaryCircle.NuCount

/-!
# The plane attached to two enumerated divisors

The enumeration supplies the degree-four point sum and the invariance
of each multiplicity under the twisted Frobenius. The projective jet
identities then prove compatibility of the plane computed by minors,
given existence of a geometric section. Its coefficients can be
computed in the ambient chart, without changing the index type.
-/

namespace BinaryCircle

open Plane

namespace Geometry

variable {T Γ : Type*} [AddCommGroup T] [AddCommGroup Γ]
  [DecidableEq T] [DecidableEq Γ] {q : ℕ}
  (g : Geometry T Γ) (xs : List T) (ys : List Γ)
  (len : ∀ t, (g.pairList xs ys t).length = q+1)

private theorem pair_map (t : T) (i : Fin (q+1)) :
    let p := g.pair xs ys len t i
    ({p.1,p.2} : Multiset Γ).map g.σ = {p.1,p.2} := by
  dsimp only
  rcases g.pair_cases xs ys len t i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simp [h₁,h₂]
  · simp only [Multiset.insert_eq_cons,Multiset.map_cons,Multiset.map_singleton,h₁,h₂]
    exact Multiset.cons_swap _ _ 0

/-- The multiset counts include repeated points within a pair, between
the two pairs, or both. -/
theorem pair_four_count (s t : T) (i j : Fin (q+1)) :
    let p := g.pair xs ys len s i
    let r := g.pair xs ys len t j
    let V := four p.1 p.2 r.1 r.2
    ∀ z, V.count (g.σ z) = V.count z := by
  intro p r V z
  have hv : V.map g.σ = V := by
    unfold V p r
    rw [four_eq,Multiset.map_add,g.pair_map xs ys len s i,g.pair_map xs ys len t j]
  exact (congrArg (Multiset.count (g.σ z)) hv.symm).trans
    (Multiset.count_map_eq_count' g.σ V g.invol.injective z)

theorem pair_four_sum (b a : T) (i j : Fin (q+1)) :
    let p := g.pair xs ys len (b-a) i
    let r := g.pair xs ys len (b+a) j
    p.1 + p.2 + r.1 + r.2 = 2 • g.ι b := by
  dsimp only
  rw [add_assoc (_+_),g.pair_sum,g.pair_sum,map_sub,map_add,two_nsmul]
  abel

end Geometry

namespace Plane.Covers

variable {E K : Type*} [AddGroup E] [Field K] [DecidableEq E]
  (D : Covers E K) (G : AddSubgroup E)
  (hl : ∀ t : G, D.left.mate t.val ∈ G) (hr : ∀ t : G, D.right.mate t.val ∈ G)

/-- Passing to the quadratic point group preserves all orders in the
four-point test. -/
theorem restrict_vanishes {B : Raw K} {P Q U V : G}
    (h : D.Vanishes B (four P.val Q.val U.val V.val)) :
    (D.restrict G hl hr).Vanishes B (four P Q U V) := by
  have hmap : (four P Q U V).map Subtype.val = four P.val Q.val U.val V.val := by
    simp [four]
  rw [← hmap] at h
  intro t i hi
  apply h t.val i
  rw [Multiset.count_map_eq_count' _ _ Subtype.val_injective]
  exact hi

/-- The restriction is used only in proofs. The actual three rows may
be built from the original coordinate formulas at the underlying points. -/
theorem through_restrict (P Q U : G) :
    (D.restrict G hl hr).through P Q U = D.through P.val Q.val U.val := by
  simp only [through,constraints,Subtype.val_inj]
  rfl

end Plane.Covers

namespace Nu

open BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Fintype k] [DecidableEq K]
  [CharP k 2] [CharP K 2] {A C : k}

/-- The size and trace assumptions of the abstract enumeration follow
from the actual point-count and Lang theorems. -/
theorem model_pairList_length [IsAlgClosed K] (hc : C ≠ 0)
    (xs : List (T (π K A C))) (ys : List (Gamma (π K A C)))
    (hx : ∀ a, a ∈ xs) (hy : ∀ z, z ∈ ys) (t : T (π K A C)) :
    ((geometry (π K A C)).pairList xs ys t).length = Fintype.card k + 1 :=
  (geometry (π K A C)).pairList_length xs ys hx hy
    (tr_surjective _ (lang_surjective A hc)) (point_count A hc) t

end Nu

namespace Plane

open Nu BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Fintype k] [DecidableEq K]
  [CharP k 2] [CharP K 2] {A C : k}
  {H ω R : Gamma (π K A C)}
  (xs : List (T (π K A C))) (ys : List (Gamma (π K A C)))
  (len : ∀ t, ((geometry (π K A C)).pairList xs ys t).length = Fintype.card k+1)
  (a : T (π K A C)) (i j : Fin (Fintype.card k+1))

omit [CharP k 2] [CharP K 2] in
/-- The two prescribed sums give exactly the required degree-four
class for the translated pair of charts. -/
theorem translatedGamma_pair_sum
    (hH : 2 • H.val = R.val-(ω.val+π K A C ω.val)) :
    let b := tr (π K A C) ω
    let p := (geometry (π K A C)).pair xs ys len (b-a) i
    let r := (geometry (π K A C)).pair xs ys len (b+a) j
    p.1.val+p.2.val+r.1.val+r.2.val = 2 • (2 • (ω.val+H.val) - R.val) := by
  have he : 2 • (ω.val+H.val) - R.val = ω.val-π K A C ω.val := by
    rw [smul_add,hH,two_nsmul]
    abel
  rw [he]
  exact congrArg Subtype.val
    ((geometry (π K A C)).pair_four_sum xs ys len (tr (π K A C) ω) a i j)

/-- For the actual pair enumeration and double covers, a geometric
section on all curve points suffices for compatibility of the plane
computed from the first three constraints. -/
theorem translatedGamma_pair_compatible (hc : C ≠ 0)
    (hr : R ≠ -R) (hR : π K A C R.val = R.val)
    (hH : 2 • H.val = R.val-(ω.val+π K A C ω.val)) :
    let D := translated ((map_ne_zero_iff _ (algebraMap k K).injective).mpr hc)
      (coverMatrix H.val hc) H.val ω.val R.val (fun he => hr (Subtype.ext he))
    let b := tr (π K A C) ω
    let p := (geometry (π K A C)).pair xs ys len (b-a) i
    let r := (geometry (π K A C)).pair xs ys len (b+a) j
    (∃ B : Raw K, B.Nonzero ∧ D.Vanishes B (four p.1.val p.2.val r.1.val r.2.val)) →
      (D.through p.1.val p.2.val r.1.val).Compatible (Fintype.card k) := by
  intro D b p r hex
  let G := translatedGamma ((map_ne_zero_iff _ (algebraMap k K).injective).mpr hc)
    (coverMatrix H.val hc) H ω R hr
  have he : G.through p.1 p.2 r.1 = D.through p.1.val p.2.val r.1.val := by
    unfold G translatedGamma
    exact Covers.through_restrict _ _ _ _ _ _ _
  rw [← he]
  obtain ⟨m,_,hm⟩ := FiniteField.card k 2
  obtain ⟨hl,hr'⟩ := translatedGamma_twist hc hr hR hH
  refine G.through_compatible p.1 p.2 r.1 r.2 ⟨m,hm⟩ (sigma (π K A C))
    (geometry (π K A C)).invol
    ((geometry (π K A C)).pair_four_count xs ys len (b-a) (b+a) i j) hl hr' ?_
  obtain ⟨B,hB,hv⟩ := hex
  refine ⟨B,hB,?_⟩
  unfold G translatedGamma
  exact Covers.restrict_vanishes _ _ _ _ hv

end Plane

end BinaryCircle
