import BinaryHecke.Sparse
import BinaryHecke.Support

/-!
# Weighted neighbor rows and finite testing

An edge ending outside the support has column `none`. Repeated edges
are retained with multiplicity. A finite test can keep any superset of
the support and the rows incident to that support. Its sign tests are
specified independently. The proofs compare this computation to the
systems with all rows, even when the ambient row types are infinite.
-/

namespace BinaryHecke.Sparse

open Matrix

variable {A B F X Y I Ω Ψ : Type*} [CommRing A] [CommRing B]

section Extension

variable [DecidableEq Ω]

/-- Extension by zero from the support to the ambient index type. -/
def extendZero (A : Type*) [CommRing A] (ι : F ↪ Ω) : Matrix Ω F A :=
  of fun t c => if ι c = t then 1 else 0

theorem extendZero_outside (ι : F ↪ Ω) (t : Ω) (ht : t ∉ Set.range ι) :
    extendZero A ι t = 0 := by
  funext c
  exact if_neg (fun h => ht ⟨c,h⟩)

theorem extendZero_map (ι : F ↪ Ω) (ρ : A →+* B) :
    (extendZero A ι).map ρ = extendZero B ι := by
  ext t c
  by_cases h : ι c = t <;> simp [extendZero, h]

variable [Fintype F]

@[simp] theorem extendZero_inside (ι : F ↪ Ω) (v : F → A) (c : F) :
    (extendZero A ι *ᵥ v) (ι c) = v c := by
  classical
  simp [mulVec, dotProduct, extendZero, ι.injective.eq_iff]

theorem extendZero_injective (ι : F ↪ Ω) :
    Function.Injective (extendZero A ι).mulVecLin := by
  intro a b h
  funext c
  simpa only [mulVecLin_apply, extendZero_inside] using congrFun h (ι c)

end Extension

section Neighbors

variable [DecidableEq F]

/-- Each occurrence of a neighbor contributes its own weight. -/
def weightedRow : List (Option F × A) → F → A
  | [] => 0
  | (none,_) :: es => weightedRow es
  | (some c,w) :: es => Pi.single c w + weightedRow es

def weightedMatrix (edges : Ω → List (Option F × A)) : Matrix Ω F A :=
  of fun t => weightedRow (edges t)

theorem weightedRow_outside (es : List (Option F × A))
    (h : ∀ e ∈ es, e.1 = none) : weightedRow es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨_|c,w⟩
    · exact ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    · exact absurd (h _ (List.mem_cons_self)) (by simp)

theorem weightedRow_map (es : List (Option F × A)) (ρ : A →+* B) :
    ρ ∘ weightedRow es = weightedRow (es.map (Prod.map id ρ)) := by
  induction es with
  | nil => exact funext fun _ => map_zero ρ
  | cons e es ih =>
    rcases e with ⟨_|c,w⟩
    · exact ih
    · funext j
      have he := congrFun ih j
      by_cases hj : j = c
      · subst j
        simpa [weightedRow] using congrArg (ρ w + ·) he
      · simpa [weightedRow, Pi.single_eq_of_ne hj] using he

theorem weightedMatrix_map (edges : Ω → List (Option F × A)) (ρ : A →+* B) :
    (weightedMatrix edges).map ρ =
      weightedMatrix (fun t => (edges t).map (Prod.map id ρ)) := by
  ext t c
  exact congrFun (weightedRow_map (edges t) ρ) c

variable [Fintype F]

theorem weightedRow_apply (es : List (Option F × A)) (v : F → A) :
    weightedRow es ⬝ᵥ v = (es.map fun e => e.2 * e.1.elim 0 v).sum := by
  induction es with
  | nil => exact zero_dotProduct v
  | cons e es ih =>
    rcases e with ⟨_|c,w⟩
    · simp [weightedRow, ih]
    · simp [weightedRow, add_dotProduct, single_dotProduct, ih]

theorem weightedMatrix_mulVec (edges : Ω → List (Option F × A)) (v : F → A) (t : Ω) :
    (weightedMatrix edges *ᵥ v) t = ((edges t).map fun e => e.2 * e.1.elim 0 v).sum :=
  weightedRow_apply _ _

end Neighbors

namespace System

variable (D : System A F Ω Ψ I) (test : X → Ω) (sg : Y → Ψ)

/-- Restrict only the rows. All original support columns remain. -/
def restrictRows : System A F X Y I where
  extend := D.extend.submatrix test id
  sign := D.sign.submatrix sg id
  op i := (D.op i).submatrix test id
  coeff := D.coeff
  eig := D.eig

theorem restrictRows_map (ρ : A →+* B) :
    (D.restrictRows test sg).map ρ = (D.map ρ).restrictRows test sg := rfl

/-- Nonzero rows of each input matrix occur among the tests. -/
structure Covers : Prop where
  extend : ∀ t ∉ Set.range test, D.extend t = 0
  sign : ∀ t ∉ Set.range sg, D.sign t = 0
  op : ∀ i t, t ∉ Set.range test → D.op i t = 0

section FromNeighbors

variable [DecidableEq F] [DecidableEq Ω] (ι : F ↪ Ω)
  (signEdges : Ψ → List (Option F × A)) (opEdges : I → Ω → List (Option F × A))
  (w : F → A) (eig : I → A)

/-- A support system assembled directly from weighted adjacency lists. -/
def ofNeighbors : System A F Ω Ψ I where
  extend := extendZero A ι
  sign := weightedMatrix signEdges
  op i := weightedMatrix (opEdges i)
  coeff := w
  eig := eig

theorem ofNeighbors_map (ρ : A →+* B) :
    (ofNeighbors ι signEdges opEdges w eig).map ρ =
      ofNeighbors ι (fun t => (signEdges t).map (Prod.map id ρ))
        (fun i t => (opEdges i t).map (Prod.map id ρ)) (ρ ∘ w) (ρ ∘ eig) := by
  simp only [ofNeighbors, map, extendZero_map, weightedMatrix_map]

/-- It suffices to test the support and every row having a neighbor in
the support. This criterion is combinatorial and independent of weights. -/
theorem covers_of_neighbors
    (hsupp : ∀ c, ι c ∈ Set.range test)
    (hsign : ∀ t, ∀ e ∈ signEdges t, e.1 ≠ none → t ∈ Set.range sg)
    (hop : ∀ i t, ∀ e ∈ opEdges i t, e.1 ≠ none → t ∈ Set.range test) :
    (ofNeighbors ι signEdges opEdges w eig).Covers test sg := by
  constructor
  · intro t ht
    exact extendZero_outside ι t fun ⟨c, hc⟩ => ht (hc ▸ hsupp c)
  · intro t ht
    exact weightedRow_outside (signEdges t) fun e he => by_contra fun h => ht (hsign t e he h)
  · intro i t ht
    exact weightedRow_outside (opEdges i t) fun e he => by_contra fun h => ht (hop i t e he h)

end FromNeighbors

namespace Covers

variable {D : System A F Ω Ψ I} {test : X → Ω} {sg : Y → Ψ} (h : D.Covers test sg)

include h

/-- Changing coefficients preserves coverage, so the same tests may be
used at every prime power. -/
theorem map (ρ : A →+* B) : (D.map ρ).Covers test sg := by
  constructor
  · intro t ht
    funext c
    change ρ (D.extend t c) = 0
    rw [h.extend t ht]
    exact map_zero ρ
  · intro t ht
    funext c
    change ρ (D.sign t c) = 0
    rw [h.sign t ht]
    exact map_zero ρ
  · intro i t ht
    funext c
    change ρ (D.op i t c) = 0
    rw [h.op i t ht]
    exact map_zero ρ

omit h [CommRing A] in
private theorem sampled_iff {U V : Type*} (u : U → V) (a b : V → A)
    (hout : ∀ t ∉ Set.range u, a t = b t) :
    a ∘ u = b ∘ u ↔ a = b := by
  refine ⟨fun he => funext fun t => ?_, fun he => by rw [he]⟩
  by_cases ht : t ∈ Set.range u
  · obtain ⟨i, rfl⟩ := ht
    exact congrFun he i
  · exact hout t ht

variable [Fintype F]

theorem sign_iff (x : F → A) :
    (D.restrictRows test sg).frame.sign x = 0 ↔ D.frame.sign x = 0 := by
  refine sampled_iff sg (D.frame.sign x) 0 ?_
  intro t ht
  change D.sign t ⬝ᵥ x = 0
  rw [h.sign t ht, zero_dotProduct]

theorem extend_iff (x y : F → A) :
    (D.restrictRows test sg).frame.extend x = (D.restrictRows test sg).frame.extend y ↔
    D.frame.extend x = D.frame.extend y := by
  refine sampled_iff test (D.frame.extend x) (D.frame.extend y) ?_
  intro t ht
  change D.extend t ⬝ᵥ x = D.extend t ⬝ᵥ y
  rw [h.extend t ht, zero_dotProduct, zero_dotProduct]

theorem normalized_iff (f : F → A) :
    Support.Normalized (D.restrictRows test sg).frame f ↔ Support.Normalized D.frame f := by
  unfold Support.Normalized
  rw [h.sign_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  refine sampled_iff test (D.frame.op i f) (D.frame.eig i • D.frame.extend f) ?_
  intro t ht
  change D.op i t ⬝ᵥ f = D.eig i • (D.extend t ⬝ᵥ f)
  rw [h.op i t ht, h.extend t ht, zero_dotProduct, smul_zero]

theorem tangent_iff (f y : F → A) (a : I → A) :
    Support.Tangent (D.restrictRows test sg).frame f y a ↔ Support.Tangent D.frame f y a := by
  unfold Support.Tangent
  rw [h.sign_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  refine sampled_iff test (D.frame.op i y - D.frame.eig i • D.frame.extend y)
    (a i • D.frame.extend f) ?_
  intro t ht
  change D.op i t ⬝ᵥ y - D.eig i • (D.extend t ⬝ᵥ y) = a i • (D.extend t ⬝ᵥ f)
  rw [h.op i t ht, h.extend t ht, zero_dotProduct, zero_dotProduct, smul_zero, smul_zero, sub_zero]

theorem directions_eq (f : F → A) :
    Support.directions (D.restrictRows test sg).frame f = Support.directions D.frame f := by
  ext q
  exact h.tangent_iff f q.1 q.2

/-- The finite normalized matrix tests precisely the full system. -/
theorem main_iff (f : F → A) :
    (D.restrictRows test sg).main *ᵥ f = rhs A X Y I ↔ Support.Normalized D.frame f := by
  rw [System.normalized_iff, h.normalized_iff]

/-- The finite tangent matrix tests precisely the full system. -/
theorem kernel_iff [DecidableEq I] [Fintype I] (f : F → A) (z : F ⊕ I → A) :
    z ∈ CRT.solution ((D.restrictRows test sg).tangent f) ↔
      Support.Tangent D.frame f (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  rw [System.tangent_iff, h.tangent_iff]

/-- A realization for all rows restricts to any covering tests. In
particular the constant-term condition is transferred on the entire
sign subspace. -/
def realization {R T S : Type*} [CommRing R] [CommRing T] [Algebra R T] [Algebra R A]
    [AddCommGroup S] [Module A S] [Module T S]
    {w : S →ₗ[A] A} {χ : T →ₐ[R] A} {v : I → T}
    (E : Support.Realization D.frame w χ v) :
    Support.Realization (D.restrictRows test sg).frame w χ v where
  incl := E.incl
  injective := E.injective
  extended := fun x y he => E.extended ((h.extend_iff x y).mp he)
  sign := fun f => (h.sign_iff _).mpr (E.sign f)
  coeff := E.coeff
  eigenvalues := E.eigenvalues
  action := fun i f => congrArg (fun a => a ∘ test) (E.action i f)
  killer := by
    obtain ⟨i, j, hu, hk⟩ := E.killer
    refine ⟨i, j, hu, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := hk x ((h.sign_iff x).mp hx)
    exact ⟨y, congrArg (fun a => a ∘ test) hy⟩

end Covers

end System

end BinaryHecke.Sparse
