import BinaryHecke.SparseBridge
import BinaryKummer.Presentation
import BinaryLog.Linear

/-!
# Two solves over the composite coefficient ring

A free cyclic kernel has a solution whose entries admit a Bézout
combination equal to one. Conversely, such a combination certifies
that its solution generates the whole kernel. This connects a solver
using only rows modulo `L` to the local derivations.
-/

namespace BinaryHecke

open Matrix

namespace LinearSolve

open BinaryKummer.Presentation

variable {L : ℕ} {I J : Type*} [Fintype I]

omit [Fintype I] in
/-- A free cyclic submodule generator is primitive in the ambient vector
space over the residue ring. -/
theorem primitive_of_generator {P : Submodule (ZMod L) (I → ZMod L)}
    (e : P ≃ₗ[ZMod L] ZMod L) (x : P) (hx : CRT.Generates L x) :
    Primitive x.val := by
  intro r hr
  have hz : (r : ZMod L) • x = 0 := by
    apply Subtype.ext
    funext i
    exact (mul_comm _ _).trans (hr i)
  have hu := (CRT.generates_iff e x).mp hx
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  apply hu.mul_right_cancel
  rw [zero_mul, ← smul_eq_mul, ← map_smul, hz, map_zero]

/-- The Bézout certificate gives a unit coordinate in any basis. -/
theorem generator_of_certificate {P : Submodule (ZMod L) (I → ZMod L)}
    (e : P ≃ₗ[ZMod L] ZMod L) (x : P) (w : I → ZMod L) (hw : w ⬝ᵥ x.val = 1) :
    CRT.Generates L x := by
  have hx : e x • e.symm 1 = x := by
    apply e.injective
    rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
  apply (CRT.generates_iff e x).mpr
  apply IsUnit.of_mul_eq_one (w ⬝ᵥ (e.symm 1).val)
  rw [← smul_eq_mul, ← dotProduct_smul]
  change w ⬝ᵥ (e x • e.symm 1).val = 1
  rw [hx, hw]

variable [NeZero L]

theorem generator_iff_certificate {P : Submodule (ZMod L) (I → ZMod L)}
    (e : P ≃ₗ[ZMod L] ZMod L) (x : P) :
    CRT.Generates L x ↔ ∃ w : I → ZMod L, w ⬝ᵥ x.val = 1 := by
  refine ⟨fun hx => ?_, fun ⟨w, hw⟩ => generator_of_certificate e x w hw⟩
  exact (primitive_iff_surjective x.val).mp (primitive_of_generator e x hx) 1

/-- Existence in the exact form required by the homogeneous solver. -/
theorem exists_certificate (M : Matrix J I (ZMod L))
    (h : Nonempty (CRT.solution M ≃ₗ[ZMod L] ZMod L)) :
    ∃ x w : I → ZMod L, (∀ j, M j ⬝ᵥ x = 0) ∧ w ⬝ᵥ x = 1 := by
  obtain ⟨x, hx⟩ := CRT.exists_generator h
  obtain ⟨e⟩ := h
  obtain ⟨w, hw⟩ := (generator_iff_certificate e x).mp hx
  have hz : M *ᵥ x.val = 0 := x.property
  exact ⟨x.val, w, fun j => congrFun hz j, hw⟩

end LinearSolve

namespace Sparse.System

variable {L : ℕ} {F X Y I : Type*} [Fintype F] [Fintype I] [DecidableEq I]
  (D : System (ZMod L) F X Y I)

/-- Output vector, tangent vector including scalar columns, and Bézout row. -/
abbrev Output (L : ℕ) (F I : Type*) :=
  (F → ZMod L) × (F ⊕ I → ZMod L) × (F ⊕ I → ZMod L)

/-- Verifiable equations together with the resulting generator property. -/
structure Correct (r : Output L F I) : Prop where
  eigen : D.main *ᵥ r.1 = rhs (ZMod L) X Y I
  kernel : r.2.1 ∈ CRT.solution (D.tangent r.1)
  bezout : r.2.2 ⬝ᵥ r.2.1 = 1
  generates : CRT.Generates L (⟨r.2.1, kernel⟩ : CRT.solution (D.tangent r.1))

/-- The actual returned tangent vector in the kernel. -/
def Correct.generator {D : System (ZMod L) F X Y I} {r : Output L F I} (h : D.Correct r) :
    CRT.solution (D.tangent r.1) := ⟨r.2.1, h.kernel⟩

/-- Enumerate the support columns followed by the scalar columns. -/
def tangentColumns (cols : List F) (ops : List I) : List (F ⊕ I) :=
  cols.map Sum.inl ++ ops.map Sum.inr

omit [Fintype F] [Fintype I] [DecidableEq I] in
theorem tangentColumns_complete {cols : List F} {ops : List I}
    (hc : ∀ c, c ∈ cols) (hi : ∀ i, i ∈ ops) : ∀ j, j ∈ tangentColumns cols ops := by
  rintro (c|i)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc c, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨i, hi i, rfl⟩)

omit [Fintype F] [Fintype I] [DecidableEq I] in
@[simp] theorem tangentColumns_length (cols : List F) (ops : List I) :
    (tangentColumns cols ops).length = cols.length + ops.length := by
  simp [tangentColumns]

/-- Construct all rows from the separate lists of operator tests, sign
tests and operators. -/
def testRows (tests : List X) (signs : List Y) (ops : List I) : List (Row X Y I) :=
  none :: (signs.map fun y => some (.inl y)) ++
    ((ops.product tests).map fun p => some (.inr p))

omit [Fintype I] [DecidableEq I] in
theorem testRows_complete {tests : List X} {signs : List Y} {ops : List I}
    (ht : ∀ t, t ∈ tests) (hs : ∀ s, s ∈ signs) (hi : ∀ i, i ∈ ops) :
    ∀ r, r ∈ testRows tests signs ops := by
  rintro (_|s|⟨i,t⟩)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨s, hs s, rfl⟩))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(i,t), List.mem_product.mpr ⟨hi i, ht t⟩, rfl⟩))

omit [Fintype I] [DecidableEq I] in
@[simp] theorem testRows_length (tests : List X) (signs : List Y) (ops : List I) :
    (testRows tests signs ops).length = signs.length + ops.length * tests.length + 1 := by
  simp [testRows]
  exact List.length_product ops tests

variable [NeZero L] (h : ∀ p : L.primeFactors, (D.map (CRT.red p)).LocalInputs)

include h

omit [Fintype I] [DecidableEq I] in
/-- The normalized system has a unique solution over the full modulus. -/
theorem affine_input :
    ∃! f : F → ZMod L, ∀ j, D.main j ⬝ᵥ f = rhs (ZMod L) X Y I j := by
  obtain ⟨f, hf, hu⟩ := D.unique_solution (fun p => (h p).1)
  exact ⟨f, fun j => congrFun hf j, fun g hg => hu g (funext hg)⟩

theorem tangent_free (f : F → ZMod L) (hf : D.main *ᵥ f = rhs (ZMod L) X Y I) :
    Nonempty (CRT.solution (D.tangent f) ≃ₗ[ZMod L] ZMod L) :=
  D.matrix_rank_one f (fun p => (h p).2 _ (D.normalized_at_prime f hf p))

theorem tangent_input (f : F → ZMod L) (hf : D.main *ᵥ f = rhs (ZMod L) X Y I) :
    ∃ x w : F ⊕ I → ZMod L, (∀ j, D.tangent f j ⬝ᵥ x = 0) ∧ w ⬝ᵥ x = 1 :=
  LinearSolve.exists_certificate _ (D.tangent_free h f hf)

/-- Every solver result obeying these three equations is certified.
No choice of a basis from a prime-power decomposition is needed. -/
theorem correct_of_equations (r : Output L F I)
    (hf : D.main *ᵥ r.1 = rhs (ZMod L) X Y I)
    (hz : ∀ j, D.tangent r.1 j ⬝ᵥ r.2.1 = 0)
    (hw : r.2.2 ⬝ᵥ r.2.1 = 1) : D.Correct r := by
  have hk : r.2.1 ∈ CRT.solution (D.tangent r.1) := funext hz
  obtain ⟨e⟩ := D.tangent_free h r.1 hf
  exact ⟨hf, hk, hw, LinearSolve.generator_of_certificate e _ r.2.2 hw⟩

omit h in
/-- Each returned scalar is the exact local derivative of a generator,
after reduction of the single returned vector. -/
theorem Correct.global_derivation {D : System (ZMod L) F X Y I} {r : Output L F I}
    (hr : D.Correct r) (p : L.primeFactors)
    {R T S : Type*} [CommRing R] [CommRing T] [Algebra R T]
    [AddCommGroup S] [Module R S] [Module T S] [IsScalarTower R T S]
    [Algebra R (ZMod (CRT.modN p))] [Module (ZMod (CRT.modN p)) S]
    [SMulCommClass T (ZMod (CRT.modN p)) S] [IsScalarTower R (ZMod (CRT.modN p)) S]
    {w : S →ₗ[ZMod (CRT.modN p)] ZMod (CRT.modN p)} {v : I → T}
    {χ : T →ₐ[R] ZMod (CRT.modN p)}
    (E : Support.Realization (D.map (CRT.red p)).frame w χ v)
    (hp : Function.Bijective (Duality.pair R T w))
    (hv : Algebra.adjoin R (Set.range v) = ⊤) :
    ∃ δ : Duality.derivations χ, CRT.Generates (CRT.modN p) δ ∧
      ∀ i, δ.val (v i) = CRT.red p (r.2.1 (.inr i)) :=
  D.global_derivation p E hp hv r.1 hr.eigen hr.generator hr.generates

variable [DecidableEq F]

/-- Run the two elimination routines. No prime factorization or local
realization appears in this computation. -/
def run (rows : List (Row X Y I)) (cols : List F) (ops : List I) : Output L F I :=
  let f := BinaryLog.Linear.solveAffine D.main (rhs (ZMod L) X Y I) rows cols
  (f, BinaryLog.Linear.solve (D.tangent f) rows (tangentColumns cols ops))

/-- With complete lists of rows and columns the computed result satisfies
the normalized system and generates its tangent kernel. -/
theorem run_correct (rows : List (Row X Y I)) (cols : List F) (ops : List I)
    (hr : ∀ r, r ∈ rows) (hc : ∀ c, c ∈ cols) (hi : ∀ i, i ∈ ops) :
    D.Correct (D.run rows cols ops) := by
  let f := BinaryLog.Linear.solveAffine D.main (rhs (ZMod L) X Y I) rows cols
  have hf : D.main *ᵥ f = rhs (ZMod L) X Y I :=
    funext (BinaryLog.Linear.solveAffine_correct D.main _ rows cols hr hc
      (D.affine_input h).exists)
  have ht := BinaryLog.Linear.solve_correct (D.tangent f) rows (tangentColumns cols ops)
    hr (tangentColumns_complete hc hi) (D.tangent_input h f hf)
  exact D.correct_of_equations h _ hf ht.1 ht.2

/-- The row and column lists may be constructed separately, including
all one-step operator tests and all specified sign conditions. -/
theorem run_lists_correct (tests : List X) (signs : List Y) (cols : List F) (ops : List I)
    (ht : ∀ t, t ∈ tests) (hs : ∀ s, s ∈ signs) (hc : ∀ c, c ∈ cols) (hi : ∀ i, i ∈ ops) :
    D.Correct (D.run (testRows tests signs ops) cols ops) :=
  D.run_correct h _ cols ops (testRows_complete ht hs hi) hc hi

end Sparse.System

end BinaryHecke
