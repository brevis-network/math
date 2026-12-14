import BinaryLog.Parameters
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Separating two orbits by a scalar

For a list of `d` distinct nonzero points, at most `d²` scalar values
can cause a collision between the original list and the scaled one.
The norm from a field of size `q²` supplies enough distinct fixed scalars.
The proof uses the root bound for a single polynomial and does not require
a chosen generator of the multiplicative group.
-/

open Polynomial Finset

namespace BinaryLog

variable {I K : Type*} [Field I] [Field K] [Fintype I] {q d : ℕ}

/-- A nonzero polynomial of small degree cannot vanish on the whole image. -/
theorem exists_eval_ne_zero_on_image (e : I →+* K) (P : K[X]) (hP : P ≠ 0)
    (hdeg : P.natDegree < Fintype.card I) :
    ∃ y : I, P.eval (e y) ≠ 0 := by
  classical
  by_contra! hz
  have h : (univ.image e).val ⊆ P.roots := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact (mem_roots hP).mpr (hz y)
  have hc := card_le_degree_of_subset_roots h
  rw [Finset.card_image_of_injective _ e.injective, card_univ] at hc
  exact hdeg.not_ge hc

/-- A norm in the quadratic field avoiding all prescribed forbidden values. -/
theorem avoid_ratios {ι : Type*} [Fintype ι] (e : I →+* K) (r : ι → K)
    (hcard : Fintype.card I = q^2)
    (hsmall : 1 + Fintype.card ι * (q+1) < q^2) :
    ∃ u : I, u^q = u ∧ e u ≠ 0 ∧ ∀ i, e u ≠ r i := by
  let f : ι → K[X] := fun i => X ^ (q+1) - C (r i)
  let P : K[X] := X * ∏ i, f i
  have hP : P ≠ 0 :=
    mul_ne_zero X_ne_zero (prod_ne_zero_iff.mpr fun i _ => X_pow_sub_C_ne_zero (by omega) _)
  have hdeg : P.natDegree < Fintype.card I := by
    rw [hcard]
    refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add
      natDegree_X.le ((natDegree_prod_le _ _).trans ?_))) hsmall
    simp [f]
  obtain ⟨y,hy⟩ := exists_eval_ne_zero_on_image e P hP hdeg
  unfold P at hy
  rw [eval_mul, eval_X, eval_prod] at hy
  obtain ⟨hy0,hprod⟩ := mul_ne_zero_iff.mp hy
  refine ⟨y^(q+1), ?_, ?_, ?_⟩
  · rw [← pow_mul, add_mul, one_mul, ← pow_two, pow_add, ← hcard,
      FiniteField.pow_card, pow_succ', mul_comm]
  · rw [map_pow]
    exact pow_ne_zero _ hy0
  · intro i
    have hi := prod_ne_zero_iff.mp hprod i (mem_univ i)
    rw [map_pow]
    simpa [f, eval_sub, eval_pow, eval_X, eval_C, sub_ne_zero] using hi

/-- The first and third members of the orbit differ, excluding every
element of the quadratic field. -/
theorem outside_quadratic (e : I →+* K) (α : K) (hcard : Fintype.card I = q^2)
    (hd : 3 ≤ d) (hα : Function.Injective fun i : Fin d => α ^ (q ^ i.val)) :
    ∀ z : I, α ≠ e z := by
  intro z he
  have hpow : α ^ (q^2) = α := by
    rw [he, ← map_pow, ← hcard, FiniteField.pow_card]
  have hz : (⟨2, by omega⟩ : Fin d) = ⟨0, by omega⟩ := hα (by simpa using hpow)
  exact (by decide : (2:ℕ) ≠ 0) (congrArg Fin.val hz)

theorem normBase_nonzero (e : I →+* K) (α : K) (hcard : Fintype.card I = q^2)
    (hd : 3 ≤ d) (hα : Function.Injective fun i : Fin d => α ^ (q ^ i.val)) :
    ∀ z, normBase q e α z ≠ 0 := by
  have h (z : I) : 1 + α * e z ≠ 0 := by
    intro hz
    have h0 : e z ≠ 0 := by
      intro he
      simp [he] at hz
    apply outside_quadratic e α hcard hd hα (-1 / z)
    rw [map_div₀, map_neg, map_one]
    exact (eq_div_iff h0).mpr (eq_neg_of_add_eq_zero_right hz)
  intro z
  unfold normBase
  rw [← map_pow]
  exact mul_ne_zero (h z) (h (z^q))

/-- Choosing the auxiliary scalar by enumeration is sufficient. -/
theorem choose_scalar (K I : Type*) [Field K] [Field I] [Fintype I] {q d : ℕ}
    (e : I →+* K) (α : K) (hcard : Fintype.card I = q^2)
    (hd : 3 ≤ d) (hq : 256*d^2 ≤ q)
    (hα : Function.Injective fun i : Fin d => α ^ (q ^ i.val)) :
    ∃ u : I, u^q=u ∧ Function.Injective (orbit q d e α u) ∧
      (∀ i, orbit q d e α u i ≠ 0) ∧ (∀ z, normBase q e α z ≠ 0) := by
  let A : Fin d → K := fun i => α ^ (q ^ i.val)
  have hα0 : α ≠ 0 := by simpa using outside_quadratic e α hcard hd hα 0
  have hA (i : Fin d) : A i ≠ 0 := pow_ne_zero _ hα0
  have hc : 1 + Fintype.card (Fin d × Fin d) * (q+1) < q^2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have ht : d*d + 2 ≤ q := by nlinarith
    nlinarith [Nat.mul_le_mul_right (q+1) ht]
  obtain ⟨u,hu,hu0,havoid⟩ :=
    avoid_ratios e (fun ij : Fin d × Fin d => A ij.2 / A ij.1) hcard hc
  have hsep (i j : Fin d) : e u * A i ≠ A j := fun he =>
    havoid (i,j) ((eq_div_iff (hA i)).mpr he)
  refine ⟨u,hu,?_,?_,normBase_nonzero e α hcard hd hα⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ he
    cases b <;> cases c <;> simp only [orbit, Bool.false_eq_true, ↓reduceIte,
      one_mul, Prod.mk.injEq, and_true] at he ⊢
    · exact hα he
    · exact (hsep j i he.symm).elim
    · exact (hsep i j he).elim
    · exact hα (mul_left_cancel₀ hu0 he)
  · intro i
    unfold orbit
    exact mul_ne_zero (by split; exact hu0; exact one_ne_zero) (hA i.1)

end BinaryLog
