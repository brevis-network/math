import BinaryHecke.Anti
import BinaryHecke.Ordinary
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Anti-rational lifts on an ordinary binary Weierstrass model

A trace-zero Artin-Schreier equation in a finite binary field is solved
using one element of trace one. Every base-field abscissa then lifts to
an affine point over any even extension. For abstract point data it
suffices to give the elementary Weierstrass equation, coordinate
Frobenius law, and realization of affine points.
-/

namespace BinaryHecke.Anti

open Finset Orbit

variable {E K : Type*} [AddCommGroup E] [Field K] [CharP K 2] {q d k n : ℕ}

section Trace

/-- A binary trace-one element exists, by the polynomial root bound. -/
theorem trace_one [Fintype K] (hc : Fintype.card K = 2^n) :
    ∃ c : K, tr n c = 1 := by
  classical
  have hn : 0 < n := by
    by_contra! h
    have ho := Fintype.one_lt_card (α := K)
    rw [hc,Nat.eq_zero_of_le_zero h,pow_zero] at ho
    omega
  let P := ∑ i ∈ range n, (Polynomial.X : Polynomial K) ^ (2^i)
  have hcoeff : P.coeff 1 = 1 := by
    unfold P
    rw [Polynomial.finsetSum_coeff, sum_eq_single_of_mem 0 (mem_range.mpr hn)]
    · simp
    · intro i _ hi
      rw [Polynomial.coeff_X_pow, if_neg (by
        intro he
        have hd := Nat.pow_eq_one.mp he.symm
        omega)]
  have hnz : P ≠ 0 := by
    intro h
    rw [h, Polynomial.coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  have hdeg : P.natDegree < Fintype.card K := by
    rw [hc]
    apply lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show n-1<n by omega))
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right (by decide) (by have := mem_range.mp hi; omega)
  by_contra! h
  have hroot : (univ : Finset K).val ⊆ P.roots := by
    intro c _
    apply (Polynomial.mem_roots hnz).mpr
    have hf : c^(2^n) = c := by rw [← hc]; exact FiniteField.pow_card _
    have ht := (tr_bit hf).resolve_right (h c)
    change P.eval c = 0
    simpa only [P, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, tr] using ht
  have hn' := Polynomial.card_le_degree_of_subset_roots hroot
  rw [card_univ] at hn'
  omega

omit [CharP K 2] in
private theorem tr_succ (a : K) (i : ℕ) : tr (i+1) a = tr i a + a^(2^i) :=
  sum_range_succ _ _

private theorem tr_succ_sq (a : K) (i : ℕ) : tr (i+1) a = (tr i a)^2 + a := by
  have ht := tr_sq_add i a
  rw [tr_add, ← tr_sq] at ht
  rw [tr_succ]
  grind

/-- Explicit additive equation solver, given the trace-one scalar. -/
def sectionAS (n : ℕ) (c a : K) : K :=
  ∑ i ∈ range n, c^(2^i) * tr i a

private theorem sectionAS_aux (c a : K) (n : ℕ) :
    sectionAS n c a ^ 2 + sectionAS n c a =
      tr n a * c^(2^n) + a * (tr n c)^2 := by
  induction n with
  | zero => simp [sectionAS, tr]
  | succ n ih =>
    rw [sectionAS, sum_range_succ, ← sectionAS, tr_succ_sq a n, tr_succ c n,
      pow_succ (2:ℕ) n, pow_mul c]
    grind

theorem sectionAS_spec {a c : K} (ha : tr n a = 0) (hc : tr n c = 1) :
    sectionAS n c a ^ 2 + sectionAS n c a = a := by
  rw [sectionAS_aux, ha, hc, zero_mul, one_pow, mul_one, zero_add]

/-- Base-field values have absolute trace zero in an extension of
even degree. -/
theorem tr_even {a : K} (hd : Even d) (ha : a^(2^k) = a) : tr (k*d) a = 0 := by
  obtain ⟨r,hr⟩ := hd
  have hf : a^(2^(k*r)) = a := by rw [pow_mul]; exact fixed_iter ha r
  rw [hr, mul_add, ← two_mul (k*r), tr_double, hf, CharTwo.add_self_eq_zero]
  simp [tr]

end Trace


section Affine

variable {A C z : K}

/-- Every nonzero base-field abscissa has an ordinate in the ambient
field of even relative degree. -/
theorem exists_ordinate [Fintype K]
    (hcard : Fintype.card K = q^d) (hq : q=2^k) (hd : Even d)
    (hA : A^q = A) (hC : C^q = C) (hz : z^q = z) (hn : z ≠ 0) :
    ∃ y : K, y^2 + z*y = z^3 + A*z^2 + C^2 := by
  let a := z + A + (C/z)^2
  have ha : a^(2^k) = a := by
    unfold a
    rw [add_pow_char_pow, add_pow_char_pow, pow_right_comm (C/z) 2, div_pow,
      ← hq, hz, hA, hC]
  have hc : Fintype.card K = 2^(k*d) := by rw [pow_mul,← hq,hcard]
  obtain ⟨c,hc'⟩ := trace_one hc
  let b := sectionAS (k*d) c a
  have hb : b^2+b=a := sectionAS_spec (tr_even hd ha) hc'
  refine ⟨z*b, ?_⟩
  calc
    _ = z^2 * (b^2+b) := by ring
    _ = z^3 + A*z^2 + C^2 := by rw [hb]; unfold a; field_simp

/-- Discharge the lifting and rationality hypotheses on the ordinary
model. The only remaining geometric inputs are its coordinate laws. -/
theorem Ordinary.curve [Fintype K] {D : Elliptic.Data q d E K}
    (W : Ordinary D A C) (hcard : Fintype.card K = q^d)
    (hq : q=2^k) (hd : Even d) (hA : A^q = A) (hC : C^q = C) :
    Curve D A C where
  lift z hn hz := by
    obtain ⟨y,hy⟩ := exists_ordinate hcard hq hd hA hC hz hn
    obtain ⟨V,hV,hx,_⟩ := W.realize z y hn hy
    exact ⟨V,hV,hx⟩
  rational V hV hπ := ⟨W.y V, by rw [← W.coord V hV,hπ], W.affine V hV⟩

end Affine

end BinaryHecke.Anti
