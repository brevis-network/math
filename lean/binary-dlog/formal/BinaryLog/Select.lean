import BinaryLog.Scalar
import Mathlib.Algebra.CharP.Reduced
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# A bounded deterministic search for a separating element

Given the field embedding and a spanning list of length `r`, try
`∑ i, B i * u^i` at the `q` possible scalars. At most
`(r - 1) * (d - 1)` parameters can lead to a short Frobenius orbit.
For a basis `r = d`, this is strictly less than `q` in the advertised range.
Nothing here assumes that a primitive element has been provided.
-/

open Polynomial Finset

namespace BinaryLog.Select

noncomputable section

variable {F K : Type*} [Field F] [Field K] [Fintype F] {q k d r : ℕ}

/-- Candidate determined by a scalar in the small field. -/
def candidate (e : F →+* K) (B : Fin r → K) (u : F) : K :=
  ∑ i, B i * e (u ^ i.val)

/-- The polynomial detecting fixed points of the `j`th Frobenius iterate. -/
def test (B : Fin r → K) (q j : ℕ) : K[X] :=
  ∑ i : Fin r, C ((B i)^(q^j) - B i) * X^i.val

theorem test_degree (B : Fin r → K) (q j : ℕ) :
    (test B q j).natDegree ≤ r - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

theorem test_coeff (B : Fin r → K) (q j : ℕ) (i : Fin r) :
    (test B q j).coeff i.val = (B i)^(q^j) - B i := by
  rw [test, finsetSum_coeff, sum_eq_single_of_mem i (mem_univ _)]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro i' _ hne
    rw [coeff_C_mul_X_pow, if_neg (fun h => hne (Fin.ext h.symm))]

variable [CharP K 2]

theorem combination_pow (e : F →+* K) (B : Fin r → K) (c : Fin r → F)
    (hq : q = 2^k) (hF : Fintype.card F = q) (j : ℕ) :
    (∑ i, B i * e (c i)) ^ (q^j) = ∑ i, (B i)^(q^j) * e (c i) := by
  have hi : q^j = 2^(k*j) := by rw [hq, pow_mul]
  rw [hi, ← iterateFrobenius_def, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterateFrobenius_def, mul_pow, ← hi, ← map_pow, ← hF, FiniteField.pow_card_pow]

theorem test_eval (e : F →+* K) (B : Fin r → K) (u : F)
    (hq : q = 2^k) (hF : Fintype.card F = q) (j : ℕ) :
    (test B q j).eval (e u) =
      (candidate e B u)^(q^j) - candidate e B u := by
  rw [test, eval_finsetSum, candidate, combination_pow e B _ hq hF, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, map_pow, sub_mul]

theorem test_ne_zero [Fintype K] (e : F →+* K) (B : Fin r → K)
    (hB : ∀ x : K, ∃ c : Fin r → F, ∑ i, B i * e (c i) = x)
    (hq : q = 2^k) (hF : Fintype.card F = q) (hK : Fintype.card K = q^d)
    {j : ℕ} (hj : 0 < j) (hjd : j < d) :
    test B q j ≠ 0 := by
  intro hz
  have hfixed (i : Fin r) : (B i)^(q^j) = B i := by
    apply sub_eq_zero.mp
    rw [← test_coeff, hz, coeff_zero]
  have hq1 : 1 < q := hF ▸ Fintype.one_lt_card
  have hpow : 1 < q^j := Nat.one_lt_pow hj.ne' hq1
  have hdeg : (X^(q^j) - X : K[X]).natDegree < Fintype.card K := by
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq K hpow, hK]
    exact Nat.pow_lt_pow_right hq1 hjd
  obtain ⟨x,hx⟩ := exists_eval_ne_zero_on_image (RingHom.id K) _
    (FiniteField.X_pow_card_sub_X_ne_zero K hpow) hdeg
  obtain ⟨c,rfl⟩ := hB x
  apply hx
  rw [RingHom.id_apply, eval_sub, eval_pow, eval_X, combination_pow e B c hq hF j]
  simp only [hfixed, sub_self]

/-- It suffices to test collisions with the initial point. -/
theorem injective_of_avoids (x : K) (hq : q = 2^k)
    (h : ∀ j : ℕ, 0 < j → j < d → x^(q^j) ≠ x) :
    Function.Injective (fun i : Fin d => x ^ (q^i.val)) := by
  have hne (i j : Fin d) (hij : i < j) : x^(q^i.val) ≠ x^(q^j.val) := by
    intro he
    have hlt : i.val < j.val := hij
    apply h (j.val - i.val) (by omega) (by omega)
    apply iterateFrobenius_inj K 2 (k*i.val)
    rw [iterateFrobenius_def, iterateFrobenius_def, pow_mul 2, ← hq,
      ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
    exact he.symm
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hne i j hij he).elim
  · exact hij
  · exact (hne j i hij he.symm).elim

/-- Among the `q` concrete candidates, at least one has full orbit. -/
theorem choose_full_orbit [Fintype K] (e : F →+* K) (B : Fin r → K)
    (hB : ∀ x : K, ∃ c : Fin r → F, ∑ i, B i * e (c i) = x)
    (hq : q = 2^k) (hF : Fintype.card F = q) (hK : Fintype.card K = q^d)
    (hsmall : (d-1) * (r-1) < q) :
    ∃ u : F, Function.Injective (fun i : Fin d => (candidate e B u) ^ (q^i.val)) := by
  let W := ∏ j : Fin (d-1), test B q (j.val+1)
  have hW : W ≠ 0 := by
    exact prod_ne_zero_iff.mpr fun j _ => test_ne_zero e B hB hq hF hK (by omega) (by omega)
  have hdeg : W.natDegree < Fintype.card F := by
    refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
    rw [hF]
    refine lt_of_le_of_lt ?_ hsmall
    simpa using (sum_le_card_nsmul univ (fun j : Fin (d-1) => (test B q (j.val+1)).natDegree)
      (r-1) (fun _ _ => test_degree _ _ _))
  obtain ⟨u,hu⟩ := exists_eval_ne_zero_on_image e W hW hdeg
  unfold W at hu
  rw [eval_prod] at hu
  refine ⟨u, injective_of_avoids _ hq ?_⟩
  intro j hj hjd he
  let i : Fin (d-1) := ⟨j-1,by omega⟩
  have htest := prod_ne_zero_iff.mp hu i (mem_univ _)
  rw [test_eval e B u hq hF, show i.val + 1 = j by dsimp [i]; omega, he, sub_self] at htest
  exact htest rfl

/-- In particular an arbitrary known basis gives the required candidates. -/
theorem choose_from_basis [Fintype K] [Algebra F K] (B : Module.Basis (Fin d) F K)
    (hq : q = 2^k) (hF : Fintype.card F = q) (hK : Fintype.card K = q^d)
    (hsize : 256*d^2 ≤ q) :
    ∃ u : F, Function.Injective (fun i : Fin d =>
      (candidate (algebraMap F K) B u) ^ (q^i.val)) := by
  refine choose_full_orbit (algebraMap F K) B ?_ hq hF hK ?_
  · intro x
    refine ⟨fun i => B.repr x i, ?_⟩
    simpa only [Algebra.smul_def, mul_comm] using B.sum_repr x
  · have hq1 : 1 < q := hF ▸ Fintype.one_lt_card
    have hd : (d-1) * (d-1) ≤ d^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)
    omega

end

end BinaryLog.Select
