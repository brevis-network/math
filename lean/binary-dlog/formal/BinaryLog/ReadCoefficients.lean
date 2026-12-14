import BinaryLog.ScalarSolve
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div

/-!
# Coefficient search and root multiplicities without polynomial oracles

Use the known row and column indices to read the coefficient vector.
The multiplicity at a point is the first nonzero Taylor coefficient.
Each Taylor coefficient is computed by a finite binomial sum, with
the binomial coefficient reduced modulo two before entering the field.
-/

namespace BinaryLog.Reconstruct.ScalarSystem

open Polynomial

variable {K : Type*} [Field K] {q m n N : ℕ}

/-- Search the finite list of positions for one reading the given coefficient. -/
def readAt (A : Samples q → Square K m) (s : ℕ) : K :=
  let test := fun z : Col q m =>
    decide (q*(z.2.2.val+1) = s + (z.2.1.val+1+z.1.val))
  match (cols q m).find? test with
  | some z => A z.1 z.2.1 z.2.2
  | none => 0

theorem readAt_sample (p : ℕ → K) (hm : 3 ≤ m) (hq : 3 ≤ q)
    {s : ℕ} (hs : s + 1 < q*m) : readAt (sample p q m) s = p s := by
  obtain ⟨u,i,j,h⟩ := coefficient_index hm hq hs
  let test := fun z : Col q m =>
    decide (q*(z.2.2.val+1) = s + (z.2.1.val+1+z.1.val))
  have ht : ((cols q m).find? test).isSome = true :=
    List.find?_isSome.mpr ⟨(u,i,j),mem_cols _,decide_eq_true h⟩
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp ht
  have he := List.find?_some hz
  unfold test at hz he
  simp only [readAt,hz]
  exact sample_reads p (of_decide_eq_true he)

/-- Taylor coefficient of index `k` at `x`. -/
def taylorAt (c : Fin N → K) (x : K) (k : ℕ) : K :=
  ∑ i : Fin N, (((Nat.fast_choose i.val k % 2 : ℕ) : K) * c i) * x^(i.val-k)

private theorem binomial_cast [CharP K 2] (i k : ℕ) :
    ((Nat.fast_choose i k % 2 : ℕ) : K) = i.choose k := by
  rw [← Nat.choose_eq_fast_choose]
  have h := congrArg (fun u : ℕ => (u : K)) (Nat.mod_add_div (i.choose k) 2)
  simpa only [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero K 2,zero_mul,add_zero] using h

theorem taylorAt_coeff [CharP K 2] (P : K[X]) (hP : P.natDegree < N) (x : K) (k : ℕ) :
    taylorAt (fun i : Fin N => P.coeff i.val) x k = (taylor x P).coeff k := by
  have hs : P = ∑ i : Fin N, monomial i.val (P.coeff i.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (P.coeff i))]
    exact P.as_sum_range' N hP
  rw [taylor_coeff]
  conv_rhs => rw [hs,map_sum,eval_finsetSum]
  simp only [taylorAt,binomial_cast,hasseDeriv_monomial,eval_monomial]

private theorem first_nonzero (P : K[X]) (hp : P ≠ 0) (x : K) :
    (taylor x P).coeff (P.rootMultiplicity x) ≠ 0 ∧
      ∀ i < P.rootMultiplicity x, (taylor x P).coeff i = 0 := by
  let d := P.rootMultiplicity x
  let Q := P /ₘ (X - C x)^d
  have hP : taylor x P = X^d * taylor x Q := by
    have he : (X - C x)^d * Q = P := P.pow_mul_divByMonic_rootMultiplicity_eq x
    rw [← he,taylor_apply,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
    rfl
  change (taylor x P).coeff d ≠ 0 ∧ ∀ i < d, (taylor x P).coeff i = 0
  rw [hP]
  constructor
  · rw [coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,taylor_coeff_zero]
    exact eval_divByMonic_pow_rootMultiplicity_ne_zero _ hp
  · intro i hi
    rw [coeff_X_pow_mul',if_neg hi.not_ge]

variable [DecidableEq K]

/-- Return zero when the supplied coefficient vector is zero. -/
def multAt (c : Fin N → K) (x : K) : ℕ :=
  let indices := (Finset.range N).filter fun k => taylorAt c x k ≠ 0
  if h : indices.Nonempty then indices.min' h else 0

theorem multAt_lt (c : Fin N → K) (x : K) (hn : 0 < N) : multAt c x < N := by
  dsimp only [multAt]
  split
  next h => exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  next => exact hn

theorem multAt_coeff [CharP K 2] (P : K[X]) (hP : P.natDegree < N) (x : K) :
    multAt (fun i : Fin N => P.coeff i.val) x = P.rootMultiplicity x := by
  obtain rfl | hp := eq_or_ne P 0
  · simp [multAt,taylorAt]
  obtain ⟨hne,hzero⟩ := first_nonzero P hp x
  have hl := natDegree_le_of_dvd (P.pow_rootMultiplicity_dvd x) hp
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hl
  let indices := (Finset.range N).filter fun k =>
    taylorAt (fun i : Fin N => P.coeff i.val) x k ≠ 0
  have hi : P.rootMultiplicity x ∈ indices := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (hl.trans_lt hP),by rw [taylorAt_coeff P hP]; exact hne⟩
  have he : indices.Nonempty := ⟨_,hi⟩
  change (if h : indices.Nonempty then indices.min' h else 0) = _
  rw [dif_pos he,Finset.min'_eq_iff]
  refine ⟨hi,fun k hk => le_of_not_gt fun h => (Finset.mem_filter.mp hk).2 ?_⟩
  rw [taylorAt_coeff P hP,hzero _ h]

/-- The stored vector has length exactly `q*m-1`. -/
def readCoefficients (n m : ℕ) (G : Samples q → Samples q → K) :
    Eliminate.Column (Fin (q*m-1)) K :=
  let A := reconstructed n m G
  Eliminate.save (List.finRange _) fun i => readAt A i.val

theorem readCoefficients_eq [Fintype K] [CharP K 2] (hK : Fintype.card K = 2^n)
    (P : K[X]) (hm : 3 ≤ m) (hq : 3 ≤ q) (h : Spans P.coeff q m) :
    (readCoefficients n m (gram (sample P.coeff q m))).read =
      (fun i : Fin (q*m-1) => P.coeff i.val) := by
  simp only [readCoefficients,Eliminate.read_save List.mem_finRange,
    reconstructed_sample hK h]
  funext i
  exact readAt_sample _ hm hq (by omega)

theorem readMultiplicity_eq [Fintype K] [CharP K 2] (hK : Fintype.card K = 2^n)
    (P : K[X]) (hm : 3 ≤ m) (hq : 3 ≤ q) (hp : P.natDegree + 1 < q*m)
    (h : Spans P.coeff q m) (x : K) :
    multAt (readCoefficients n m (gram (sample P.coeff q m))).read x =
      P.rootMultiplicity x := by
  rw [readCoefficients_eq hK P hm hq h,multAt_coeff P (by omega)]

end BinaryLog.Reconstruct.ScalarSystem
