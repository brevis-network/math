import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Carry matrices for first and second moments

The matrix indices are zero based in Lean. The arithmetic carries are one based.
The coefficient sequence is explicitly zero above its support, and negative
subscripts give zero by the test in `entry`. An embedding of the field of
summation into any common overfield lets the two moments share a target.
-/

namespace BinaryLog.Moment

section Entries

variable {K : Type*} [Zero K]

/-- Coefficient at index `q*j-i-u`, with value zero for negative indices. -/
def entry (p : ℕ → K) (q u i j : ℕ) : K :=
  if i + u ≤ q * j then p (q * j - (i + u)) else 0

/-- The transition matrix with carries `1, …, m`. -/
def transfer (p : ℕ → K) (q u m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => entry p q u (i.val + 1) (j.val + 1)

/-- The extra row records the successor relation between consecutive matrices. -/
def augmented (p : ℕ → K) (q u m : ℕ) : Matrix (Fin (m+1)) (Fin m) K :=
  Matrix.of fun i j => entry p q u (i.val + 1) (j.val + 1)

theorem augmented_castSucc (p : ℕ → K) (q u m : ℕ) (i j : Fin m) :
    augmented p q u m i.castSucc j = transfer p q u m i j := rfl

theorem augmented_succ (p : ℕ → K) (q u m : ℕ) (i j : Fin m) :
    augmented p q u m i.succ j = transfer p q (u + 1) m i j := by
  simp only [augmented, transfer, Matrix.of_apply, Fin.val_succ, entry]
  rw [show i.val + 1 + 1 + u = i.val + 1 + (u + 1) by omega]

end Entries


section Carry

/-- If the weighted exponent is a multiple of the period, its quotient
is a valid positive carry. -/
private theorem one_bound {q m a i : ℕ} (ha : 0 < a)
    (ba : a < (q - 1) * (m + 1)) (hi : a = (q - 1) * i) :
    0 < i ∧ i ≤ m := by
  constructor
  · by_contra h
    have : i = 0 := by omega
    simp [this] at hi
    omega
  · have : (q - 1) * i < (q - 1) * (m + 1) := hi ▸ ba
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)

private theorem two_bound {q m a b i : ℕ} (hq : 2 ≤ q) (ha : 0 < a)
    (ba : a < (q - 1) * (m + 1)) (bb : b < (q - 1) * (m + 1))
    (hi : a + q * b = (q^2 - 1) * i) :
    0 < i ∧ i ≤ m := by
  constructor
  · by_contra h
    have : i = 0 := by omega
    simp [this] at hi
    omega
  · have hprod : (q + 1) * (q - 1) = q^2 - 1 := by
      rw [Nat.mul_sub, mul_one, add_mul, one_mul, sq]
      omega
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a := q^2 - 1)
    rw [← hi]
    conv_rhs => rw [← hprod, mul_assoc, add_mul, one_mul, add_comm]
    exact Nat.add_lt_add ba (Nat.mul_lt_mul_of_pos_left bb (by omega))

private theorem sub_mul_add (a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (n - 1) * a + a = n * a := by
  rw [← add_one_mul, Nat.sub_add_cancel hn]

private theorem sq_pos {q : ℕ} (hq : 2 ≤ q) : 1 < q^2 := by
  have : (2 : ℕ)^2 ≤ q^2 := Nat.pow_le_pow_left hq 2
  omega

private theorem rotate {q a b : ℕ} (hq : 2 ≤ q) (h : q^2 - 1 ∣ a + q * b) :
    q^2 - 1 ∣ b + q * a := by
  have key : q * (a + q * b) = b + q * a + (q^2 - 1) * b := by
    rw [add_right_comm, add_comm b, sub_mul_add b (sq_pos hq).le]
    ring
  have hv := dvd_mul_of_dvd_right h q
  rw [key] at hv
  exact (Nat.dvd_add_iff_left (dvd_mul_right _ b)).mpr hv

private theorem to_carry {q a b i j : ℕ} (hq : 2 ≤ q)
    (hi : a + q * b = (q^2 - 1) * i) (hj : b + q * a = (q^2 - 1) * j) :
    a + i = q * j := by
  apply Nat.mul_left_cancel (show 0 < q^2 - 1 from Nat.sub_pos_of_lt (sq_pos hq))
  rw [mul_add, ← hi, ← add_assoc, sub_mul_add a (sq_pos hq).le,
    mul_left_comm (q^2 - 1) q j, ← hj]
  ring

private theorem of_carry {q a b i j : ℕ} (hq : 2 ≤ q) (h : a + i = q * j)
    (h' : b + j = q * i) : a + q * b = (q^2 - 1) * i := by
  apply Nat.add_right_cancel (m := i)
  rw [sub_mul_add i (sq_pos hq).le, add_right_comm, h, ← mul_add, add_comm j, h', sq, mul_assoc]

end Carry


section Filter

variable {K : Type*} [Semiring K]

/-- First-order frequency selection by a single carry. -/
theorem first_filter {q m a : ℕ} (hq : 2 ≤ q) (ha : 0 < a)
    (ba : a < (q - 1) * (m + 1)) (x : K) :
    (if q - 1 ∣ a then x else 0) =
      ∑ i : Fin m, if a + (i.val + 1) = q * (i.val + 1) then x else 0 := by
  have he : ∀ i : ℕ, a + i = q * i ↔ a = (q - 1) * i := by
    intro i
    rw [← sub_mul_add i (show 1 ≤ q by omega)]
    omega
  by_cases hd : q - 1 ∣ a
  · rw [if_pos hd]
    obtain ⟨i, hi⟩ := hd
    obtain ⟨ipos, ile⟩ := one_bound ha ba hi
    let i' : Fin m := ⟨i-1, by omega⟩
    have ei : i'.val + 1 = i := Nat.sub_add_cancel ipos
    rw [Fintype.sum_eq_single i']
    · rw [ei, if_pos ((he _).mpr hi)]
    · intro j hj
      apply if_neg
      intro hc
      have hor := Nat.mul_left_cancel (show 0 < q - 1 by omega) (hi.symm.trans ((he _).mp hc))
      exact hj (Fin.ext (by omega))
  · rw [if_neg hd]
    symm
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (fun hc => hd ⟨_, (he _).mp hc⟩)

/-- Second-order frequency selection by a two-step closed carry path. -/
theorem second_filter {q m a b : ℕ} (hq : 2 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (ba : a < (q - 1) * (m + 1)) (bb : b < (q - 1) * (m + 1)) (x y : K) :
    (if q^2 - 1 ∣ a + q*b then x*y else 0) =
      ∑ i : Fin m, ∑ j : Fin m,
        (if a + (i.val+1) = q * (j.val+1) then x else 0) *
        (if b + (j.val+1) = q * (i.val+1) then y else 0) := by
  by_cases hd : q^2 - 1 ∣ a + q * b
  · rw [if_pos hd]
    obtain ⟨j,hj⟩ := rotate hq hd
    obtain ⟨i,hi⟩ := hd
    obtain ⟨ipos, ile⟩ := two_bound hq ha ba bb hi
    obtain ⟨jpos, jle⟩ := two_bound hq hb bb ba hj
    let i' : Fin m := ⟨i-1, by omega⟩
    let j' : Fin m := ⟨j-1, by omega⟩
    have ei : i'.val+1 = i := Nat.sub_add_cancel ipos
    have ej : j'.val+1 = j := Nat.sub_add_cancel jpos
    have hp : 0 < q^2-1 := Nat.sub_pos_of_lt (sq_pos hq)
    rw [Fintype.sum_eq_single i']
    · rw [Fintype.sum_eq_single j']
      · rw [ei, ej, if_pos (to_carry hq hi hj), if_pos (to_carry hq hj hi)]
      · intro t ht
        split_ifs with h k
        · have hor := Nat.mul_left_cancel hp (hj.symm.trans (of_carry hq k h))
          exact (ht (Fin.ext (by omega))).elim
        all_goals simp
    · intro s hs
      apply Finset.sum_eq_zero
      intro t _
      split_ifs with h k
      · have hor := Nat.mul_left_cancel hp (hi.symm.trans (of_carry hq h k))
        exact (hs (Fin.ext (by omega))).elim
      all_goals simp
  · rw [if_neg hd]
    symm
    apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro t _
    split_ifs with h k
    · exact (hd ⟨_, of_carry hq h k⟩).elim
    all_goals simp

end Filter


section Polynomial

open Finset Polynomial

variable {K E : Type*} [Field K] [CharP K 2] [Field E] [Fintype E] [DecidableEq E]

/-- Orthogonality in a common coefficient field. -/
theorem sum_pow_mapped (f : E →+* K) (r : ℕ) :
    (∑ z : Eˣ, f (z : E) ^ r) =
      if Fintype.card E - 1 ∣ r then (1 : K) else 0 := by
  classical
  simp_rw [← map_pow, ← map_sum, FiniteField.sum_pow_units E r]
  simp only [apply_ite f, map_neg, map_one, map_zero, CharTwo.neg_eq]

omit [CharP K 2] in
theorem entry_eq_sum (P : K[X]) (q u i j : ℕ) :
    entry P.coeff q u i j =
      ∑ s ∈ range (P.natDegree + 1), if s+u+i = q*j then P.coeff s else 0 := by
  unfold entry
  by_cases h : i + u ≤ q*j
  · rw [if_pos h, sum_eq_single (q*j-(i+u))]
    · rw [if_pos (by omega)]
    · intro s _ hs
      exact if_neg (by omega)
    · intro hs
      simp only [mem_range] at hs
      rw [if_pos (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [if_neg h]
    symm
    apply sum_eq_zero
    intro s _
    exact if_neg (by omega)

private theorem unit_one (f : E →+* K) (s u : ℕ) (x : K) :
    (∑ z : Eˣ, f (z : E) ^ u * (x * f (z : E) ^ s)) =
      if Fintype.card E - 1 ∣ s+u then x else 0 := by
  calc
    _ = x * ∑ z : Eˣ, f (z : E) ^ (s+u) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [pow_add]
      ac_rfl
    _ = _ := by rw [sum_pow_mapped]; split <;> simp

private theorem unit_two (f : E →+* K) (s t q u v : ℕ) (x y : K) :
    (∑ z : Eˣ, f (z : E) ^ (u + q*v) *
      ((x * f (z : E) ^ s) * (y * (f (z : E) ^ q) ^ t))) =
      if Fintype.card E - 1 ∣ (s+u) + q*(t+v) then x*y else 0 := by
  calc
    _ = (x*y) * ∑ z : Eˣ, f (z : E) ^ ((s+u) + q*(t+v)) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun z _ => ?_
      simp only [Nat.mul_add, pow_add, ← pow_mul]
      ac_rfl
    _ = _ := by rw [sum_pow_mapped]; split <;> simp
end Polynomial


section Main

open Finset Polynomial

variable {K E : Type*} [Field K] [CharP K 2] [Field E] [Fintype E] [DecidableEq E]

/-- The first moment equals the trace of one carry matrix. -/
theorem first_moment (P : K[X]) (f : E →+* K) {q u m : ℕ}
    (hcard : Fintype.card E = q) (hq : 2 ≤ q) (hu : 0 < u)
    (bound : P.natDegree + u < (q - 1) * (m + 1)) :
    (∑ z : Eˣ, f (z : E) ^ u * P.eval (f (z : E))) =
      (transfer P.coeff q u m).trace := by
  simp only [eval_eq_sum_range, Finset.mul_sum, Matrix.trace, Matrix.diag_apply,
    transfer, Matrix.of_apply, entry_eq_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [unit_one, hcard]
  simp only [mem_range] at hs
  exact first_filter hq (by omega) (by omega) (P.coeff s)

/-- The second moment equals the trace of the product of two carry matrices. -/
theorem second_moment (P : K[X]) (f : E →+* K) {q u v m : ℕ}
    (hcard : Fintype.card E = q^2) (hq : 2 ≤ q) (hu : 0 < u) (hv : 0 < v)
    (bu : P.natDegree + u < (q - 1) * (m + 1))
    (bv : P.natDegree + v < (q - 1) * (m + 1)) :
    (∑ z : Eˣ, f (z : E) ^ (u + q*v) *
      (P.eval (f (z : E)) * P.eval (f (z : E) ^ q))) =
      (transfer P.coeff q u m * transfer P.coeff q v m).trace := by
  simp only [eval_eq_sum_range, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, transfer, Matrix.of_apply, entry_eq_sum, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  simp_rw [← Finset.sum_product' (range (P.natDegree + 1)) (range (P.natDegree + 1))]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs =>
    rw [← Fintype.sum_prod_type', Finset.sum_comm]
  refine sum_congr rfl fun st hst => ?_
  simp only [mem_product, mem_range] at hst
  rw [unit_two, hcard, Fintype.sum_prod_type]
  exact second_filter hq (by omega) (by omega) (by omega) (by omega)
    (P.coeff st.1) (P.coeff st.2)

end Main


section Encoding

open Finset Polynomial

variable {K : Type*} [Field K] {d q k : ℕ}

/-- Evaluate a quadratic from the table at α. -/
def pairFactor (α z : K) (q : ℕ) : K := (1 + α * z) * (1 + α * z ^ q)

/-- The nonnegative integer given by little-endian base-q digits. -/
def digitValue (q : ℕ) (a : Fin d → ℕ) : ℕ := ∑ i, q ^ i.val * a i

/-- Polynomial encoding one list of digits by root multiplicities. -/
noncomputable def digitPoly (α : K) (q : ℕ) (a : Fin d → ℕ) : K[X] :=
  ∏ i, (1 + C (α ^ (q ^ i.val)) * X) ^ a i

/-- The two lists of digits correspond to the masked exponent and the
shifted negative exponent. -/
noncomputable def pairedPoly (α u : K) (q : ℕ) (a b : Fin d → ℕ) : K[X] :=
  digitPoly α q a * digitPoly (u * α) q b

variable [CharP K 2]

private theorem pair_pow_q (α z : K) (hq : q = 2 ^ k) (hz : z ^ (q ^ 2) = z) :
    pairFactor α z q ^ q = pairFactor (α ^ q) z q := by
  subst q
  rw [sq, pow_mul] at hz
  unfold pairFactor
  rw [mul_pow, add_pow_char_pow, add_pow_char_pow, one_pow, mul_pow, mul_pow, hz, mul_comm]

theorem pair_pow_iter (α z : K) (hq : q = 2 ^ k) (hz : z ^ (q ^ 2) = z) (i : ℕ) :
    pairFactor α z q ^ (q ^ i) = pairFactor (α ^ (q ^ i)) z q := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, ih, pair_pow_q _ _ hq hz, pow_mul]

omit [CharP K 2] in
theorem pair_scale (α u z : K) (hu : u ^ q = u) :
    pairFactor (u * α) z q = pairFactor α (u * z) q := by
  unfold pairFactor
  rw [mul_pow, hu, mul_comm u α, mul_assoc, mul_assoc]

theorem digitPoly_eval_pair (α z : K) (a : Fin d → ℕ)
    (hq : q = 2 ^ k) (hz : z ^ (q ^ 2) = z) :
    (digitPoly α q a).eval z * (digitPoly α q a).eval (z ^ q) =
      pairFactor α z q ^ digitValue q a := by
  simp only [digitPoly, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
  rw [← Finset.prod_mul_distrib, digitValue, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← mul_pow, pow_mul (pairFactor α z q), pair_pow_iter α z hq hz]
  rfl

theorem pairedPoly_eval_pair (α u z : K) (a b : Fin d → ℕ)
    (hq : q = 2 ^ k) (hu : u ^ q = u) (hz : z ^ (q ^ 2) = z) :
    (pairedPoly α u q a b).eval z * (pairedPoly α u q a b).eval (z ^ q) =
      pairFactor α z q ^ digitValue q a * pairFactor α (u*z) q ^ digitValue q b := by
  simp only [pairedPoly, eval_mul]
  rw [mul_mul_mul_comm, digitPoly_eval_pair α z a hq hz, digitPoly_eval_pair (u*α) z b hq hz,
    pair_scale α u z hu]

private theorem no_small_root (α z : K) (hα : α ^ (q ^ 2) ≠ α)
    (hz : z ^ (q ^ 2) = z) : 1 + α * z ≠ 0 := by
  intro h
  have h₁ : α * z = 1 := by simpa only [CharTwo.neg_eq] using neg_eq_of_add_eq_zero_left h
  have hz₀ : z ≠ 0 := by intro e; simp [e] at h₁
  apply hα
  apply mul_right_cancel₀ hz₀
  rw [h₁]
  have hh := congrArg (fun t : K => t ^ (q ^ 2)) h₁
  simpa only [mul_pow, hz, one_pow] using hh

theorem pairFactor_ne_zero (α z : K) (hα : α ^ (q ^ 2) ≠ α)
    (hz : z ^ (q ^ 2) = z) : pairFactor α z q ≠ 0 := by
  have hz' : (z ^ q) ^ (q ^ 2) = z ^ q := by rw [pow_right_comm, hz]
  exact mul_ne_zero (no_small_root α z hα hz) (no_small_root α (z ^ q) hα hz')

theorem pairFactor_period (α z : K) (hq : q = 2 ^ k)
    (hα : α ^ (q ^ d) = α) (hbig : α ^ (q ^ 2) ≠ α) (hz : z ^ (q ^ 2) = z) :
    pairFactor α z q ^ (q ^ d - 1) = 1 := by
  have hp : 0 < q ^ d := by rw [hq]; exact Nat.pow_pos (Nat.pow_pos (by decide))
  apply mul_right_cancel₀ (pairFactor_ne_zero α z hbig hz)
  rw [← pow_succ, Nat.sub_add_cancel hp, pair_pow_iter α z hq hz, hα, one_mul]

end Encoding


section Degree

open Polynomial

variable {K : Type*} [Field K] {d q : ℕ}

theorem digitPoly_ne_zero (α : K) (q : ℕ) (a : Fin d → ℕ) :
    digitPoly α q a ≠ 0 := by
  intro h
  have hh := congrArg (Polynomial.eval (0 : K)) h
  simp [digitPoly, Polynomial.eval_prod] at hh

theorem digitPoly_natDegree (α : K) (hα : α ≠ 0) (a : Fin d → ℕ) :
    (digitPoly α q a).natDegree = ∑ i, a i := by
  have h : ∀ i : Fin d, (1 + C (α ^ (q ^ i.val)) * X).natDegree = 1 := by
    intro i
    rw [← map_one (C : K →+* K[X]), natDegree_C_add, natDegree_C_mul_X _ (pow_ne_zero _ hα)]
  unfold digitPoly
  rw [natDegree_prod]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [natDegree_pow, h i, mul_one]
  · intro i _
    apply pow_ne_zero
    exact ne_zero_of_natDegree_gt (n := 0) ((h i).symm ▸ Nat.zero_lt_one)

theorem pairedPoly_natDegree (α u : K) (hα : α ≠ 0) (hu : u ≠ 0) (a b : Fin d → ℕ) :
    (pairedPoly α u q a b).natDegree = (∑ i, a i) + ∑ i, b i := by
  rw [pairedPoly, natDegree_mul (digitPoly_ne_zero _ _ _) (digitPoly_ne_zero _ _ _),
    digitPoly_natDegree _ hα, digitPoly_natDegree _ (mul_ne_zero hu hα)]

end Degree


section Masked

variable {K : Type*} [Field K] {q k d : ℕ}

/-- An expression computable from the common-power table. The nonnegative
offsets r and s select which factor receives the half-radix shift. -/
def maskedPair (R : K → K) (α u : K) (q c r s : ℕ) (z : K) : K :=
  R z * pairFactor α z q ^ c /
    (pairFactor α z q ^ r * (R (u*z) * pairFactor α (u*z) q ^ (c+s)))

variable [CharP K 2]

/-- Convert the input table into two-factor evaluations.
Taking r = 0 and s = q/2 is the negative-shift convention. -/
theorem maskedPair_eq (α u z : K) (a b : Fin d → ℕ) (x c r s : ℕ)
    (hq : q = 2 ^ k) (hu : u ^ q = u) (hz : z ^ (q ^ 2) = z)
    (hα : α ^ (q ^ d) = α) (hbig : α ^ (q ^ 2) ≠ α)
    (ha : digitValue q a + r ≡ x+c [MOD q ^ d - 1])
    (hb : digitValue q b + (x+(c+s)) ≡ 0 [MOD q ^ d - 1]) :
    maskedPair (fun t => pairFactor α t q ^ x) α u q c r s z =
      (pairedPoly α u q a b).eval z * (pairedPoly α u q a b).eval (z ^ q) := by
  have huz : (u*z) ^ (q ^ 2) = u*z := by
    rw [mul_pow, hz, sq, pow_mul, hu, hu]
  have hp := pairFactor_ne_zero α z hbig hz
  have hp' := pairFactor_ne_zero α (u*z) hbig huz
  have ea := pow_eq_pow_of_modEq ha (pairFactor_period α z hq hα hbig hz)
  have eb := pow_eq_pow_of_modEq hb (pairFactor_period α (u*z) hq hα hbig huz)
  rw [pairedPoly_eval_pair α u z a b hq hu hz]
  symm
  unfold maskedPair
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hp)
    (mul_ne_zero (pow_ne_zero _ hp') (pow_ne_zero _ hp')))).mpr
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, ← pow_add, ea, eb, pow_zero, mul_one, pow_add]

omit [CharP K 2] in
theorem finiteSquareRoot [Fintype K] (n : ℕ) (hcard : Fintype.card K = 2 ^ (n+1)) (x : K) :
    (x^2)^(2^n) = x := by
  rw [← pow_mul, ← pow_succ', ← hcard, FiniteField.pow_card]

end Masked


section Interface

/-- The degree margin and the allowed frequencies suffice for the carry bounds. -/
theorem frequency_bound {S q m v : ℕ} (hq : 2 ≤ q) (hm : m ≤ q/8)
    (hS : S + q/8 ≤ m*q) (hv : v ≤ q-2) :
    S + v < (q-1)*(m+1) := by
  have e := sub_mul_add (m+1) (show 1 ≤ q by omega)
  rw [Nat.mul_add q m 1, Nat.mul_one, Nat.mul_comm q m] at e
  omega

variable {K E : Type*} [Field K] [CharP K 2] [Field E] [Fintype E] [DecidableEq E]
variable {q k d m : ℕ}

omit [CharP K 2] in
private theorem large_ne_zero (α : K) (hq : 2 ≤ q) (hbig : α ^ (q ^ 2) ≠ α) :
    α ≠ 0 := by
  intro e
  have hp : q ^ 2 ≠ 0 := pow_ne_zero _ (by omega)
  rw [e, zero_pow hp] at hbig
  exact hbig rfl

/-- It suffices to know the common-power table at points fixed by q²-Frobenius. -/
theorem maskedPair_of_table (α u z : K) (a b : Fin d → ℕ) (x c r s : ℕ)
    (R : K → K) (hr : ∀ t : K, t ^ (q ^ 2) = t → R t = pairFactor α t q ^ x)
    (hq : q = 2 ^ k) (hu : u ^ q = u) (hz : z ^ (q ^ 2) = z)
    (hα : α ^ (q ^ d) = α) (hbig : α ^ (q ^ 2) ≠ α)
    (ha : digitValue q a + r ≡ x+c [MOD q ^ d - 1])
    (hb : digitValue q b + (x+(c+s)) ≡ 0 [MOD q ^ d - 1]) :
    maskedPair R α u q c r s z =
      (pairedPoly α u q a b).eval z * (pairedPoly α u q a b).eval (z ^ q) := by
  have huz : (u*z) ^ (q ^ 2) = u*z := by rw [mul_pow, hz, sq, pow_mul, hu, hu]
  rw [← maskedPair_eq α u z a b x c r s hq hu hz hα hbig ha hb]
  unfold maskedPair
  rw [hr z hz, hr (u*z) huz]

/-- Recover the first-order trace from a masked table by taking finite-field
square roots on the q-element subfield. -/
theorem masked_first_moment [Fintype K] (n : ℕ) (hk : Fintype.card K = 2 ^ (n+1))
    (f : E →+* K) (hcard : Fintype.card E = q)
    (α u : K) (a b : Fin d → ℕ) (x c r s : ℕ)
    (R : K → K) (hr : ∀ t : K, t ^ (q ^ 2) = t → R t = pairFactor α t q ^ x)
    (hq : q = 2 ^ k) (hq' : 2 ≤ q) (hu : u ^ q = u) (hu₀ : u ≠ 0)
    (hα : α ^ (q ^ d) = α) (hbig : α ^ (q ^ 2) ≠ α)
    (ha : digitValue q a + r ≡ x+c [MOD q ^ d - 1])
    (hb : digitValue q b + (x+(c+s)) ≡ 0 [MOD q ^ d - 1])
    (hm : m ≤ q/8) (hS : (∑ i, a i) + (∑ i, b i) + q/8 ≤ m*q)
    (v : ℕ) (hv : 0 < v) (hv' : v ≤ q-2) :
    (∑ z : Eˣ, f (z : E) ^ v * maskedPair R α u q c r s (f (z : E)) ^ (2^n)) =
      (transfer (pairedPoly α u q a b).coeff q v m).trace := by
  have hdeg : (pairedPoly α u q a b).natDegree + q/8 ≤ m*q := by
    rw [pairedPoly_natDegree α u (large_ne_zero α hq' hbig) hu₀]
    exact hS
  rw [← first_moment _ f hcard hq' hv (frequency_bound hq' hm hdeg hv')]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : f (z : E) ^ q = f (z : E) := by
    rw [← hcard, ← map_pow, FiniteField.pow_card]
  have hz' : f (z : E) ^ (q ^ 2) = f (z : E) := by rw [sq, pow_mul, hz, hz]
  rw [maskedPair_of_table α u _ a b x c r s R hr hq hu hz' hα hbig ha hb,
    hz, ← sq, finiteSquareRoot n hk]

/-- Recover the second-order trace directly from the masked table on the
q²-element subfield. The theorem imposes no shape on R off this subfield. -/
theorem masked_second_moment (f : E →+* K) (hcard : Fintype.card E = q^2)
    (α u : K) (a b : Fin d → ℕ) (x c r s : ℕ)
    (R : K → K) (hr : ∀ t : K, t ^ (q ^ 2) = t → R t = pairFactor α t q ^ x)
    (hq : q = 2 ^ k) (hq' : 2 ≤ q) (hu : u ^ q = u) (hu₀ : u ≠ 0)
    (hα : α ^ (q ^ d) = α) (hbig : α ^ (q ^ 2) ≠ α)
    (ha : digitValue q a + r ≡ x+c [MOD q ^ d - 1])
    (hb : digitValue q b + (x+(c+s)) ≡ 0 [MOD q ^ d - 1])
    (hm : m ≤ q/8) (hS : (∑ i, a i) + (∑ i, b i) + q/8 ≤ m*q)
    (v w : ℕ) (hv : 0 < v) (hw : 0 < w) (hv' : v ≤ q-2) (hw' : w ≤ q-2) :
    (∑ z : Eˣ, f (z : E) ^ (v + q*w) * maskedPair R α u q c r s (f (z : E))) =
      (transfer (pairedPoly α u q a b).coeff q v m *
        transfer (pairedPoly α u q a b).coeff q w m).trace := by
  have hdeg : (pairedPoly α u q a b).natDegree + q/8 ≤ m*q := by
    rw [pairedPoly_natDegree α u (large_ne_zero α hq' hbig) hu₀]
    exact hS
  rw [← second_moment _ f hcard hq' hv hw (frequency_bound hq' hm hdeg hv')
    (frequency_bound hq' hm hdeg hw')]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : f (z : E) ^ (q ^ 2) = f (z : E) := by
    rw [← hcard, ← map_pow, FiniteField.pow_card]
  rw [maskedPair_of_table α u _ a b x c r s R hr hq hu hz hα hbig ha hb]

end Interface

end BinaryLog.Moment
