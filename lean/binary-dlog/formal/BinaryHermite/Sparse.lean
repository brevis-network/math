import BinaryHermite.Basic
import BinaryHermite.Blocks
import BinaryLog.Hasse
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Converting a Hermite solution into sparse evaluations

At each point z, replace every polynomial in X^r by its value at z^r.
The resulting polynomial of degree less than r has exactly the same
first r Hasse derivatives at z. Taylor expansion then gives the desired
block coefficient. Clearing the denominators leaves a polynomial of
degree less than 2dr. Swapping its base-r digits into blocks separated
by Q gives the sparse polynomial on the transformed set.
-/

noncomputable section

namespace BinaryHermite

open Polynomial Finset BinaryLog.Hasse

variable {K : Type*} [Field K] {r u j d Q h k : ℕ}

namespace Sparse

/-- Replace X^r by z^r in the grouped expression for P. -/
def residue (r : ℕ) (P : K[X]) (z : K) : K[X] :=
  ∑ i ∈ range r, C ((block r i P).eval (z^r)) * X^i

theorem residue_coeff (hu : u < r) (P : K[X]) (z : K) :
    (residue r P z).coeff u = (block r u P).eval (z^r) := by
  simp only [residue, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, if_pos hu]

theorem residue_degree (hr : 0 < r) (P : K[X]) (z : K) :
    (residue r P z).natDegree < r := by
  apply (Nat.le_sub_one_iff_lt hr).mp
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact (Nat.le_sub_one_iff_lt hr).mpr (mem_range.mp hi)

theorem residue_hasse [CharP K 2] (hr : r = 2^k) (hj : j < r) (P : K[X]) (z : K) :
    (hasseDeriv j (residue r P z)).eval z = (hasseDeriv j P).eval z := by
  conv_rhs => rw [block_decomp (show 0 < r by omega) P]
  rw [residue, map_sum, map_sum, eval_finsetSum, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(Frozen.C _ _).mul_right _ hj, (Frozen.expand hr _).mul_right _ hj,
    eval_mul, eval_mul, eval_C, expand_eval]

/-- Coefficient extraction from the truncated Taylor expansion.
In characteristic two the inverse translation is the same translation. -/
theorem block_from_hasse [CharP K 2] (hr : r = 2^k) (hu : u < r) (P : K[X]) (z : K) :
    (block r u P).eval (z^r) =
      ∑ j ∈ range r, (hasseDeriv j P).eval z * (hasseDeriv u (X^j)).eval z := by
  let B := residue r P z
  have hd : (taylor z B).natDegree < r := by
    rw [natDegree_taylor]
    exact residue_degree (by omega) P z
  calc
    _ = B.coeff u := (residue_coeff hu P z).symm
    _ = (taylor z (taylor z B)).coeff u := by
      rw [taylor_taylor, CharTwo.add_self_eq_zero, taylor_zero]
    _ = _ := by
      rw [(taylor z B).as_sum_range_C_mul_X_pow' hd, map_sum, finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro j hj
      rw [taylor_mul, taylor_C, coeff_C_mul, taylor_coeff, taylor_coeff]
      rw [show B = residue r P z from rfl, residue_hasse hr (mem_range.mp hj)]

/-- The old low digit becomes the new high digit. -/
def swapDigits (r Q : ℕ) (P : K[X]) : K[X] :=
  ∑ i ∈ range r, block r i P * X^(i*Q)

theorem swap_eval (hr : 0 < r) (P : K[X]) {z : K} (hz : z^(r*Q) = z) :
    (swapDigits r Q P).eval (z^r) = P.eval z := by
  rw [swapDigits, eval_finsetSum, block_eval hr P]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul, eval_pow, eval_X, Nat.mul_comm i Q, pow_mul, ← pow_mul z r Q, hz]

theorem swap_degree (hr : 0 < r) {P : K[X]} (hd : P.natDegree < 2*d*r) :
    (swapDigits r Q P).natDegree ≤ (r-1)*Q+2*d-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hb := block_degree hr i hd
  have hi' := Nat.mul_le_mul_right Q ((Nat.le_sub_one_iff_lt hr).mpr (mem_range.mp hi))
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  omega

theorem swap_support (hr : 0 < r) {P : K[X]} (hd : P.natDegree < 2*d*r) :
    W Q (2*d) (swapDigits r Q P) := by
  intro n hn
  rw [swapDigits, finsetSum_coeff] at hn
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [coeff_mul_X_pow'] at hi
  split at hi
  · rename_i hle
    have hlow := lt_of_le_of_lt (le_natDegree_of_ne_zero hi) (block_degree hr i hd)
    conv_lhs => rw [← Nat.sub_add_cancel hle]
    rw [Nat.add_mul_mod_self_right]
    exact lt_of_le_of_lt (Nat.mod_le _ _) hlow
  · exact (hi rfl).elim

theorem support_X {P : K[X]} (hs : W Q (2*d) P) (hl : 2*d+1 ≤ h) :
    W Q h (X * P) := by
  intro n hn
  cases n with
  | zero => exact (hn (coeff_X_mul_zero _)).elim
  | succ n =>
    rw [coeff_X_mul] at hn
    rw [← Nat.mod_add_mod]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by have := hs n hn; omega)


section Products

variable {b : Fin d → K} {y : Fin d → ℕ}

theorem factor_bound (x : K) : (factor x).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

theorem F_bound (b : Fin d → K) : (F b).natDegree ≤ d := by
  calc
    _ ≤ ∑ i, (factor (b i)).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin d, 1 := sum_le_sum fun _ _ => factor_bound _
    _ = _ := by simp

theorem powers_bound (b : Fin d → K) {m : ℕ} (hy : ∀ i, y i ≤ m) :
    (powers b y).natDegree ≤ d*m := by
  calc
    _ ≤ ∑ i, ((factor (b i))^(y i)).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin d, m := by
      apply Finset.sum_le_sum
      intro i _
      rw [natDegree_pow]
      exact (Nat.mul_le_mul (hy i) (factor_bound _)).trans (by rw [mul_one])
    _ = _ := by simp

theorem factor_power [CharP K 2] (hr : r = 2^k) (x : K) :
    factor x ^ r = expand K r (factor (x^r)) := by
  rw [factor, factor, map_add, map_one, map_mul, expand_C, expand_X, hr, add_pow_char_pow,
    one_pow, mul_pow, C_pow]

theorem F_power [CharP K 2] (hr : r = 2^k) (b : Fin d → K) :
    F b ^ r = expand K r (F (fun i => b i ^ r)) := by
  rw [F, F, map_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun _ _ => factor_power hr _

theorem F_eval [CharP K 2] (hr : r = 2^k) (b : Fin d → K) (z : K) :
    (F (fun i => b i ^ r)).eval (z^r) = (F b).eval z ^ r := by
  rw [← expand_eval, ← F_power hr, eval_pow]

/-- Separate true low digits from the higher powers, preserving the
unknown scalar in the low polynomial. -/
theorem actual_split [CharP K 2] (hr : r = 2^k) (b : Fin d → K)
    (y : Fin d → ℕ) (c : K) :
    actual b y c = actual b (fun i => y i % r) c *
      expand K r (powers (fun i => b i ^ r) (fun i => y i / r)) := by
  rw [actual, actual, mul_assoc, powers, powers, powers, map_prod, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow, ← factor_power hr, ← pow_mul, ← pow_add, Nat.mod_add_div]

theorem low_bound (hd : 0 < d) (hr : 0 < r) (b : Fin d → K)
    (y : Fin d → ℕ) (c : K) :
    (actual b (fun i => y i % r) c).natDegree < d*r := by
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  exact lt_of_le_of_lt (powers_bound b (m := r-1) (fun i =>
    (Nat.le_sub_one_iff_lt hr).mpr (Nat.mod_lt (y i) hr)))
    (Nat.mul_lt_mul_of_pos_left (by omega) hd)

theorem high_bound (hr : 0 < r) (b : Fin d → K) (hy : ∀ i, y i < r*Q) :
    (powers (fun i => b i ^ r) (fun i => y i / r)).natDegree ≤ d*Q :=
  powers_bound _ (fun i => ((Nat.div_lt_iff_lt_mul hr).mpr
    (by rw [Nat.mul_comm Q]; exact hy i)).le)

end Products

/-- Recombination of the auxiliary equations with no divisions. -/
def cleared (r u : ℕ) (b : Fin d → K) (L : K[X]) (A : ℕ → K[X]) : K[X] :=
  L * ∑ j ∈ range r, (F b)^(r-j) * A j * hasseDeriv u (X^j)

variable {b : Fin d → K} {Ω : Finset K} {R : K → K}
  {P L H : K[X]} {A : ℕ → K[X]}

theorem cleared_degree (eqn : Equations r b Ω R P A) (hd : 0 < d)
    (hL : L.natDegree < d*r) (u : ℕ) :
    (cleared r u b L A).natDegree < 2*d*r := by
  have hsum : (∑ j ∈ range r, (F b)^(r-j) * A j * hasseDeriv u (X^j)).natDegree ≤
      d*r := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have hj' := mem_range.mp hj
    have hc : (hasseDeriv u (X^j : K[X])).natDegree ≤ j :=
      (natDegree_hasseDeriv_le _ _).trans (by rw [natDegree_X_pow]; omega)
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (F_bound b)))
        (eqn.degree j hj'))) hc).trans
    rw [add_assoc, ← Nat.mul_succ, show (d-1).succ = d by omega, ← add_mul,
      Nat.sub_add_cancel hj'.le, mul_comm]
  rw [cleared, mul_assoc 2]
  exact lt_of_le_of_lt natDegree_mul_le (by omega)

/-- The cleared identity at every point, with no assumption that the
denominator is nonzero there. -/
theorem cleared_eval [CharP K 2] (eqn : Equations r b Ω R P A) (hr : r = 2^k)
    (hu : u < r) {z : K} (hz : z ∈ Ω) (hR : R z = L.eval z * H.eval (z^r)) :
    (F (fun i => b i ^ r) * block r u P).eval (z^r) =
      H.eval (z^r) * (cleared r u b L A).eval z := by
  rw [eval_mul, F_eval hr, block_from_hasse hr hu, cleared, eval_mul, eval_finsetSum,
    ← mul_assoc, mul_comm (H.eval _), ← hR, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [eval_mul, eval_mul, eval_pow]
  calc
    _ = (F b).eval z ^ (r-j) * ((F b).eval z ^ j * (hasseDeriv j P).eval z) *
        (hasseDeriv u (X^j)).eval z := by
      rw [← mul_assoc ((F b).eval z ^ (r-j)), ← pow_add, Nat.sub_add_cancel hj'.le, mul_assoc]
    _ = _ := by rw [eqn.value z hz j hj']; ring

theorem D_bound (hr : 0 < r) (b : Fin d → K) (hL : L.natDegree < d*r)
    (hP : P.natDegree ≤ (L * expand K r H).natDegree) (u : ℕ) :
    (F (fun i => b i ^ r) * block r u P).natDegree < H.natDegree + 2*d := by
  have hm := hP.trans natDegree_mul_le
  rw [natDegree_expand] at hm
  have hd : P.natDegree < (H.natDegree + d)*r := by rw [add_mul]; omega
  have hb := block_degree hr u hd
  apply lt_of_le_of_lt natDegree_mul_le
  have := F_bound (fun i => b i ^ r)
  omega

end Sparse


open Sparse

variable [CharP K 2] {b : Fin d → K} {Ω : Finset K} {R : K → K}
  {P L H : K[X]} {A : ℕ → K[X]}

/-- The sparsity statement for a general split into a high and a low
polynomial. Only the tabulated points have to be fixed by the q-th power. -/
theorem Equations.sparse_of_split (eqn : Equations r b Ω R P A)
    (p : Size d r Q h) (hΩ : ∀ z ∈ Ω, z^(r*Q) = z)
    (hR : ∀ z ∈ Ω, R z = L.eval z * H.eval (z^r))
    (hL : L.natDegree < d*r) (hH : H.natDegree ≤ d*Q)
    (hP : P.natDegree ≤ (L * expand K r H).natDegree) (u : ℕ) (hu : u < r) :
    let D := F (fun i => b i ^ r) * block r u P
    D.natDegree ≤ d*Q + 2*d ∧ ∃ S : K[X],
      W Q (2*d) S ∧ S.natDegree ≤ (r-1)*Q+2*d-1 ∧ W Q h (X*S) ∧
      ∀ z ∈ Ω, D.eval (z^r) = H.eval (z^r) * S.eval (z^r) := by
  have hr : 0 < r := by omega
  have hd : 0 < d := by have := p.hd; omega
  obtain ⟨_,hr'⟩ := p.rpow
  have hx := cleared_degree eqn hd hL u
  have hw := swap_support (Q := Q) hr hx
  exact ⟨(D_bound hr b hL hP u).le.trans (Nat.add_le_add_right hH _),
    swapDigits r Q (cleared r u b L A), hw, swap_degree hr hx,
    support_X hw (by have := p.low; omega), fun z hz => by
      rw [swap_eval hr _ (hΩ z hz)]
      exact cleared_eval eqn hr' hu hz (hR z hz)⟩

/-- Section 3.1 for the actual hidden digits. The coefficients of P need
not be known to arise from any product. The comparison of degrees with
the true product and the Hermite equations suffice. -/
theorem Equations.sparse (eqn : Equations r b Ω R P A)
    (p : Size d r Q h) (hΩ : ∀ z ∈ Ω, z^(r*Q) = z)
    (y : Fin d → ℕ) (hy : ∀ i, y i < r*Q) (c : K)
    (hR : ∀ z ∈ Ω, R z = (actual b y c).eval z)
    (hP : P.natDegree ≤ (actual b y c).natDegree) (u : ℕ) (hu : u < r) :
    let D := F (fun i => b i ^ r) * block r u P
    let H := powers (fun i => b i ^ r) (fun i => y i / r)
    D.natDegree ≤ d*Q + 2*d ∧ ∃ S : K[X],
      W Q (2*d) S ∧ S.natDegree ≤ (r-1)*Q+2*d-1 ∧ W Q h (X*S) ∧
      ∀ z ∈ Ω, D.eval (z^r) = H.eval (z^r) * S.eval (z^r) := by
  have hr : 0 < r := by omega
  have hd : 0 < d := by have := p.hd; omega
  obtain ⟨_,hr'⟩ := p.rpow
  rw [actual_split hr' b y c] at hP
  apply eqn.sparse_of_split p hΩ _ (low_bound hd hr b y c) (high_bound hr b hy) hP u hu
  intro z hz
  rw [hR z hz, actual_split hr' b y c, eval_mul, expand_eval]

end BinaryHermite
