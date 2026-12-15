import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Geometric interpolation and low-degree coefficient weights

The geometric progression is indexed from zero. The unreduced kernel,
its one-factor omissions and their exact recurrences are polynomial identities.
The final coefficient formula uses the actual Lagrange basis from mathlib.
-/
namespace ECIdentity.Projection

open Finset Polynomial
noncomputable section

variable {K : Type*} [Field K]

def node (g : K) (j : ℕ) := (g^j)⁻¹

def factor (g : K) (j : ℕ) : K[X] := 1 - C (g^j) * X

def kernel (g : K) (N : ℕ) : K[X] := ∏ i ∈ range N, factor g i

def omitAt (g : K) (N j : ℕ) : K[X] :=
  ∏ i ∈ (range N).erase j, factor g i

def denom (g : K) (N j : ℕ) : K := (omitAt g N j).eval (node g j)

def p (g : K) (N i : ℕ) := (kernel g N).coeff i

def low (g : K) (N m : ℕ) (z : K) := ∑ i ∈ range (m+1), p g N i * z ^ i

variable {g : K} {N i j m : ℕ}

theorem node_step (hg : g ≠ 0) (j : ℕ) :
    g * node g (j+1) = node g j := by
  rw [node, node, pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hg, one_mul]

theorem node_ne_zero (hg : g ≠ 0) (j : ℕ) : node g j ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ hg)

theorem node_inj (hN : N < orderOf g) : Set.InjOn (node g) (range N) := by
  intro i hi j hj heq
  exact pow_injOn_Iio_orderOf (x:=g)
    (show i < orderOf g from (mem_range.mp hi).trans hN)
    (show j < orderOf g from (mem_range.mp hj).trans hN)
    (inv_inj.mp heq)

theorem one_sub_pow (hi : 0 < i) (hib : i < orderOf g) :
    1 - g ^ i ≠ 0 := by
  intro heq
  have hh := (orderOf_dvd_iff_pow_eq_one (x:=g) (n:=i)).mpr (sub_eq_zero.mp heq).symm
  exact (Nat.not_le.mpr hib) (Nat.le_of_dvd hi hh)

theorem node_cancel (hg : g ≠ 0) (hj : j ≤ N) :
    g^N * node g j = g^(N-j) := by
  rw [node, ← Nat.sub_add_cancel hj, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hg),
    mul_one, Nat.add_sub_cancel]

theorem scaled_factor (g : K) (i : ℕ) :
    (factor g i).comp (C g * X) = factor g (i+1) := by
  simp [factor, mul_comp, sub_comp, pow_succ, mul_assoc]

theorem factor_ne_zero (g : K) (i : ℕ) : factor g i ≠ 0 := by
  intro h
  have hh := congrArg (eval 0) h
  simp [factor] at hh

theorem factor_omit (g : K) (hj : j < N) :
    factor g j * omitAt g N j = kernel g N :=
  mul_prod_erase (range N) (factor g) (mem_range.mpr hj)

theorem kernel_step (g : K) (N : ℕ) :
    kernel g (N+1) = kernel g N * factor g N := prod_range_succ _ _

/-- Shifting the product slides its exponents by one. -/
theorem kernel_shift (g : K) (N : ℕ) :
    (1-X) * (kernel g N).comp (C g * X) = (1-C (g^N)*X) * kernel g N := by
  induction N with
  | zero => simp [kernel]
  | succ N ih =>
    rw [kernel_step, mul_comp, scaled_factor, ← mul_assoc, ih]
    simp only [factor]
    ring

theorem p_zero (g : K) (N : ℕ) : p g N 0 = 1 := by
  simp [p, kernel, coeff_zero_eq_eval_zero, eval_prod, factor]

theorem coeff_factor_mul (P : K[X]) (a : K) (n : ℕ) :
    ((1-C a * X)*P).coeff (n+1) = P.coeff (n+1) - a * P.coeff n := by
  rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul]

theorem p_step (g : K) (N i : ℕ) :
    (1-g^(i+1)) * p g N (i+1) = (g^N - g^i) * p g N i := by
  have e := congrArg (fun u : K[X] => u.coeff (i+1)) (kernel_shift g N)
  dsimp only at e
  rw [show (1-X : K[X]) = 1-C 1 * X by simp, coeff_factor_mul,
    coeff_factor_mul, comp_C_mul_X_coeff, comp_C_mul_X_coeff, one_mul] at e
  unfold p
  calc
    _ = ((kernel g N).coeff (i+1) - g^N * (kernel g N).coeff i) +
        (g^N - g^i) * (kernel g N).coeff i -
        ((kernel g N).coeff (i+1) * g^(i+1) - (kernel g N).coeff i * g^i) := by ring
    _ = _ := by rw [e]; ring

theorem p_forward (hN : N < orderOf g) (hi : i+1 ≤ N) :
    p g N (i+1) = (g^N - g^i) * p g N i / (1-g^(i+1)) := by
  apply (eq_div_iff (one_sub_pow (by omega) (lt_of_le_of_lt hi hN))).mpr
  rw [mul_comm, p_step]

theorem p_backward (hN : N < orderOf g) (hi : i < N) :
    p g N i = (1-g^(i+1)) * p g N (i+1) / (g^N - g^i) := by
  have hne : g^N - g^i ≠ 0 := by
    intro heq
    have hn := pow_injOn_Iio_orderOf (x:=g) hN (hi.trans hN) (sub_eq_zero.mp heq)
    exact (ne_of_lt hi) hn.symm
  apply (eq_div_iff hne).mpr
  rw [mul_comm, p_step]

theorem denom_product (g : K) (N j : ℕ) :
    denom g N j = ∏ i ∈ (range N).erase j, (1-g^i * node g j) := by
  simp [denom, omitAt, eval_prod, factor]

theorem denom_initial (g : K) (N : ℕ) :
    denom g N 0 = ∏ i ∈ (range N).erase 0, (1-g^i) := by
  simp [denom_product, node]

theorem denom_ne_zero (hg : g ≠ 0) (hN : N < orderOf g) (hj : j < N) :
    denom g N j ≠ 0 := by
  rw [denom_product]
  apply prod_ne_zero_iff.mpr
  intro i hi
  obtain ⟨hne, him⟩ := mem_erase.mp hi
  intro h
  have hmul : g^i * node g j = 1 := (sub_eq_zero.mp h).symm
  have heq : g^i = g^j := by
    have haux := congrArg (fun t : K => t * g^j) hmul
    simp only [node, mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hg), mul_one, one_mul] at haux
    exact haux
  exact hne (pow_injOn_Iio_orderOf (x:=g)
    (show i < orderOf g from (mem_range.mp him).trans hN)
    (show j < orderOf g from hj.trans hN) heq)

theorem omit_shift (g : K) (hj : j+1 < N) :
    (1-X) * (omitAt g N j).comp (C g * X) =
      (1-C (g^N)*X) * omitAt g N (j+1) := by
  apply mul_left_cancel₀ (factor_ne_zero g (j+1))
  calc
    _ = (1-X) * (kernel g N).comp (C g * X) := by
      rw [← factor_omit g (show j < N by omega), mul_comp, scaled_factor]
      ring
    _ = _ := by
      rw [kernel_shift, ← factor_omit g hj]
      ring

theorem denom_step (hg : g ≠ 0) (hj : j+1 < N) :
    (1-node g (j+1)) * denom g N j = (1-g^(N-1-j)) * denom g N (j+1) := by
  have h := congrArg (eval (node g (j+1))) (omit_shift g hj)
  rw [eval_mul, eval_mul, eval_sub, eval_one, eval_X, eval_comp, eval_mul,
    eval_C, eval_X, node_step hg, eval_sub, eval_one, eval_mul, eval_C,
    eval_X, node_cancel hg hj.le, show N-(j+1)=N-1-j by omega] at h
  exact h

theorem denom_ratio (hg : g ≠ 0) (hN : N < orderOf g) (hj : j+1 < N) :
    denom g N (j+1) / denom g N j = (1-node g (j+1)) / (1-g^(N-1-j)) := by
  have hd := denom_ne_zero hg hN (show j < N by omega)
  have hh : 1-g^(N-1-j) ≠ 0 := one_sub_pow (by omega) (by omega)
  apply (div_eq_div_iff hd hh).mpr
  rw [mul_comm, denom_step hg hj]

theorem low_zero (g : K) (N : ℕ) (z : K) : low g N 0 z = 1 := by
  simp [low, p_zero]

theorem low_step (g : K) (N m : ℕ) (z : K) :
    low g N (m+1) z = low g N m z + p g N (m+1) * z^(m+1) :=
  sum_range_succ _ _

/-- One-step relation for the truncated kernel. The last term retains
the endpoint of the truncation. -/
theorem low_shift (g : K) (N m : ℕ) (z : K) :
    (1-z) * low g N m (g*z) =
      (1-g^N*z) * low g N m z + (g^N - g^m) * p g N m * z^(m+1) := by
  induction m with
  | zero =>
    rw [low_zero, low_zero, p_zero, pow_zero, pow_one]
    ring
  | succ m ih =>
    rw [low_step, low_step, mul_add, ih, mul_pow]
    calc
      _ = (1-g^N*z) * low g N m z +
          ((g^N - g^m) * p g N m) * z^(m+1) +
          (1-z) * (p g N (m+1) * (g^(m+1) * z^(m+1))) := by ring
      _ = _ := by rw [← p_step]; ring

/-- Evaluating at the initial node requires division only by 1-g^N. -/
theorem low_initial (hN : N < orderOf g) (hpos : 0 < N) (m : ℕ) :
    low g N m (node g 0) = (g^m - g^N) * p g N m / (1-g^N) := by
  have h := low_shift g N m 1
  rw [sub_self, zero_mul, mul_one, one_pow, mul_one] at h
  rw [node, pow_zero, inv_one, eq_div_iff (one_sub_pow hpos hN), mul_comm]
  calc
    _ = 0 - (g^N - g^m) * p g N m := by rw [h]; ring
    _ = _ := by ring

theorem low_forward (hg : g ≠ 0) (hN : N < orderOf g) (hj : j+1 < N) (m : ℕ) :
    low g N m (node g (j+1)) =
      ((1-node g (j+1)) * low g N m (node g j) -
       (g^N - g^m) * p g N m * (node g (j+1))^(m+1)) / (1-g^(N-1-j)) := by
  have h := low_shift g N m (node g (j+1))
  rw [node_step hg, node_cancel hg hj.le, show N-(j+1)=N-1-j by omega] at h
  have hh : 1-g^(N-1-j) ≠ 0 := one_sub_pow (by omega) (by omega)
  rw [eq_div_iff hh, h, add_sub_cancel_right, mul_comm]

theorem omit_coeff_zero (g : K) (N j : ℕ) :
    (omitAt g N j).coeff 0 = 1 := by
  simp [omitAt, coeff_zero_eq_eval_zero, eval_prod, factor]

/-- Recurrence generating the low coefficients r_i of the omitted product. -/
theorem omit_coeff_step (g : K) (hj : j < N) (m : ℕ) :
    (omitAt g N j).coeff (m+1) = p g N (m+1) + g^j * (omitAt g N j).coeff m := by
  have h := congrArg (fun Q : K[X] => Q.coeff (m+1)) (factor_omit g hj)
  dsimp only [factor] at h
  rw [coeff_factor_mul, sub_eq_iff_eq_add] at h
  exact h

theorem omit_coeff (hg : g ≠ 0) (hj : j < N) (m : ℕ) :
    (omitAt g N j).coeff m = g^(j*m) * low g N m (node g j) := by
  induction m with
  | zero => rw [omit_coeff_zero, low_zero, Nat.mul_zero, pow_zero, one_mul]
  | succ m ih =>
    rw [omit_coeff_step g hj, ih, low_step, mul_add]
    have hc : g^(j*(m+1)) * (node g j)^(m+1) = 1 := by
      rw [node, pow_mul, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero j hg), one_pow]
    have hstep : g^(j*(m+1)) = g^(j*m) * g^j := by rw [Nat.mul_succ, pow_add]
    rw [mul_left_comm (g^(j*(m+1))) (p g N (m+1)), hc, hstep]
    ring

theorem factor_identity (hg : g ≠ 0) (hij : node g j ≠ node g i) :
    C (1 - g^i * node g j) * Lagrange.basisDivisor (node g j) (node g i) = factor g i := by
  have hc : g^i * node g i = 1 := mul_inv_cancel₀ (pow_ne_zero _ hg)
  have hp : 1 - g^i * node g j = -g^i * (node g j - node g i) := by
    rw [neg_mul, mul_sub, hc]
    ring
  rw [hp, Lagrange.basisDivisor, ← mul_assoc, ← map_mul, mul_assoc,
    mul_inv_cancel₀ (sub_ne_zero.mpr hij), mul_one, map_neg, factor, neg_mul, mul_sub,
    ← map_mul, hc, map_one]
  ring

theorem basis_omit (hg : g ≠ 0) (hN : N < orderOf g) (hj : j < N) :
    C (denom g N j) * Lagrange.basis (range N) (node g) j = omitAt g N j := by
  rw [denom_product, map_prod, Lagrange.basis, ← prod_mul_distrib, omitAt]
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨hij, hi'⟩ := mem_erase.mp hi
  apply factor_identity hg
  intro h
  exact hij (node_inj hN hi' (mem_range.mpr hj) h.symm)

/-- Exact coefficient of the Lagrange basis on the geometric nodes. -/
theorem lowlag (hg : g ≠ 0) (hN : N < orderOf g) (hj : j < N) (m : ℕ) :
    (Lagrange.basis (range N) (node g) j).coeff m =
      g^(j*m) * low g N m (node g j) / denom g N j := by
  have h := congrArg (fun Q : K[X] => Q.coeff m) (basis_omit hg hN hj)
  dsimp only at h
  rw [coeff_C_mul, omit_coeff hg hj] at h
  rw [eq_div_iff (denom_ne_zero hg hN hj), mul_comm]
  exact h

/-- Interpolate the requested single coefficient, not the whole polynomial. -/
theorem coeff_projection (hg : g ≠ 0) (hN : N < orderOf g)
    {F : K[X]} (hF : F.degree < N) (m : ℕ) :
    F.coeff m = ∑ j ∈ range N, F.eval (node g j) *
      (g^(j*m) * low g N m (node g j) / denom g N j) := by
  have hh := Lagrange.eq_interpolate (f := F) (node_inj hN) (by simpa)
  conv_lhs => rw [hh]
  rw [Lagrange.interpolate_apply, finset_sum_coeff]
  exact sum_congr rfl fun j hj => by rw [coeff_C_mul, lowlag hg hN (mem_range.mp hj)]

section Scaled

variable {v : K}

theorem scaled_basisDivisor (hv : v ≠ 0) (x y : K) :
    Lagrange.basisDivisor (v*x) (v*y) =
      (Lagrange.basisDivisor x y).comp (C v⁻¹ * X) := by
  have h : C v⁻¹ * C v = (1 : K[X]) := by
    rw [← map_mul, inv_mul_cancel₀ hv, map_one]
  rw [Lagrange.basisDivisor, Lagrange.basisDivisor, mul_comp, C_comp,
    sub_comp, X_comp, C_comp, ← mul_sub, mul_inv_rev, map_mul, map_mul]
  calc
    _ = C (x-y)⁻¹ * (C v⁻¹ * X - C v⁻¹ * C v * C y) := by ring
    _ = _ := by rw [h, one_mul]

theorem scaled_basis (hv : v ≠ 0) (g : K) (N j : ℕ) :
    Lagrange.basis (range N) (fun i => v * node g i) j =
      (Lagrange.basis (range N) (node g) j).comp (C v⁻¹ * X) := by
  rw [Lagrange.basis, Lagrange.basis, Polynomial.prod_comp]
  exact prod_congr rfl fun i _ => scaled_basisDivisor hv _ _

theorem scaled_lowlag (hv : v ≠ 0) (hg : g ≠ 0) (hN : N < orderOf g)
    (hj : j < N) (m : ℕ) :
    (Lagrange.basis (range N) (fun i => v * node g i) j).coeff m =
      (g^(j*m) * low g N m (node g j) / denom g N j) * (v⁻¹)^m := by
  rw [scaled_basis hv, comp_C_mul_X_coeff, lowlag hg hN hj]

theorem scaled_coeff_projection (hv : v ≠ 0) (hg : g ≠ 0) (hN : N < orderOf g)
    {F : K[X]} (hF : F.degree < N) (m : ℕ) :
    F.coeff m = ∑ j ∈ range N, F.eval (v * node g j) *
      ((g^(j*m) * low g N m (node g j) / denom g N j) * (v⁻¹)^m) := by
  have hj : Set.InjOn (fun j => v * node g j) (range N) :=
    fun _ hi _ hj h => node_inj hN hi hj (mul_left_cancel₀ hv h)
  have hh := Lagrange.eq_interpolate (f:=F) hj (by simpa)
  conv_lhs => rw [hh]
  rw [Lagrange.interpolate_apply, finset_sum_coeff]
  exact sum_congr rfl fun j hj' => by rw [coeff_C_mul, scaled_lowlag hv hg hN (mem_range.mp hj')]

end Scaled

/-! # Streaming recurrences

The definitions below refer only to field operations, natural powers and
finite products. No polynomial-valued accumulator occurs in the streams.
-/

/-- Compute p_m by successive scalar updates. -/
def pStream (g : K) (N : ℕ) : ℕ → K
  | 0 => 1
  | m+1 => (g^N - g^m) * pStream g N m / (1-g^(m+1))

theorem pStream_eq (hN : N < orderOf g) (hm : m ≤ N) :
    pStream g N m = p g N m := by
  induction m with
  | zero => rw [pStream, p_zero]
  | succ m ih =>
    rw [pStream, ih (by omega), p_forward hN hm]

/-- The state contains d_j and the low-kernel value at x_j. Pass p_m
as input so that computing this value never needs an inner loop on m. -/
def stream (g : K) (N m : ℕ) (pm : K) : ℕ → K × K
  | 0 => (∏ i ∈ (range N).erase 0, (1-g^i), (g^m-g^N) * pm / (1-g^N))
  | j+1 =>
    let prev := stream g N m pm j
    let b := 1-g^(N-1-j)
    let x := node g (j+1)
    (prev.1 * (1-x) / b, ((1-x) * prev.2 - (g^N-g^m) * pm * x^(m+1)) / b)

theorem stream_eq (hg : g ≠ 0) (hN : N < orderOf g) (hm : m ≤ N) (hj : j < N) :
    stream g N m (pStream g N m) j = (denom g N j, low g N m (node g j)) := by
  rw [pStream_eq hN hm]
  induction j with
  | zero => rw [stream, denom_initial, low_initial hN hj]
  | succ j ih =>
    rw [stream, ih (by omega)]
    dsimp only
    apply Prod.ext
    · dsimp only
      have hh : 1-g^(N-1-j) ≠ 0 := one_sub_pow (by omega) (by omega)
      rw [div_eq_iff hh, mul_comm, denom_step hg hj, mul_comm]
    · dsimp only
      exact (low_forward hg hN hj m).symm

/-- An entire geometric-grid projection stated in terms of the stream. -/
theorem stream_projection (hg : g ≠ 0) (hN : N < orderOf g) (hm : m < N)
    {F : K[X]} (hF : F.degree < N) :
    F.coeff m = ∑ j ∈ range N,
      let data := stream g N m (pStream g N m) j
      F.eval (node g j) * (g^(j*m) * data.2 / data.1) := by
  rw [coeff_projection hg hN hF m]
  refine sum_congr rfl fun j hj => ?_
  rw [stream_eq hg hN hm.le (mem_range.mp hj)]

/-- Stream the low evaluation of a single basis polynomial. The first two
components are the current p_i and r_i, and the third is the running sum. -/
def basisStream (g : K) (N j : ℕ) (d z : K) : ℕ → K × K × K
  | 0 => (1, 1, 1 / d)
  | i+1 =>
    let a := basisStream g N j d z i
    let p' := (g^N - g^i) * a.1 / (1-g^(i+1))
    let r' := p' + g^j * a.2.1
    (p', r', a.2.2 + r' / d * z^(i+1))

def truncated (P : K[X]) (m : ℕ) (z : K) := ∑ i ∈ range (m+1), P.coeff i * z^i

theorem basisStream_eq (hg : g ≠ 0) (hN : N < orderOf g) (hj : j < N)
    (hm : m ≤ N) (z : K) :
    basisStream g N j (denom g N j) z m =
      (p g N m, (omitAt g N j).coeff m,
        truncated (Lagrange.basis (range N) (node g) j) m z) := by
  have heq (k : ℕ) :
      (Lagrange.basis (range N) (node g) j).coeff k =
      (omitAt g N j).coeff k / denom g N j := by
    rw [lowlag hg hN hj, omit_coeff hg hj]
  induction m with
  | zero =>
    rw [basisStream, p_zero, omit_coeff_zero, truncated, sum_range_one, heq, omit_coeff_zero,
      pow_zero, mul_one]
  | succ i ih =>
    have ht (P : K[X]) :
        truncated P (i+1) z = truncated P i z + P.coeff (i+1) * z^(i+1) :=
      sum_range_succ _ _
    rw [basisStream, ih (by omega), ht, heq, omit_coeff_step g hj, p_forward hN hm]

theorem truncated_projection (hg : g ≠ 0) (hN : N < orderOf g) (hm : m ≤ N)
    {F : K[X]} (hF : F.degree < N) (z : K) :
    truncated F m z = ∑ j ∈ range N, F.eval (node g j) *
      (basisStream g N j (denom g N j) z m).2.2 := by
  rw [truncated]
  simp_rw [coeff_projection hg hN hF, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [basisStream_eq hg hN (mem_range.mp hj) hm]
  dsimp only
  rw [truncated, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [lowlag hg hN (mem_range.mp hj), mul_assoc]

/-- Enough trials for a geometric ratio: no primitive-root search or
factorization of the group order is required. -/
theorem ratio_exists [Finite K] (s : Finset K)
    (hnz : ∀ g ∈ s, g ≠ 0)
    (hsize : (∑ i ∈ range N, (i+1)) < s.card) :
    ∃ g ∈ s, N < orderOf g := by
  classical
  let bad (i : ℕ) := ((X : K[X])^(i+1) - C (1 : K)).roots.toFinset
  have hb (i : ℕ) : (bad i).card ≤ i+1 :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots_X_pow_sub_C
      (Nat.succ_pos i) (1 : K))
  have hlt : ((range N).biUnion bad).card < s.card :=
    lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum fun i _ => hb i)) hsize
  obtain ⟨g, hg, hgood⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨g, hg, ?_⟩
  letI : Finite Kˣ := Finite.of_injective (fun u : Kˣ => (u : K)) (fun _ _ he => Units.ext he)
  have hpos : 0 < orderOf g := orderOf_pos_iff.mpr
    ((Units.coeHom K).isOfFinOrder (isOfFinOrder_of_finite (Units.mk0 g (hnz _ hg))))
  by_contra! hle
  have hsub : orderOf g - 1 + 1 = orderOf g := by omega
  apply hgood
  apply mem_biUnion.mpr
  refine ⟨orderOf g - 1, mem_range.mpr (by omega), ?_⟩
  unfold bad
  rw [Multiset.mem_toFinset, hsub, Polynomial.mem_roots
    (Polynomial.X_pow_sub_C_ne_zero hpos 1), Polynomial.IsRoot.def, eval_sub,
    eval_pow, eval_X, eval_C, pow_orderOf_eq_one, sub_self]

theorem finite_field_ratio [Fintype K] (N : ℕ)
    (hq : N*N + N + 2 < Fintype.card K) : ∃ g : K, g ≠ 0 ∧ N < orderOf g := by
  classical
  have hsize : (∑ i ∈ range N, (i+1)) < (univ.erase (0 : K)).card := by
    rw [card_erase_of_mem (mem_univ (0 : K)), card_univ]
    calc
      _ ≤ ∑ _ ∈ range N, N := sum_le_sum fun i hi => mem_range.mp hi
      _ = N*N := by rw [sum_const, card_range, smul_eq_mul]
      _ < _ := by omega
  obtain ⟨g, hg, horder⟩ := ratio_exists (univ.erase (0 : K))
    (fun _ hx => (mem_erase.mp hx).1) hsize
  exact ⟨g, (mem_erase.mp hg).1, horder⟩

/-- Out of three disjoint blocks one misses both prohibited values. The
shifted nodes are a common nonzero scalar times the original N nodes. -/
theorem avoid_two (hg : g ≠ 0) (hN : 3*N < orderOf g) (a b : K) :
    ∃ t ≤ 2*N, node g t ≠ 0 ∧ ∀ i < N,
      node g t * node g i ≠ a ∧ node g t * node g i ≠ b := by
  have hn : ∀ t : ℕ, ∀ k : ℕ, node g (t+k) = node g t * node g k := by
    intros
    rw [node, node, node, pow_add, mul_inv_rev, mul_comm]
  have gap (x y : ℕ) (hx : x < 3*N) (hy : y < 3*N)
      (hne : x ≠ y) : node g x ≠ node g y :=
    fun he => hne (node_inj hN (mem_range.mpr hx) (mem_range.mpr hy) he)
  by_contra! h
  have fail (t : ℕ) (ht : t ≤ 2*N) : ∃ k < N, node g (t+k) = a ∨ node g (t+k) = b := by
    obtain ⟨k, hk, bad⟩ := h t ht (node_ne_zero hg t)
    refine ⟨k, hk, ?_⟩
    rw [hn]
    by_cases hp : node g t * node g k = a
    · exact Or.inl hp
    · exact Or.inr (bad hp)
  obtain ⟨i, hi, pi⟩ := fail 0 (by omega)
  obtain ⟨j, hj, pj⟩ := fail N (by omega)
  obtain ⟨k, hk, pk⟩ := fail (2*N) le_rfl
  have hij := gap (0+i) (N+j) (by omega) (by omega) (by omega)
  have hik := gap (0+i) (2*N+k) (by omega) (by omega) (by omega)
  have hjk := gap (N+j) (2*N+k) (by omega) (by omega) (by omega)
  rcases pi with hx | hx <;> rcases pj with hy | hy <;> rcases pk with hz | hz <;>
    first | exact hij (hx.trans hy.symm) | exact hik (hx.trans hz.symm) |
      exact hjk (hy.trans hz.symm)


#print axioms node_inj
#print axioms one_sub_pow
#print axioms kernel_shift
#print axioms p_zero
#print axioms p_step
#print axioms p_forward
#print axioms p_backward
#print axioms denom_initial
#print axioms denom_ne_zero
#print axioms denom_ratio
#print axioms low_shift
#print axioms low_initial
#print axioms low_forward
#print axioms omit_coeff_step
#print axioms basis_omit
#print axioms lowlag
#print axioms coeff_projection
#print axioms scaled_lowlag
#print axioms scaled_coeff_projection
#print axioms pStream_eq
#print axioms stream_eq
#print axioms stream_projection
#print axioms basisStream_eq
#print axioms truncated_projection
#print axioms ratio_exists
#print axioms finite_field_ratio
#print axioms avoid_two

end
end ECIdentity.Projection

