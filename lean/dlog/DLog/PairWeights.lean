import DLog.PairKernel
import DLog.CauchyInterpolation

/-!
# Rational quadrature weights for the paired Gaussian rule

Polynomials in the executable part are dense coefficient lists in ascending
degree order. Each Lagrange factor is linear and can be multiplied in one
pass. Termwise rational integration then produces the weights appearing in
the exact real quadrature formula.
-/

namespace DLog.PairWeights

open PairKernel

variable {n N k : ℕ}

section Rational

/-- Midpoint of a small interval in panel `k`, in exact rational arithmetic. -/
def node (N n k : ℕ) (i : Fin n) : ℚ :=
  ((k : ℚ) + ((i.val : ℚ) + 1 / 2) / n) / N

theorem node_cast (N n k : ℕ) (i : Fin n) : (node N n k i : ℝ) = nodes N n k i :=
  rationalNode_cast N n k i

/-- Coefficients of `c + (u + v X) p`. The carry `c` enters the constant term. -/
def linear (u v : ℚ) : ℚ → List ℚ → List ℚ
  | c, [] => [c]
  | c, a :: p => (c + u * a) :: linear u v (v * a) p

/-- Multiply the linear basis divisors indexed by the supplied list. -/
def factors (x : Fin n → ℚ) (i : Fin n) : List (Fin n) → List ℚ
  | [] => [1]
  | j :: js =>
    let d := (x i - x j)⁻¹
    linear (-(d * x j)) d 0 (factors x i js)

/-- All indices except the basis index, in increasing order. -/
def others (i : Fin n) : List (Fin n) := (List.finRange n).filter (· != i)

/-- Exact integral of the coefficient list multiplied by `X^j`. -/
def integrate (a b : ℚ) : ℕ → List ℚ → ℚ
  | _, [] => 0
  | j, c :: p => c * ((b ^ (j + 1) - a ^ (j + 1)) / ((j : ℚ) + 1)) +
      integrate a b (j + 1) p

/-- One exact weight, including the width of the panel. -/
def weight (N n k : ℕ) (i : Fin n) : ℚ :=
  integrate ((k : ℚ) / N) (((k : ℚ) + 1) / N) 0 (factors (node N n k) i (others i))

/-- Evaluate a quadrature of rational samples using only finite rational operations. -/
def rationalRule (N n : ℕ) (f : ℚ → ℚ) : ℚ :=
  ∑ k ∈ Finset.range N, ∑ i : Fin n, weight N n k i * f (node N n k i)

/-- Store the panel-independent weights once, using the unit panel for
the polynomial computation and rescaling by the common panel width. -/
@[noinline] def weightTable (N n : ℕ) : Vector ℚ n :=
  Vector.ofFn fun i => weight 1 n 0 i / N

/-- All panels reuse one table of `n` rational weights. -/
def cachedRule (N n : ℕ) (f : ℚ → ℚ) : ℚ :=
  let w := weightTable N n
  ∑ k ∈ Finset.range N, ∑ i : Fin n, w.get i * f (node N n k i)

/-- Two corner choices and one choice of exponential in the sine. -/
abbrev Choice := Bool × Bool × Bool

def sign (b : Bool) : ℚ := if b then 1 else -1

/-- After extracting `1/π`, this rational number divided by `I` gives
the complex coefficient of the selected exponential. -/
def amplitude (N n k : ℕ) (i : Fin n) (p : Choice) : ℚ :=
  sign p.1 * sign p.2.1 * sign p.2.2 * weight N n k i / (4 * node N n k i)

end Rational

noncomputable section

section Correctness

open Polynomial

/-- The real polynomial represented by a coefficient list, evaluated by Horner's rule. -/
def value : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: p, t => (a : ℝ) + t * value p t

theorem continuous_value (p : List ℚ) : Continuous (value p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

theorem value_linear (u v c : ℚ) (p : List ℚ) (t : ℝ) :
    value (linear u v c p) t = (c : ℝ) + (u + v * t) * value p t := by
  induction p generalizing c with
  | nil => simp [linear, value]
  | cons a p ih =>
    rw [linear, value, ih, value]
    push_cast
    ring

theorem value_factors (x : Fin n → ℚ) (i : Fin n) (js : List (Fin n)) (t : ℝ) :
    value (factors x i js) t =
      (js.map (fun j => ((x i : ℝ) - x j)⁻¹ * (t - x j))).prod := by
  induction js with
  | nil => simp [factors, value]
  | cons j js ih =>
    rw [factors, value_linear, ih, List.map_cons, List.prod_cons]
    push_cast
    ring

theorem value_basis (N n k : ℕ) (i : Fin n) (t : ℝ) :
    value (factors (node N n k) i (others i)) t =
      (Lagrange.basis Finset.univ (nodes N n k) i).eval t := by
  have hn : (others i).Nodup := (List.nodup_finRange n).filter _
  have he : (others i).toFinset = Finset.univ.erase i := by
    ext j
    simp [others]
  rw [value_factors, ← List.prod_toFinset _ hn, he]
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    eval_mul, eval_sub, eval_C, eval_X, node_cast]

theorem integrate_cast (a b : ℚ) (j : ℕ) (p : List ℚ) :
    (integrate a b j p : ℝ) = ∫ t in (a : ℝ)..(b : ℝ), value p t * t ^ j := by
  induction p generalizing j with
  | nil => simp [integrate, value]
  | cons c p ih =>
    have hv (t : ℝ) : value (c :: p) t * t ^ j =
        (c : ℝ) * t ^ j + value p t * t ^ (j + 1) := by rw [value]; ring
    have hc : Continuous (fun t : ℝ => (c : ℝ) * t ^ j) := by fun_prop
    have hp : Continuous (fun t : ℝ => value p t * t ^ (j + 1)) :=
      (continuous_value p).mul (continuous_id.pow (j + 1))
    simp_rw [hv]
    rw [integrate, Rat.cast_add, ih (j + 1),
      intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow]
    simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_one]

/-- The executable weight equals the integral of the real Lagrange basis
at the actual panel midpoints. -/
theorem weight_cast (N n k : ℕ) (i : Fin n) :
    (weight N n k i : ℝ) = nodeWeight N n k i := by
  rw [weight, integrate_cast, nodeWeight]
  simp only [value_basis, pow_zero, mul_one, endpoint, Rat.cast_div, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_one, Nat.cast_add, Nat.cast_one]

private theorem basis_rescale (hN : 0 < N) (k : ℕ) (i : Fin n) (t : ℝ) :
    (Lagrange.basis Finset.univ (nodes N n k) i).eval (((k : ℝ) + t) / N) =
      (Lagrange.basis Finset.univ (nodes 1 n 0) i).eval t := by
  have h (u w : ℝ) :
      (((k : ℝ) + u) / N - (k + w) / N)⁻¹ * (((k : ℝ) + t) / N - (k + w) / N) =
        (u - w)⁻¹ * (t - w) := by
    rw [← sub_div, ← sub_div, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, inv_div]
    field_simp
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub,
    eval_X, nodes, Nat.cast_zero, Nat.cast_one, zero_add, div_one, h]

/-- All panels share exactly the same weights. Translation cancels in
the basis factors and dilation only changes the measure of integration. -/
theorem weight_rescale (N n k : ℕ) (i : Fin n) :
    weight N n k i = weight 1 n 0 i / N := by
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_div, weight_cast, weight_cast, Rat.cast_natCast]
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [nodeWeight, endpoint]
  have h : (N : ℝ) ≠ 0 := by positivity
  have he := intervalIntegral.integral_comp_add_div (a := 0) (b := 1)
    (fun t => (Lagrange.basis Finset.univ (nodes N n k) i).eval t) h ((k : ℝ) / N)
  simp only [← add_div, add_zero, basis_rescale hN, smul_eq_mul] at he
  rw [eq_div_iff h, mul_comm]
  simpa only [nodeWeight, endpoint, Nat.cast_add, Nat.cast_zero, Nat.cast_one, zero_add, div_one]
    using he.symm

theorem weightTable_get (N n k : ℕ) (i : Fin n) :
    (weightTable N n).get i = weight N n k i := by
  rw [weight_rescale N n k]
  simp [weightTable]

theorem cachedRule_eq (N n : ℕ) (f : ℚ → ℚ) :
    cachedRule N n f = rationalRule N n f := by
  unfold cachedRule rationalRule
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [weightTable_get N n k i]

theorem quadrature_eq (N n : ℕ) (f : ℝ → ℝ) :
    quadrature N n f =
      ∑ k ∈ Finset.range N, ∑ i : Fin n, (weight N n k i : ℝ) * f (node N n k i) := by
  simp only [quadrature, weight_cast, node_cast]

theorem rationalRule_cast (N n : ℕ) (f : ℚ → ℚ) (g : ℝ → ℝ)
    (hg : ∀ t : ℚ, (f t : ℝ) = g t) :
    (rationalRule N n f : ℝ) = quadrature N n g := by
  simp only [rationalRule, quadrature_eq, Rat.cast_sum, Rat.cast_mul, hg]

/-- All rational moments of degree strictly below the number of points
per panel are integrated exactly. -/
theorem rationalRule_power (hN : 0 < N) (hk : k < n) :
    rationalRule N n (fun t => t ^ k) = 1 / ((k : ℚ) + 1) := by
  have he := quadrature_error (n := n) (M := 0) (R := 1) (f := fun t => t ^ k)
    (by fun_prop) hN le_rfl one_pos (by
      intro t _
      simp [Nat.descFactorial_of_lt hk])
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero, integral_pow] at he
  have hc := rationalRule_cast N n (fun t => t ^ k) (fun t => t ^ k) (by intros; push_cast; rfl)
  rw [← he] at hc
  apply Rat.cast_injective (α := ℝ)
  simpa using hc

theorem sum_weight (hN : 0 < N) (hn : 0 < n) :
    (∑ k ∈ Finset.range N, ∑ i : Fin n, weight N n k i) = 1 := by
  simpa [rationalRule] using rationalRule_power hN hn

/-- Exact integration of an arbitrary rational polynomial given by its
first `n` coefficients. -/
theorem rationalRule_polynomial (hN : 0 < N) (a : Fin n → ℚ) :
    rationalRule N n (fun t => ∑ j, a j * t ^ j.val) =
      ∑ j, a j / ((j.val : ℚ) + 1) := by
  have h (k : ℕ) :
      (∑ i : Fin n, weight N n k i * ∑ j, a j * node N n k i ^ j.val) =
        ∑ j, ∑ i : Fin n, a j * (weight N n k i * node N n k i ^ j.val) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [rationalRule, h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← Finset.mul_sum]
  change a j * rationalRule N n (fun t => t ^ j.val) = _
  rw [rationalRule_power hN j.isLt, ← mul_div_assoc, mul_one]

end Correctness

section Bounds

open Polynomial

/-- Equally spaced nodes match the complex Lagrange basis used for the
factorial denominator estimate. -/
private theorem basis_cast (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (t : ℝ) :
    (((Lagrange.basis Finset.univ x i).eval t : ℝ) : ℂ) =
      CauchyInterpolation.weight (fun j => (x j : ℂ)) i t := by
  simp only [CauchyInterpolation.weight, Lagrange.basis, Lagrange.basisDivisor,
    eval_prod, eval_mul, eval_C, eval_sub, eval_X, Complex.ofReal_prod, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_inv]

private theorem nodes_eq (N n k : ℕ) :
    (fun j => (nodes N (n + 1) k j : ℂ)) = CauchyInterpolation.realNodes n
      (nodes N (n + 1) k 0) (1 / (N : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  funext j
  unfold CauchyInterpolation.realNodes
  apply congrArg Complex.ofReal
  simp only [nodes, Fin.val_zero, Nat.cast_zero]
  ring

private theorem panel_dist (hN : 0 < N) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.uIoc (endpoint N k) (endpoint N (k + 1))) (i : Fin n) :
    ‖(t : ℂ) - (nodes N n k i : ℂ)‖ ≤ 1 / N := by
  have he : endpoint N k ≤ endpoint N (k + 1) := by
    rw [← sub_nonneg, endpoint_sub]
    positivity
  rw [Set.uIoc_of_le he] at ht
  have hi := nodes_mem hN k i
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← endpoint_sub N k, abs_le]
  constructor <;> linarith [ht.1, ht.2, hi.1, hi.2]

theorem weight_abs_le (hN : 0 < N) (k : ℕ) (i : Fin (n + 1)) :
    |(weight N (n + 1) k i : ℝ)| ≤
      (((n + 1 : ℕ) : ℝ) ^ n / n.factorial * n.choose i.val) * (1 / N) := by
  let s : ℝ := 1 / N / ((n + 1 : ℕ) : ℝ)
  have hs : 0 < s := by unfold s; positivity
  let a := nodes N (n + 1) k 0
  have hb (t : ℝ) (ht : t ∈ Set.uIoc (endpoint N k) (endpoint N (k + 1))) :
      ‖(Lagrange.basis Finset.univ (nodes N (n + 1) k) i).eval t‖ ≤
        ((n + 1 : ℕ) : ℝ) ^ n / n.factorial * n.choose i.val := by
    have hd (j : Fin (n + 1)) :
        ‖(t : ℂ) - CauchyInterpolation.realNodes n a s j‖ ≤ 1 / N := by
      rw [← show (fun j => (nodes N (n + 1) k j : ℂ)) =
        CauchyInterpolation.realNodes n a s from nodes_eq N n k]
      exact panel_dist hN k ht j
    have he : 1 / (N : ℝ) / s = ((n + 1 : ℕ) : ℝ) := by unfold s; field_simp
    have h := CauchyInterpolation.weight_le_choose hs hd i
    rw [he] at h
    rw [← Complex.norm_real, basis_cast, nodes_eq]
    exact h
  rw [weight_cast, nodeWeight, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [endpoint_sub, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)] at h
  exact h

private theorem panel_mass (hN : 0 < N) (n k : ℕ) :
    (∑ i : Fin (n + 1), |(weight N (n + 1) k i : ℝ)|) ≤
      ((2 * ((n + 1 : ℕ) : ℝ)) ^ n / n.factorial) * (1 / N) := by
  have hc : (∑ i : Fin (n + 1), (n.choose i.val : ℝ)) = 2 ^ n := by
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (Nat.choose n), Nat.sum_range_choose]
    push_cast
    rfl
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => weight_abs_le hN k i)).trans_eq ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, hc, mul_pow]
  ring

theorem total_weight_factorial (hN : 0 < N) (n : ℕ) :
    (∑ k ∈ Finset.range N, ∑ i : Fin (n + 1), |(weight N (n + 1) k i : ℝ)|) ≤
      (2 * ((n + 1 : ℕ) : ℝ)) ^ n / n.factorial := by
  refine (Finset.sum_le_sum (fun k _ => panel_mass hN n k)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem factorial_bound (n : ℕ) :
    (2 * ((n + 1 : ℕ) : ℝ)) ^ n / n.factorial ≤ 2 ^ (3 * (n + 1)) := by
  have h : Real.exp ((n + 1 : ℕ) : ℝ) ≤ 3 ^ (n + 1) := by
    convert! pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le (n + 1) using 1
    rw [← Real.exp_nat_mul, mul_one]
  rw [mul_pow, mul_div_assoc]
  calc
    _ ≤ 2 ^ n * 3 ^ (n + 1) :=
      mul_le_mul_of_nonneg_left
        ((Real.pow_div_factorial_le_exp _ (by positivity) n).trans h) (by positivity)
    _ ≤ 2 ^ (n + 1) * 4 ^ (n + 1) := by gcongr <;> norm_num
    _ = _ := by rw [← mul_pow, pow_mul]; norm_num

/-- Absolute weight budget over all panels, valid for all node counts. -/
theorem total_weight_le (N n : ℕ) :
    (∑ k ∈ Finset.range N, ∑ i : Fin n, |(weight N n k i : ℝ)|) ≤ 2 ^ (3 * n) := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  cases n with
  | zero => simp
  | succ n => exact (total_weight_factorial hN n).trans (factorial_bound n)

theorem total_weight_rat (N n : ℕ) :
    (∑ k ∈ Finset.range N, ∑ i : Fin n, |weight N n k i|) ≤ (2 : ℚ) ^ (3 * n) := by
  exact_mod_cast total_weight_le N n

end Bounds

section Expansion

open Real

theorem node_pos (hN : 0 < N) (k : ℕ) (i : Fin n) : 0 < node N n k i := by
  have h := nodes_pos hN k i
  rw [← node_cast] at h
  exact_mod_cast h

/-- The smallest midpoint in the first panel controls every reciprocal node. -/
theorem inv_node_le (hN : 0 < N) (k : ℕ) (i : Fin n) :
    (node N n k i : ℝ)⁻¹ ≤ 2 * (N : ℝ) * n := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  rw [node_cast, inv_le_iff_one_le_mul₀ (nodes_pos hN k i), nodes]
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) i.val,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) n)]

theorem node_lower (hN : 0 < N) (k : ℕ) (i : Fin n) :
    1 / (2 * (N : ℚ) * n) ≤ node N n k i := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  rw [one_div, inv_le_comm₀ (by positivity) (node_pos hN k i)]
  exact_mod_cast inv_node_le hN k i

private def scalar (w v : ℚ) (b : Bool) : ℂ :=
  (sign b : ℂ) * (w : ℂ) / (4 * (v : ℂ)) / Complex.I

/-- The complex coefficient with the common `1/π` factored out. -/
def coefficient (N n k : ℕ) (i : Fin n) (p : Choice) : ℂ :=
  (sign p.1 : ℂ) * (sign p.2.1 : ℂ) * scalar (weight N n k i) (node N n k i) p.2.2

theorem coefficient_eq (N n k : ℕ) (i : Fin n) (p : Choice) :
    coefficient N n k i p = (amplitude N n k i p : ℂ) / Complex.I := by
  unfold coefficient scalar amplitude
  push_cast
  ring

/-- One of the two complex exponentials at a single corner. -/
def mode (ε z₁ z₂ v x y : ℝ) (b : Bool) : ℂ :=
  ((Plackett.envelope v x y * exp (-π * ε * (z₁ ^ 2 + z₂ ^ 2)) : ℝ) : ℂ) *
    Complex.exp ((sign b : ℂ) * (Plackett.phase v x y : ℂ) * Complex.I)

theorem mode_as_exp (ε z₁ z₂ v x y : ℝ) (b : Bool) :
    mode ε z₁ z₂ v x y b =
    Complex.exp (((-π * (ε * (z₁ ^ 2 + z₂ ^ 2) + Plackett.A v ^ 2 * (x ^ 2 + y ^ 2)) : ℝ) : ℂ)
      + (sign b : ℂ) * (Plackett.phase v x y : ℂ) * Complex.I) := by
  rw [mode, Plackett.envelope, ← exp_add, Complex.ofReal_exp, ← Complex.exp_add]
  congr 3
  ring

private theorem sine_scalar (w v : ℚ) (t : ℝ) :
    (∑ b : Bool, scalar w v b * Complex.exp ((sign b : ℂ) * t * Complex.I)) =
      (w : ℂ) * (Real.sin t : ℂ) / (2 * (v : ℂ)) := by
  simp only [Fintype.sum_bool, scalar, sign, if_true, Bool.false_eq_true, if_false,
    Rat.cast_neg, Rat.cast_one, one_mul, neg_one_mul, Complex.ofReal_sin, Complex.sin,
    div_eq_mul_inv, Complex.inv_I]
  ring

private theorem two_modes (w v : ℚ) (hv : 0 < v) (ε z₁ z₂ x y : ℝ) :
    (∑ b : Bool, scalar w v b * mode ε z₁ z₂ v x y b) =
      (π : ℂ) * w * ((Plackett.extendedK v x y * exp (-π * ε * (z₁ ^ 2 + z₂ ^ 2)) : ℝ) : ℂ) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hv'' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  calc
    _ = ((Plackett.envelope v x y * exp (-π * ε * (z₁ ^ 2 + z₂ ^ 2)) : ℝ) : ℂ) *
        ∑ b : Bool, scalar w v b * Complex.exp
          ((sign b : ℂ) * (Plackett.phase v x y : ℂ) * Complex.I) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
      rw [sine_scalar, Plackett.extendedK, if_neg hv', Plackett.K]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.ofReal_ratCast]
      field_simp

/-- Select the upper or lower endpoint in each coordinate. -/
def choiceMode (ε z₁ z₂ x₀ x₁ y₀ y₁ v : ℝ) (p : Choice) : ℂ :=
  mode ε z₁ z₂ v (if p.1 then x₁ else x₀) (if p.2.1 then y₁ else y₀) p.2.2

/-- Exactly eight signed exponentials make the damped four-corner value
multiplied by its node weight and the factor `π`. -/
theorem node_expansion (hN : 0 < N) (k : ℕ) (i : Fin n) (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) :
    (∑ p : Choice, coefficient N n k i p *
      choiceMode ε z₁ z₂ x₀ x₁ y₀ y₁ (node N n k i) p) =
    (π : ℂ) * (weight N n k i : ℂ) *
      (realCorners ε z₁ z₂ x₀ x₁ y₀ y₁ (node N n k i) : ℂ) := by
  have h (a b : Bool) :
      (∑ s : Bool, coefficient N n k i (a, b, s) *
        choiceMode ε z₁ z₂ x₀ x₁ y₀ y₁ (node N n k i) (a, b, s)) =
        (sign a : ℂ) * (sign b : ℂ) * ((π : ℂ) * (weight N n k i : ℂ) *
          ((Plackett.extendedK (node N n k i) (if a then x₁ else x₀) (if b then y₁ else y₀) *
            exp (-π * ε * (z₁ ^ 2 + z₂ ^ 2)) : ℝ) : ℂ)) := by
    rw [← two_modes _ _ (node_pos hN k i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  simp only [Fintype.sum_prod_type, h]
  simp only [Fintype.sum_bool, sign, if_true, Bool.false_eq_true, if_false,
    Rat.cast_neg, Rat.cast_one, realCorners, Plackett.cornerKernel,
    Complex.ofReal_mul, Complex.ofReal_sub]
  ring

/-- Evaluation of the entire paired quadrature as a finite exponential sum. -/
def expansion (N n : ℕ) (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range N, ∑ i : Fin n, ∑ p : Choice, coefficient N n k i p *
    choiceMode ε z₁ z₂ x₀ x₁ y₀ y₁ (node N n k i) p

theorem expansion_eq (hN : 0 < N) (n : ℕ) (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) :
    expansion N n ε z₁ z₂ x₀ x₁ y₀ y₁ =
      (π : ℂ) * (quadrature N n (realCorners ε z₁ z₂ x₀ x₁ y₀ y₁) : ℂ) := by
  simp only [expansion, node_expansion hN, quadrature_eq, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_ratCast, Finset.mul_sum, mul_assoc]

@[simp] theorem expansion_zero (N : ℕ) (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) :
    expansion N 0 ε z₁ z₂ x₀ x₁ y₀ y₁ = 0 := by
  simp [expansion]

end Expansion

section Mass

private theorem norm_sign (b : Bool) : |(sign b : ℝ)| = 1 := by cases b <;> simp [sign]

theorem norm_coefficient (hN : 0 < N) (k : ℕ) (i : Fin n) (p : Choice) :
    ‖coefficient N n k i p‖ = |(weight N n k i : ℝ)| / (4 * (node N n k i : ℝ)) := by
  have hp : 0 < (node N n k i : ℝ) := by exact_mod_cast node_pos hN k i
  simp only [coefficient, scalar, norm_mul, norm_div, norm_sign, one_mul, Complex.norm_I, div_one,
    Complex.norm_ratCast, Complex.norm_ofNat, abs_of_pos hp]

/-- `8 = 2 · 2 · 2` accounts for both endpoints of each coordinate and both
signs of the complex phase. -/
theorem node_mass (hN : 0 < N) (k : ℕ) (i : Fin n) :
    (∑ p : Choice, ‖coefficient N n k i p‖) ≤
      (4 * (N : ℝ) * n) * |(weight N n k i : ℝ)| := by
  have hcard : Fintype.card Choice = 8 := by simp [Choice]
  simp only [norm_coefficient hN, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  push_cast
  calc
    _ = 2 * (node N n k i : ℝ)⁻¹ * |(weight N n k i : ℝ)| := by ring
    _ ≤ 2 * (2 * (N : ℝ) * n) * |(weight N n k i : ℝ)| := by
      gcongr
      exact inv_node_le hN k i
    _ = _ := by ring

/-- Absolute coefficient sum of one complete paired rule after extracting `1/π`. -/
def mass (N n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, ∑ i : Fin n, ∑ p : Choice, ‖coefficient N n k i p‖

theorem mass_eq_amplitude (N n : ℕ) :
    mass N n = ∑ k ∈ Finset.range N, ∑ i : Fin n, ∑ p : Choice,
      |(amplitude N n k i p : ℝ)| := by
  simp only [mass, coefficient_eq, norm_div, Complex.norm_I, div_one, Complex.norm_ratCast]

theorem mass_le (hN : 0 < N) (n : ℕ) :
    mass N n ≤ 4 * (N : ℝ) * n * 2 ^ (3 * n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_weight_le N n)
    (by positivity : 0 ≤ 4 * (N : ℝ) * n))
  unfold mass
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => node_mass hN k i

theorem inv_node_le_paired (k : ℕ) (i : Fin n) :
    (node (2 ^ 14) n k i : ℝ)⁻¹ ≤ 2 ^ 15 * n := by
  refine (inv_node_le (N := 2 ^ 14) (by positivity) k i).trans_eq ?_
  norm_num

private theorem mass_envelope {m : ℕ} (hn : n ≤ m) :
    mass (2 ^ 14) n ≤ (2 : ℝ) ^ 16 * 2 ^ m * 2 ^ (3 * m) := by
  have h : (n : ℝ) ≤ 2 ^ m :=
    by exact_mod_cast (hn.trans (Nat.lt_two_pow_self.le : m ≤ 2 ^ m))
  refine (mass_le (N := 2 ^ 14) (by positivity) n).trans ?_
  have hd : 4 * (↑(2 ^ 14 : ℕ) : ℝ) = 2 ^ 16 := by norm_num
  rw [hd]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity))
    (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)

/-- The current rule minus its predecessor uses both coefficient families.
The sign reversal on the second family leaves its absolute mass unchanged. -/
theorem increment_mass_le {m : ℕ} (hm : 64 ≤ m) (hn : n ≤ m) :
    mass (2 ^ 14) m + mass (2 ^ 14) n ≤ (2 : ℝ) ^ (5 * m) := by
  refine (add_le_add (mass_envelope (le_refl m)) (mass_envelope hn)).trans ?_
  rw [← two_mul, ← pow_add, ← pow_add, ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def count (j : ℕ) : ℕ := 64 * 2 ^ j

def previous (j : ℕ) : ℕ := if j = 0 then 0 else count (j - 1)

theorem level_mass_le (j : ℕ) :
    mass (2 ^ 14) (count j) + mass (2 ^ 14) (previous j) ≤ (2 : ℝ) ^ (5 * count j) := by
  apply increment_mass_le
  · exact Nat.le_mul_of_pos_right _ (by positivity)
  · rw [previous]
    split
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

end Mass

section Link

open Real

/-- The finite exponential sum inherits the real quadrature error bound
after multiplication by the common factor `1/π`. -/
theorem expansion_error (n : ℕ) {ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ}
    (hε : 2 ≤ ε) (hx₀ : Admissible z₁ x₀) (hx₁ : Admissible z₁ x₁)
    (hy₀ : Admissible z₂ y₀) (hy₁ : Admissible z₂ y₁) :
    ‖(((Plackett.Φ x₁ - Plackett.Φ x₀) * (Plackett.Φ y₁ - Plackett.Φ y₀) *
        exp (-π * ε * (z₁ ^ 2 + z₂ ^ 2)) : ℝ) : ℂ) -
      expansion (2 ^ 14) n ε z₁ z₂ x₀ x₁ y₀ y₁ / (π : ℂ)‖ ≤
      2 ^ 12 * (1 / 4 : ℝ) ^ n * exp (-π * (z₁ ^ 2 + z₂ ^ 2)) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  rw [expansion_eq (by positivity : 0 < (2 ^ 14 : ℕ)), mul_div_cancel_left₀ _ hπ,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact pair_quadrature n hε hx₀ hx₁ hy₀ hy₁

theorem increment_eq (j : ℕ) (ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) :
    expansion (2 ^ 14) (count j) ε z₁ z₂ x₀ x₁ y₀ y₁ -
      expansion (2 ^ 14) (previous j) ε z₁ z₂ x₀ x₁ y₀ y₁ =
    (π : ℂ) * ((pairedRule (count j) ε z₁ z₂ x₀ x₁ y₀ y₁ -
      pairedRule (previous j) ε z₁ z₂ x₀ x₁ y₀ y₁ : ℝ) : ℂ) := by
  simp only [expansion_eq (by positivity : 0 < (2 ^ 14 : ℕ)), pairedRule,
    Complex.ofReal_sub, mul_sub]

end Link

end

end DLog.PairWeights
