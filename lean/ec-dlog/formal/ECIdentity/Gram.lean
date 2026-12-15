import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
open scoped ComplexConjugate

/-!
# Stability of reconstruction from one column of an approximate Gram matrix

The functions `diag` and `col` hold the available diagonal and the one
selected column. No estimate on any other entry is used. The tolerance
for the recursive call is `τ / 4`. The returned sum may additionally be
rounded by up to one quarter of the absolute error budget.

The rational phase identities, integer parity changes of variables and
the half-turn character filter are verified independently below.
All statements are finite, with absolute complex errors. They do not
assume an algorithm for evaluating the bilinear Gaussian sums.
-/

namespace ECIdentity.Gram

variable {ι : Type*} {s : Finset ι} {A diag col : ι → ℂ}
  {a : ι} {τ δ : ℝ}

/-- Any maximizer of the real part of the computed diagonal is admissible. -/
def IsPivot (s : Finset ι) (diag : ι → ℂ) (a : ι) : Prop :=
  a ∈ s ∧ ∀ i ∈ s, (diag i).re ≤ (diag a).re

theorem exists_pivot (diag : ι → ℂ) (hs : s.Nonempty) :
    ∃ a, IsPivot s diag a :=
  s.exists_max_image (fun i => (diag i).re) hs

/-- Only real parts of the diagonal are compared, even when the
computed diagonal has a spurious imaginary part. -/
theorem diag_error {z d : ℂ} (h : ‖d - z * conj z‖ ≤ τ ^ 2 / 4) :
    |d.re - ‖z‖ ^ 2| ≤ τ ^ 2 / 4 := by
  have he := (Complex.abs_re_le_norm _).trans h
  simpa only [Complex.sub_re, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] using he

theorem small_entries (ht : 0 < τ) (ha : IsPivot s diag a)
    (hd : ∀ i ∈ s, ‖diag i - A i * conj (A i)‖ ≤ τ ^ 2 / 4)
    (hs : (diag a).re ≤ 4 * τ ^ 2) :
    ∀ i ∈ s, ‖A i‖ < 3 * τ := by
  intro i hi
  have hl := (abs_le.mp (diag_error (hd i hi))).1
  have hu := (ha.2 i hi).trans hs
  by_contra! hb
  nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ 3 * τ) hb]

/-- If the test for returning zero fails, the true size of the chosen
entry exceeds τ. Every other entry is controlled by that one. -/
theorem large_pivot (ha : IsPivot s diag a)
    (hd : ∀ i ∈ s, ‖diag i - A i * conj (A i)‖ ≤ τ ^ 2 / 4)
    (hs : 4 * τ ^ 2 < (diag a).re) :
    τ < ‖A a‖ ∧ ∀ i ∈ s, ‖A i‖ ≤ 2 * ‖A a‖ := by
  have hda := (abs_le.mp (diag_error (hd a ha.1))).2
  have hsize : τ < ‖A a‖ := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (norm_nonneg (A a)) h]
  refine ⟨hsize, ?_⟩
  intro i hi
  have hdi := (abs_le.mp (diag_error (hd i hi))).1
  have hmax := ha.2 i hi
  by_contra! h
  nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ 2 * ‖A a‖) h.le]

/-- An approximate recursive value is separated from zero. -/
theorem denominator_lower {z w : ℂ} (h : ‖w - z‖ ≤ τ / 4) :
    ‖z‖ - τ / 4 ≤ ‖conj w‖ := by
  rw [Complex.norm_conj]
  have h' := norm_sub_norm_le z w
  rw [norm_sub_rev] at h'
  linarith

/-- Stability of one division. The division is by the conjugate of the
recursive value and uses an approximate entry of the pivot column. -/
theorem entry_error {x z g w : ℂ}
    (ht : 0 < τ) (hz : τ < ‖z‖) (hx : ‖x‖ ≤ 2 * ‖z‖)
    (hg : ‖g - x * conj z‖ ≤ τ ^ 2 / 4) (hw : ‖w - z‖ ≤ τ / 4) :
    ‖g / conj w - x‖ ≤ τ := by
  have hd := denominator_lower hw
  have hp : 0 < ‖conj w‖ := by linarith
  have hn : conj w ≠ 0 := norm_pos_iff.mp hp
  rw [div_sub' hn, norm_div, div_le_iff₀ hp]
  calc
    _ = ‖(g - x * conj z) - x * conj (w - z)‖ := by
      rw [map_sub]
      congr 1
      ring
    _ ≤ ‖g - x * conj z‖ + ‖x * conj (w - z)‖ := norm_sub_le _ _
    _ ≤ τ ^ 2 / 4 + 2 * ‖z‖ * (τ / 4) := by
      rw [norm_mul, Complex.norm_conj]
      exact add_le_add hg (mul_le_mul hx hw (norm_nonneg _) (by positivity))
    _ ≤ τ * ‖conj w‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hd ht.le,
        mul_le_mul_of_nonneg_left hz.le ht.le]

/-- The column is summed before the single complex division. -/
theorem column_error {w : ℂ}
    (ht : 0 < τ) (ha : IsPivot s diag a)
    (hd : ∀ i ∈ s, ‖diag i - A i * conj (A i)‖ ≤ τ ^ 2 / 4)
    (hs : 4 * τ ^ 2 < (diag a).re)
    (hc : ∀ i ∈ s, ‖col i - A i * conj (A a)‖ ≤ τ ^ 2 / 4)
    (hw : ‖w - A a‖ ≤ τ / 4) :
    ‖(∑ i ∈ s, col i) / conj w - ∑ i ∈ s, A i‖ ≤ s.card * τ := by
  obtain ⟨hz, hx⟩ := large_pivot ha hd hs
  rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [← div_eq_mul_inv]
  calc
    _ ≤ ∑ _i ∈ s, τ := norm_sum_le_of_le s (fun i hi =>
      entry_error ht hz (hx i hi) (hc i hi) hw)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Full tolerance check for a threshold of `4 * τ^2` and
`τ = δ / (16 * card s)`. The first implication has no hypothesis on a
recursive result or a selected column. The second permits any one recursive
approximation satisfying the stated absolute tolerance. -/
theorem one_child_bound (hp : 0 < δ) (ha : IsPivot s diag a)
    (ht : τ = δ / (16 * (s.card : ℝ)))
    (hd : ∀ i ∈ s, ‖diag i - A i * conj (A i)‖ ≤ τ ^ 2 / 4) :
    ((diag a).re ≤ 4 * τ ^ 2 → ‖(0:ℂ) - ∑ i ∈ s, A i‖ < δ) ∧
    (4 * τ ^ 2 < (diag a).re →
      ∀ (col : ι → ℂ) (w out : ℂ),
        (∀ i ∈ s, ‖col i - A i * conj (A a)‖ ≤ τ ^ 2 / 4) →
        ‖w - A a‖ ≤ τ / 4 →
        ‖out - (∑ i ∈ s, col i) / conj w‖ ≤ δ / 4 →
        w ≠ 0 ∧ ‖out - ∑ i ∈ s, A i‖ < δ) := by
  have hsN : s.Nonempty := ⟨a, ha.1⟩
  have hnp : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hsN
  have htpos : 0 < τ := by rw [ht]; positivity
  have heq : τ * (16 * (s.card : ℝ)) = δ :=
    (eq_div_iff (by positivity : 16 * (s.card : ℝ) ≠ 0)).mp ht
  constructor
  · intro hs
    rw [zero_sub, norm_neg]
    calc
      _ ≤ ∑ _i ∈ s, 3 * τ := norm_sum_le_of_le s
        (fun i hi => (small_entries htpos ha hd hs i hi).le)
      _ = (s.card : ℝ) * (3 * τ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < δ := by linarith
  · intro hs col w out hc hw hr
    obtain ⟨hz, _⟩ := large_pivot ha hd hs
    have hdw := denominator_lower hw
    rw [Complex.norm_conj] at hdw
    refine ⟨norm_pos_iff.mp (by linarith), ?_⟩
    have hcol := column_error htpos ha hd hs hc hw
    calc
      _ ≤ ‖out - (∑ i ∈ s, col i) / conj w‖ +
          ‖(∑ i ∈ s, col i) / conj w - ∑ i ∈ s, A i‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ / 4 + s.card * τ := add_le_add hr hcol
      _ < δ := by linarith

/-- Every diagonal maximum admits the above error guarantee, so the
choice of deterministic tie rule is immaterial. -/
theorem error_with_pivot (diag A : ι → ℂ) (hs : s.Nonempty)
    (hp : 0 < δ) (ht : τ = δ / (16 * (s.card : ℝ)))
    (hd : ∀ i ∈ s, ‖diag i - A i * conj (A i)‖ ≤ τ ^ 2 / 4) :
    ∃ a, IsPivot s diag a ∧
      (if (diag a).re ≤ 4 * τ ^ 2 then ‖(0:ℂ) - ∑ i ∈ s, A i‖ < δ
       else ∀ (col : ι → ℂ) (w out : ℂ),
          (∀ i ∈ s, ‖col i - A i * conj (A a)‖ ≤ τ ^ 2 / 4) →
          ‖w - A a‖ ≤ τ / 4 →
          ‖out - (∑ i ∈ s, col i) / conj w‖ ≤ δ / 4 →
          w ≠ 0 ∧ ‖out - ∑ i ∈ s, A i‖ < δ) := by
  obtain ⟨a, ha⟩ := exists_pivot diag hs
  refine ⟨a, ha, ?_⟩
  obtain ⟨hsmall, hbig⟩ := one_child_bound hp ha ht hd
  split
  · exact hsmall ‹_›
  · exact hbig (lt_of_not_ge ‹_›)

section Transform

/-- Sum/difference coordinates give a bijection onto exactly the
same-parity pairs. Either coordinate may be negative. -/
def sameParityEquiv (ι : Type*) :
    ((ι → ℤ) × (ι → ℤ)) ≃
      {p : (ι → ℤ) × (ι → ℤ) // ∀ i, p.1 i % 2 = p.2 i % 2} where
  toFun p := ⟨(fun i => p.1 i + p.2 i, fun i => p.1 i - p.2 i), by
    intro i
    dsimp
    omega⟩
  invFun p := (fun i => (p.1.1 i + p.1.2 i) / 2, fun i => (p.1.1 i - p.1.2 i) / 2)
  left_inv p := by
    ext i <;> dsimp <;> omega
  right_inv p := by
    apply Subtype.ext
    ext i <;> dsimp <;> have h := p.2 i <;> omega

/-- A matrix expression written explicitly to specify the index order. -/
def bilinear (s : Finset ι) (C : ι → ι → ℚ) (x y : ι → ℚ) : ℚ :=
  ∑ i ∈ s, ∑ j ∈ s, x i * C i j * y j

theorem symmetric (C : ι → ι → ℚ) (hC : ∀ i j, C i j = C j i)
    (s : Finset ι) (x y : ι → ℚ) :
    bilinear s C x y = bilinear s C y x := by
  unfold bilinear
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hC i j]
  ring

/-- Every quadratic difference, including a singular form, becomes
bilinear in the sum and difference coordinates. -/
theorem polarization (C : ι → ι → ℚ) (hC : ∀ i j, C i j = C j i)
    (s : Finset ι) (x y : ι → ℚ) :
    bilinear s C (x+y) (x-y) = bilinear s C x x - bilinear s C y y := by
  calc
    _ = bilinear s C x x - bilinear s C y y +
        (bilinear s C y x - bilinear s C x y) := by
      unfold bilinear
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    _ = _ := by rw [symmetric C hC s y x, sub_self, add_zero]

/-- Exact transformation of both the quadratic and affine pieces. -/
theorem phase_difference (C : ι → ι → ℚ) (hC : ∀ i j, C i j = C j i)
    (s : Finset ι) (x y f g : ι → ℚ) (c d : ℚ) :
    (4 * bilinear s C x x + (∑ i ∈ s, f i * x i) + c) -
    (4 * bilinear s C y y + (∑ i ∈ s, g i * y i) + d) =
    4 * bilinear s C (x+y) (x-y) +
      (∑ i ∈ s, (f i - g i) * (x+y) i / 2) +
      (∑ i ∈ s, (f i + g i) * (x-y) i / 2) + c - d := by
  have hlin : (∑ i ∈ s, f i * x i) - (∑ i ∈ s, g i * y i) =
      (∑ i ∈ s, (f i - g i) * (x+y) i / 2) +
      (∑ i ∈ s, (f i + g i) * (x-y) i / 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [polarization C hC]
  linarith only [hlin]

/-- Here w is the inverse parent width. Child widths are halved;
after the change of variables the multiplier in each Gaussian is two. -/
theorem gaussian_argument (s : Finset ι) (x y a b w : ι → ℚ) :
    (∑ i ∈ s, (2 * w i * (x i - a i))^2) +
    (∑ i ∈ s, (2 * w i * (y i - b i))^2) =
    2 * ((∑ i ∈ s, (w i * ((x+y) i - a i - b i))^2) +
         (∑ i ∈ s, (w i * ((x-y) i - a i + b i))^2)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- The quadratic part of every child is independent of its digit. -/
theorem child_phase (C : ι → ι → ℚ) (hC : ∀ i j, C i j = C j i)
    (s : Finset ι) (x e f : ι → ℚ) (c : ℚ) :
    bilinear s C (fun i => 2*x i + e i) (fun i => 2*x i + e i) +
      (∑ i ∈ s, f i * (2*x i + e i)) + c =
    4 * bilinear s C x x +
      (∑ i ∈ s, (4 * (∑ j ∈ s, C i j * e j) + 2 * f i) * x i) +
      (bilinear s C e e + (∑ i ∈ s, f i * e i) + c) := by
  have h1 : bilinear s C (fun i => 2*x i + e i) (fun i => 2*x i + e i) =
      4 * bilinear s C x x + 2 * bilinear s C x e +
      2 * bilinear s C e x + bilinear s C e e := by
    unfold bilinear
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have h2 :
      (∑ i ∈ s, (4 * (∑ j ∈ s, C i j * e j) + 2 * f i) * x i) =
      4 * bilinear s C x e + ∑ i ∈ s, 2 * f i * x i := by
    unfold bilinear
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have h3 : (∑ i ∈ s, f i * (2*x i + e i)) =
      (∑ i ∈ s, 2 * f i * x i) + (∑ i ∈ s, f i * e i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [h1, h2, h3, symmetric C hC s e x]
  ring

theorem child_gaussian (s : Finset ι) (x e a w : ι → ℚ) :
    (∑ i ∈ s, (w i * (2*x i + e i - a i))^2) =
    ∑ i ∈ s, (2 * w i * (x i - (a i - e i) / 2))^2 := by
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

end Transform

section Character

/-- A signed integer contributes a half-turn per unit. -/
theorem sum_halfTurn (a b : ℤ) :
    (∑ v : Bool, Complex.exp (((if v then a - b else 0 : ℤ) : ℂ) * (Real.pi * Complex.I))) =
    if a % 2 = b % 2 then (2 : ℂ) else 0 := by
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false, Int.cast_zero,
    zero_mul, Complex.exp_zero, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  split
  · rw [(show Even (a-b) from Int.even_iff.mpr (by omega)).neg_one_zpow]
    ring
  · rw [(show Odd (a-b) from Int.odd_iff.mpr (by omega)).neg_one_zpow]
    ring

/-- Average of the 2^D linear phase twists, with the normalization
outside the sum. -/
theorem parity_indicator [Fintype ι] [DecidableEq ι] (u v : ι → ℤ) :
    (∑ ρ : ι → Bool, Complex.exp
      (∑ i, ((if ρ i then u i - v i else 0 : ℤ) : ℂ) * (Real.pi * Complex.I))) /
      (2 : ℂ) ^ Fintype.card ι =
    if ∀ i, u i % 2 = v i % 2 then (1 : ℂ) else 0 := by
  simp only [Complex.exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool)
    (fun i b => Complex.exp
      (((if b then u i - v i else 0 : ℤ) : ℂ) * (Real.pi * Complex.I)))]
  simp only [sum_halfTurn, Finset.prod_ite_zero, Finset.prod_const,
    Finset.mem_univ, forall_true_left, Finset.card_univ]
  split
  · exact div_self (pow_ne_zero _ (by norm_num))
  · exact zero_div _

end Character

/-- Integer vector splitting into a binary digit and an unrestricted child
argument. There are exactly 2^(card ι) digits when ι is finite. -/
def paritySplit (ι : Type*) :
    (ι → ℤ) ≃ (ι → Bool) × (ι → ℤ) where
  toFun z := (fun i => decide (z i % 2 = 1), fun i => z i / 2)
  invFun p := fun i => 2 * p.2 i + (if p.1 i then 1 else 0)
  left_inv z := by
    ext i
    simp only [decide_eq_true_eq]
    split <;> omega
  right_inv p := by
    apply Prod.ext
    · ext i
      cases h : p.1 i <;> simp only [h, Bool.false_eq_true, if_true, if_false]
        <;> simp
    · ext i
      dsimp
      split <;> omega

theorem parity_count [Fintype ι] [DecidableEq ι] :
    Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by
  simp

/-- Absolute error expressed as a bit count. The recursive tolerance
uses D+6 additional bits. The second expression is the Gram tolerance. -/
theorem bit_allocation (D m : ℕ) :
    (1 / (2 : ℝ)^m / (16 * 2^D)) / 4 = 1 / 2^(m+D+6) ∧
    (1 / (2 : ℝ)^m / (16 * 2^D))^2 / 4 = 1 / 2^(2*(m+D+4)+2) := by
  rw [Nat.mul_comm 2 (m+D+4), pow_add (2:ℝ) ((m+D+4)*2) 2, pow_mul]
  constructor <;> simp only [pow_add] <;> field_simp <;> ring

/-- Uniform absolute errors do not increase when parity twists are averaged. -/
theorem average_error {X Y : ι → ℂ} (hs : s.Nonempty)
    (h : ∀ i ∈ s, ‖X i - Y i‖ ≤ τ) :
    ‖(∑ i ∈ s, X i) / (s.card : ℂ) - (∑ i ∈ s, Y i) / (s.card : ℂ)‖ ≤ τ := by
  have hnp : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast,
    div_le_iff₀ hnp, mul_comm τ]
  calc
    _ ≤ ∑ _i ∈ s, τ := norm_sum_le_of_le _ h
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

#print axioms child_phase
#print axioms child_gaussian
#print axioms sameParityEquiv
#print axioms symmetric
#print axioms polarization
#print axioms phase_difference
#print axioms gaussian_argument
#print axioms sum_halfTurn
#print axioms parity_indicator
#print axioms paritySplit
#print axioms parity_count
#print axioms bit_allocation
#print axioms average_error
#print axioms exists_pivot
#print axioms diag_error
#print axioms small_entries
#print axioms large_pivot
#print axioms denominator_lower
#print axioms entry_error
#print axioms column_error
#print axioms one_child_bound
#print axioms error_with_pivot

end ECIdentity.Gram
