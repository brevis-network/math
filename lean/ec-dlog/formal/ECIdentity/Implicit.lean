import Mathlib.Algebra.CharP.Defs
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Finite coefficients of a simple implicit branch

The inner series variable is S; the outer series variable is W.
All sums below are finite, and the main division-free identity is valid over
any commutative ring, with no characteristic restriction.
-/

namespace ECIdentity.Implicit

open Finset PowerSeries
noncomputable section

variable {R : Type*} [CommRing R]

/-- Notation for a bivariate formal series with W as the outer variable. -/
abbrev Biv (R : Type*) := R⟦X⟧⟦X⟧

/-- Weight two on S and one on W. -/
def Weight (A : Biv R) (n : ℕ) : Prop :=
  ∀ i j : ℕ, 2 * i + j < n → coeff i (coeff j A) = 0

variable {A B H D : Biv R} {r : R⟦X⟧} {n m k i j : ℕ}

theorem weight_zero (A : Biv R) : Weight A 0 := by
  intro i j h
  omega

theorem Weight.mul (ha : Weight A n) (hb : Weight B m) :
    Weight (A * B) (n + m) := by
  intro i j h
  rw [coeff_mul, map_sum]
  refine sum_eq_zero fun p hp => ?_
  rw [coeff_mul]
  refine sum_eq_zero fun q hq => ?_
  have h₁ := mem_antidiagonal.mp hp
  have h₂ := mem_antidiagonal.mp hq
  by_cases h' : 2 * q.1 + p.1 < n
  · rw [ha _ _ h', zero_mul]
  · rw [hb q.2 p.2 (by omega), mul_zero]

theorem Weight.pow (ha : Weight A n) (k : ℕ) : Weight (A ^ k) (k * n) := by
  induction k with
  | zero => simpa using weight_zero (A^0)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul ha

theorem weight_of_simple (hz : coeff 0 (coeff 0 H) = 0)
    (hs : coeff 0 (coeff 1 H) = 0) : Weight H 2 := by
  intro i j hij
  have hi : i = 0 := by omega
  subst i
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> assumption

theorem weight_constant (hr : coeff 0 r = 0) : Weight (C r) 2 :=
  weight_of_simple (by rw [coeff_zero_C, hr]) (by simp)

theorem high_power_vanish (hw : Weight H 2) (hk : 0 < k) (hb : 2 * i ≤ k) :
    coeff i (coeff (k - 1) (H ^ k)) = 0 :=
  hw.pow k i (k-1) (by omega)


/-- Evaluate the series after dropping its first d powers of W.
Only the first i+1 terms contribute to the coefficient of S^i. -/
def tailAt (H : Biv R) (r : R⟦X⟧) (d : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun i => coeff i
    (∑ k ∈ range (i+1), coeff (k+d) H * r^k)

/-- The usual substitution W=r(S) when r(0)=0. -/
def value (H : Biv R) (r : R⟦X⟧) : R⟦X⟧ := tailAt H r 0

theorem tailAt_stable (H : Biv R) (hr : coeff 0 r = 0) (d : ℕ)
    (hi : i ≤ n) :
    coeff i (tailAt H r d) =
      coeff i (∑ k ∈ range (n+1), coeff (k+d) H * r^k) := by
  rw [tailAt, coeff_mk, map_sum, map_sum]
  apply sum_subset (range_mono (Nat.succ_le_succ hi))
  intro k _ hk
  have h : i < k := by simpa using hk
  have hdiv : (X : R⟦X⟧) ∣ r := X_dvd_iff.mpr (by
    rw [← coeff_zero_eq_constantCoeff_apply, hr])
  apply (X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdiv k) _)) i h

theorem tailAt_step (H : Biv R) (hr : coeff 0 r = 0) (d : ℕ) :
    tailAt H r d = coeff d H + r * tailAt H r (d+1) := by
  ext i
  rw [tailAt_stable H hr d (Nat.le_succ i), sum_range_succ']
  have h :
      ∑ x ∈ range (i+1), coeff (x+1+d) H * r^(x+1) =
        r * ∑ x ∈ range (i+1), coeff (x+(d+1)) H * r^x := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [show x+1+d=x+(d+1) by omega, pow_succ]
    ring
  rw [h, Nat.zero_add, pow_zero, mul_one, add_comm, map_add, map_add, coeff_mul,
    coeff_mul i r (tailAt H r (d+1))]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have h₁ := mem_antidiagonal.mp hp
  rw [tailAt_stable H hr (d+1) (show p.2 ≤ i by omega)]

theorem factor_at_root (hr : coeff 0 r = 0) (hroot : value H r = r) :
    ∃ D : Biv R, H = C r + (X - C r) * D := by
  let D : Biv R := PowerSeries.mk fun j => tailAt H r (j+1)
  refine ⟨D, ?_⟩
  have h0 : r = coeff 0 H + r * tailAt H r 1 := by
    exact hroot.symm.trans (tailAt_step H hr 0)
  apply PowerSeries.ext
  intro n
  rw [map_add, sub_mul, map_sub, coeff_C_mul]
  cases n with
  | zero =>
    rw [coeff_zero_C, show coeff 0 (X * D) = 0 by simp, zero_sub]
    simp only [D, coeff_mk]
    exact eq_add_neg_of_add_eq h0.symm
  | succ n =>
    rw [coeff_succ_C, zero_add, coeff_succ_X_mul]
    simp only [D, coeff_mk]
    exact eq_sub_of_add_eq (tailAt_step H hr (n+1)).symm

theorem unit_factor (hr : coeff 0 r = 0) (hs : coeff 0 (coeff 1 H) = 0)
    (hf : H = C r + (X - C r) * D) :
    IsUnit (1 - D) := by
  have hd : coeff 0 (coeff 0 D) = 0 := by
    rw [hf, sub_mul, map_add, coeff_succ_C, zero_add, map_sub, coeff_C_mul,
      coeff_succ_X_mul, map_sub, coeff_zero_eq_constantCoeff, map_mul] at hs
    rw [coeff_zero_eq_constantCoeff] at hr
    rw [hr, zero_mul, sub_zero] at hs
    simpa only [coeff_zero_eq_constantCoeff] using hs
  rw [isUnit_iff_constantCoeff, isUnit_iff_constantCoeff, map_sub, map_one, map_sub,
    map_one, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  rw [hd, sub_zero]
  exact isUnit_one


section Geometric

variable {A : Type*} [CommRing A]

/-- Homogeneous geometric sum. -/
def geom (n : ℕ) (x y : A) : A :=
  ∑ k ∈ range (n+1), x^k * y^(n-k)

theorem geom_sub (n : ℕ) (x y : A) :
    geom n x y * (x - y) = x^(n+1) - y^(n+1) := by
  simpa [geom] using geom_sum₂_mul x y (n+1)

theorem geom_step (n : ℕ) (x y : A) :
    geom (n+1) x y = x^(n+1) + y * geom n x y := by
  simpa [geom] using (geom_sum₂_succ_eq x y (n := n+1))

theorem geom_factor {x y r D : A} (hf : y = r + (x-r)*D) (n : ℕ) :
    (1-D) * geom n y x = geom n r x - D * geom n r y := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom_step, geom_step n r x, geom_step n r y]
    have hsub : (1-D) * (y^(n+1)-r^(n+1)) = D * (x-y) * geom n r y := by
      rw [← neg_sub (r^(n+1)) (y^(n+1)), ← geom_sub, hf]
      ring
    calc
      _ = (1-D) * (y^(n+1)-r^(n+1)) +
          (1-D)*r^(n+1) + x * ((1-D) * geom n y x) := by ring
      _ = _ := by rw [ih, hsub]; ring

end Geometric

theorem geom_weight (ha : Weight A 2) (hb : Weight B 2) (n : ℕ) :
    Weight (geom n A B) (2*n) := by
  intro i j hij
  rw [geom, map_sum, map_sum]
  refine sum_eq_zero fun k hk => ?_
  have hk' : k ≤ n := by simpa using hk
  exact ((ha.pow k).mul (hb.pow (n-k))) i j (by omega)

theorem geom_constant (r : R⟦X⟧) (n : ℕ) :
    coeff n (geom (n+1) (C r) X) = r := by
  rw [geom, map_sum]
  rw [sum_eq_single_of_mem 1 (by simp)]
  · rw [Nat.add_sub_cancel, pow_one, coeff_mul_X_pow', if_pos (by omega),
      Nat.sub_self, coeff_zero_C]
  · intro k hk hne
    have h : k ≤ n+1 := by simpa using hk
    rw [coeff_mul_X_pow']
    split
    · next h' =>
        rw [← map_pow, coeff_C, if_neg (by omega)]
    · rfl

theorem geom_constant_remainder (hr : coeff 0 r = 0) (hs : Weight H 2)
    (hf : H = C r + (X - C r) * D) (hn : 2*i = n+1) :
    coeff i (coeff n ((1-D) * geom (n+1) H X)) = coeff i r := by
  rw [geom_factor hf, map_sub, geom_constant, map_sub]
  have ht := (weight_zero D).mul (geom_weight (weight_constant hr) hs (n+1))
  rw [ht i n (by omega), sub_zero]


/-- W-derivative of the outer power series. -/
abbrev diff (H : Biv R) := PowerSeries.derivative (R⟦X⟧) H

theorem diff_factor (hf : H = C r + (X - C r)*D) :
    1 - diff H = (1-D) - (X-C r) * diff D := by
  simp [hf, diff, Derivation.leibniz, smul_eq_mul]
  ring

theorem geom_derivative_remainder (hr : coeff 0 r = 0) (hs : coeff 0 (coeff 1 H) = 0)
    (hw : Weight H 2) (hf : H = C r + (X - C r) * D) (hn : 2*i = n+1) :
    coeff i (coeff n (((X-C r) * diff D) * geom (n+1) H X)) = 0 := by
  obtain ⟨U, hU⟩ := isUnit_iff_exists_inv.mp (unit_factor hr hs hf)
  have hsub : (X-C r) = (X-H) * U := by
    calc
      _ = (X-C r) * ((1-D)*U) := by rw [hU, mul_one]
      _ = _ := by rw [hf]; ring
  have hg : geom (n+1) H X * (X-H) = X^(n+2) - H^(n+2) := by
    rw [← neg_sub H X, mul_neg, geom_sub, neg_sub]
  have hprod : ((X-C r) * diff D) * geom (n+1) H X =
      U * diff D * (X^(n+2)-H^(n+2)) := by
    rw [hsub, ← hg]
    ring
  have ht := (weight_zero (U * diff D)).mul (hw.pow (n+2))
  rw [hprod, mul_sub, map_sub, map_sub, ht i n (by omega), sub_zero,
    coeff_mul_X_pow', if_neg (by omega), map_zero]

/-- Geometric-series residue at the simple implicit branch. -/
theorem residue (hr : coeff 0 r = 0) (hroot : value H r = r)
    (hz : coeff 0 (coeff 0 H) = 0) (hs : coeff 0 (coeff 1 H) = 0)
    (hn : 2*i = n+1) :
    coeff i (coeff n ((1-diff H) * geom (n+1) H X)) = coeff i r := by
  obtain ⟨D, hf⟩ := factor_at_root hr hroot
  have hw := weight_of_simple hz hs
  rw [diff_factor hf, sub_mul, map_sub, map_sub, geom_derivative_remainder hr hs hw hf hn,
    sub_zero, geom_constant_remainder hr hw hf hn]


/-- The integrand's coefficient for index k=j+1, before reindexing the derivative part. -/
def head (H : Biv R) (j : ℕ) : R⟦X⟧ := coeff j (H^(j+1))

/-- Shift the derivative coefficient by one to avoid a negative exponent at j=0. -/
def correction (H : Biv R) (j : ℕ) : R⟦X⟧ :=
  coeff j (X * (H^j * diff H))

theorem correction_zero (H : Biv R) : correction H 0 = 0 := by
  simp [correction]

theorem correction_succ (H : Biv R) (j : ℕ) :
    correction H (j+1) = coeff j (H^(j+1) * diff H) := by
  simp [correction]

theorem geom_coeff (H : Biv R) (n : ℕ) :
    coeff n ((1-diff H) * geom (n+1) H X) =
      ∑ j ∈ range (n+1), (head H j - correction H (j+1)) := by
  rw [geom, sum_range_succ', mul_add, map_add]
  have hz : coeff n ((1-diff H) * (H^0 * X^(n+1-0))) = 0 := by
    rw [pow_zero, one_mul, Nat.sub_zero, coeff_mul_X_pow', if_neg (by omega)]
  rw [hz, add_zero, mul_sum, map_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by simpa using hj
  rw [← mul_assoc, coeff_mul_X_pow', if_pos (by omega),
    show n - (n+1-(j+1)) = j by omega,
    sub_mul, one_mul, map_sub, mul_comm (diff H), correction_succ]
  rfl

theorem weight_derivative (hs : coeff 0 (coeff 1 H) = 0) :
    Weight (diff H) 1 := by
  intro i j h
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  subst i j
  rw [diff, coeff_derivative]
  simpa using hs

theorem correction_vanish (hw : Weight H 2) (hs : coeff 0 (coeff 1 H) = 0)
    (h : 2*i ≤ j+1) : coeff i (correction H j) = 0 := by
  cases j with
  | zero => rw [correction_zero, map_zero]
  | succ j =>
    rw [correction_succ]
    exact ((hw.pow (j+1)).mul (weight_derivative hs)) i j (by omega)

theorem head_vanish (hw : Weight H 2) (h : 2*i ≤ j+1) :
    coeff i (head H j) = 0 :=
  hw.pow (j+1) i j (by omega)

/-- The k-th summand without division, valid even if k is zero in the ring.
Here j=k-1, and the derivative term is understood as zero for k=1. -/
def term (H : Biv R) (i j : ℕ) : R := coeff i (head H j - correction H j)

theorem term_vanish (hw : Weight H 2) (hs : coeff 0 (coeff 1 H) = 0)
    (h : 2*i ≤ j+1) : term H i j = 0 := by
  rw [term, map_sub, head_vanish hw h, correction_vanish hw hs h, sub_zero]

theorem division_free (hr : coeff 0 r = 0) (hroot : value H r = r)
    (hz : coeff 0 (coeff 0 H) = 0) (hs : coeff 0 (coeff 1 H) = 0)
    (hi : 0 < i) :
    coeff i r = ∑ j ∈ range (2*i-1), term H i j := by
  let n := 2*i-1
  have hn : 2*i = n+1 := by omega
  have hw := weight_of_simple hz hs
  have hlast : coeff i (correction H (n+1)) = 0 :=
    correction_vanish hw hs (by omega)
  have hc : ∑ j ∈ range (n+1), correction H (j+1) =
      ∑ j ∈ range (n+1), correction H j + correction H (n+1) := by
    have eq := sum_range_succ' (correction H) (n+1)
    rw [correction_zero, add_zero, sum_range_succ] at eq
    exact eq.symm
  rw [← residue hr hroot hz hs hn, geom_coeff, sum_sub_distrib, hc,
    map_sub, map_add, hlast, add_zero, ← map_sub, ← sum_sub_distrib, map_sum]
  change ∑ j ∈ range (n+1), term H i j = ∑ j ∈ range n, term H i j
  rw [sum_range_succ, term_vanish hw hs hn.le, add_zero]


theorem scale_correction (H : Biv R) (j : ℕ) :
    ((j+1 : ℕ) : R⟦X⟧) * correction H j = (j : R⟦X⟧) * head H j := by
  cases j with
  | zero => rw [correction_zero, Nat.cast_zero, mul_zero, zero_mul]
  | succ j =>
    have h := congrArg (coeff j) (PowerSeries.derivative_pow (R⟦X⟧) H (j+2))
    rw [coeff_derivative, show j+2-1=j+1 by omega, mul_assoc,
      ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm (coeff (j+1) _),
      ← Nat.cast_succ] at h
    rw [correction_succ, head]
    exact h.symm

theorem scale_term (H : Biv R) (i j : ℕ) :
    ((j+1 : ℕ) : R) * term H i j = coeff i (coeff j (H^(j+1))) := by
  have h : ((j+1 : ℕ) : R⟦X⟧) * (head H j - correction H j) = head H j := by
    rw [mul_sub, scale_correction, Nat.cast_succ, add_mul, one_mul, add_sub_cancel_left]
  rw [term, ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, h]
  rfl

/-- If all k=1,...,2i-1 are units (e.g. characteristic greater than 2i),
then the formula takes its usual Lagrange inversion form. -/
theorem lagrange {K : Type*} [Field K] {H : Biv K} {r : K⟦X⟧}
    (hr : coeff 0 r = 0) (hroot : value H r = r)
    (hz : coeff 0 (coeff 0 H) = 0) (hs : coeff 0 (coeff 1 H) = 0)
    (hi : 0 < i) (hinv : ∀ k : ℕ, 0 < k → k < 2*i → (k : K) ≠ 0) :
    coeff i r = ∑ j ∈ range (2*i-1),
      coeff i (coeff j (H^(j+1))) / ((j+1 : ℕ) : K) := by
  rw [division_free hr hroot hz hs hi]
  refine sum_congr rfl fun j hj => ?_
  rw [eq_div_iff (hinv (j+1) (by omega) (by
    rw [mem_range] at hj
    omega)), mul_comm, scale_term]


/-- Bidegree box [0,p] × [0,q] as an ordinary iterated polynomial. -/
def rectangle (H : Biv R) (p q : ℕ) : Polynomial (Polynomial R) :=
  trunc (q+1) (PowerSeries.mk fun b => trunc (p+1) (coeff b H))

theorem rectangle_coeff (H : Biv R) (p q i j : ℕ) :
    ((rectangle H p q).coeff j).coeff i =
      if i ≤ p ∧ j ≤ q then coeff i (coeff j H) else 0 := by
  rw [rectangle, coeff_trunc, coeff_mk]
  by_cases hj : j ≤ q
  · rw [if_pos (by omega), coeff_trunc]
    simp [hj]
  · simp [hj]

theorem rectangle_power (H : Biv R) (p q k : ℕ) {i j : ℕ} (hi : i ≤ p) (hj : j ≤ q) :
    (((rectangle H p q)^k).coeff j).coeff i = coeff i (coeff j (H^k)) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Polynomial.coeff_one, PowerSeries.coeff_one]
    split
    · rw [Polynomial.coeff_one, PowerSeries.coeff_one]
    · simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.finset_sum_coeff,
      coeff_mul, map_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [Polynomial.coeff_mul, coeff_mul]
    refine sum_congr rfl fun v hv => ?_
    have huw := mem_antidiagonal.mp hu
    have hvs := mem_antidiagonal.mp hv
    rw [rectangle_coeff, if_pos (by omega), ih (by omega) (by omega)]


/-- Explicit independence from all discarded coefficients, and bidegree
bounds on the ordinary powers evaluated by interpolation. -/
theorem rectangle_power_degree (H : Biv R) (p q k : ℕ) {i j : ℕ}
    (h : k*p < i ∨ k*q < j) :
    (((rectangle H p q)^k).coeff j).coeff i = 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split
    · rw [Polynomial.coeff_one, if_neg (by omega)]
    · simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul] at h
    rw [pow_succ, Polynomial.coeff_mul, Polynomial.finset_sum_coeff]
    refine sum_eq_zero fun u hu => ?_
    rw [Polynomial.coeff_mul]
    refine sum_eq_zero fun v hv => ?_
    have huw := mem_antidiagonal.mp hu
    have hvs := mem_antidiagonal.mp hv
    rw [rectangle_coeff]
    split
    · rw [ih (by omega), zero_mul]
    · rw [mul_zero]

/-- Formula (5.5) in the manuscript, with the right-hand side using only
ordinary polynomials.  The range index j represents k-1. -/
theorem finite_lagrange {K : Type*} [Field K] {H : Biv K} {r : K⟦X⟧}
    (hr : coeff 0 r = 0) (hroot : value H r = r)
    (hz : coeff 0 (coeff 0 H) = 0) (hs : coeff 0 (coeff 1 H) = 0)
    (d : ℕ) (hi : 0 < i) (hid : i ≤ d)
    (hinv : ∀ k : ℕ, 0 < k → k < 2*i → (k : K) ≠ 0) :
    coeff i r = ∑ j ∈ range (2*i-1),
      (((rectangle H d (2*d))^(j+1)).coeff j).coeff i / ((j+1 : ℕ) : K) := by
  rw [lagrange hr hroot hz hs hi hinv]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < 2*i-1 := mem_range.mp hj
  rw [rectangle_power H d (2*d) (j+1) hid (show j ≤ 2*d by omega)]

theorem unique_branch {u : R⟦X⟧}
    (hr : coeff 0 r = 0) (hroot : value H r = r)
    (hu : coeff 0 u = 0) (hur : value H u = u)
    (hz : coeff 0 (coeff 0 H) = 0) (hs : coeff 0 (coeff 1 H) = 0) : r = u := by
  apply PowerSeries.ext
  intro i
  by_cases hi : 0 < i
  · rw [division_free hr hroot hz hs hi, division_free hu hur hz hs hi]
  · rw [show i = 0 by omega, hr, hu]


/-! Existence of the branch, without invoking completeness or convergence theorems. -/

theorem value_const (H : Biv R) (r : R⟦X⟧) :
    coeff 0 (value H r) = coeff 0 (coeff 0 H) := by
  rw [value, tailAt, coeff_mk, sum_range_one, pow_zero, mul_one, Nat.zero_add]

/-- A simple implicit equation determines the next coefficient from strictly
lower coefficients. This lemma is for existence, not for the time bound. -/
theorem contract {u : R⟦X⟧}
    (hs : coeff 0 (coeff 1 H) = 0) (hr : coeff 0 r = 0) (hu : coeff 0 u = 0)
    (h : ∀ k < i, coeff k r = coeff k u) :
    coeff i (value H r) = coeff i (value H u) := by
  have hru : (X : R⟦X⟧)^i ∣ r-u :=
    X_pow_dvd_iff.mpr fun k hk => by rw [map_sub, h k hk, sub_self]
  rw [value, value, tailAt, tailAt, coeff_mk, coeff_mk, map_sum, map_sum]
  refine sum_congr rfl fun k _ => ?_
  cases k with
  | zero => rw [pow_zero, pow_zero]
  | succ k =>
    have hc : (X : R⟦X⟧) ∣ coeff (k+1) H * geom k r u := by
      rw [X_dvd_iff, map_mul]
      cases k with
      | zero =>
        rw [← coeff_zero_eq_constantCoeff_apply, hs, zero_mul]
      | succ k =>
        rw [geom_step, map_add, map_pow, map_mul]
        rw [coeff_zero_eq_constantCoeff] at hr hu
        rw [hr, hu, zero_pow (by omega : k+1 ≠ 0), zero_mul, add_zero, mul_zero]
    have hd : (X : R⟦X⟧)^(i+1) ∣ coeff (k+1) H * (r^(k+1)-u^(k+1)) := by
      rw [pow_succ', ← geom_sub, ← mul_assoc]
      exact mul_dvd_mul hc hru
    have hv := X_pow_dvd_iff.mp hd i i.lt_succ_self
    rw [mul_sub, map_sub, sub_eq_zero] at hv
    exact hv

/-- The m-th fixed point iterate from zero. -/
def approx (H : Biv R) : ℕ → R⟦X⟧
  | 0 => 0
  | k+1 => value H (approx H k)

theorem approx_const (hz : coeff 0 (coeff 0 H) = 0) (n : ℕ) :
    coeff 0 (approx H n) = 0 := by
  cases n with
  | zero => rw [approx, map_zero]
  | succ n => rw [approx, value_const, hz]

theorem approx_stable (hz : coeff 0 (coeff 0 H) = 0) (hs : coeff 0 (coeff 1 H) = 0)
    (i j k : ℕ) (hj : i ≤ j) (hk : i ≤ k) :
    coeff i (approx H j) = coeff i (approx H k) := by
  induction i using Nat.strong_induction_on generalizing j k with
  | h i ih =>
    by_cases hi : i = 0
    · subst i
      rw [approx_const hz, approx_const hz]
    obtain ⟨j, rfl⟩ : ∃ a, j = a+1 := ⟨j-1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ a, k = a+1 := ⟨k-1, by omega⟩
    rw [approx, approx]
    apply contract hs (approx_const hz _) (approx_const hz _)
    exact fun l hl => ih l hl _ _ (by omega) (by omega)

/-- Existence and uniqueness for H with constant and linear-W terms vanishing
at S=0. The proof works over an arbitrary commutative coefficient ring. -/
theorem exists_unique_branch (hz : coeff 0 (coeff 0 H) = 0)
    (hs : coeff 0 (coeff 1 H) = 0) :
    ∃! u : R⟦X⟧, coeff 0 u = 0 ∧ value H u = u := by
  let u := PowerSeries.mk fun i => coeff i (approx H i)
  have hc : ∀ i : ℕ, coeff i u = coeff i (approx H i) := by
    intro i
    simp only [u, coeff_mk]
  have hu : coeff 0 u = 0 := (hc 0).trans (approx_const hz _)
  have hroot : value H u = u := by
    apply PowerSeries.ext
    intro i
    rw [hc, approx_stable hz hs i i (i+1) le_rfl (by omega), approx]
    apply contract hs hu (approx_const hz _)
    intro k hk
    rw [hc, approx_stable hz hs k k i le_rfl hk.le]
  exact ⟨u, ⟨hu, hroot⟩, fun v hv => unique_branch hv.1 hv.2 hu hroot hz hs⟩


/-- A simple implicit branch over a field of characteristic l>2d exists,
is unique, and is recovered through degree d by the finite ordinary-polynomial
formula. This formulation does not assume the existence of the root. -/
theorem branch_formula {K : Type*} [Field K] {H : Biv K}
    (hz : coeff 0 (coeff 0 H) = 0) (hs : coeff 0 (coeff 1 H) = 0)
    (d l : ℕ) [CharP K l] (hl : 2*d < l) :
    ∃! r : K⟦X⟧, coeff 0 r = 0 ∧ value H r = r ∧
      ∀ i ≤ d, coeff i r = ∑ j ∈ range (2*i-1),
        (((rectangle H d (2*d))^(j+1)).coeff j).coeff i / ((j+1 : ℕ) : K) := by
  obtain ⟨r, ⟨hr, hroot⟩, hu⟩ := exists_unique_branch hz hs
  refine ⟨r, ⟨hr, hroot, ?_⟩, fun u h => hu u ⟨h.1,h.2.1⟩⟩
  intro i hi
  by_cases hi' : 0 < i
  · apply finite_lagrange hr hroot hz hs d hi' hi
    intro k hk hk'
    exact (CharP.cast_eq_zero_iff K l k).not.mpr (fun hd =>
      (not_le.mpr (show k < l by omega)) (Nat.le_of_dvd hk hd))
  · rw [show i = 0 by omega, hr]
    simp

/-- Both ordinary degrees are at most 4d².  The tighter bound on the
inner variable is useful for rectangular evaluation grids. -/
theorem interpolation_budget (H : Biv R) (d : ℕ)
    {a b : ℕ} (hi : i ≤ d) (hk : k ∈ range (2*i-1))
    (hout : 2*d*d < a ∨ 4*d*d < b) :
    (((rectangle H d (2*d))^(k+1)).coeff b).coeff a = 0 := by
  have hb : k+1 ≤ 2*d := by rw [mem_range] at hk; omega
  apply rectangle_power_degree
  rcases hout with h | h
  · exact Or.inl (lt_of_le_of_lt (Nat.mul_le_mul_right d hb) h)
  · exact Or.inr (lt_of_le_of_lt (Nat.mul_le_mul_right (2*d) hb) (by
      rw [show 2*d*(2*d) = 4*d*d by ring]; exact h))

#print axioms high_power_vanish
#print axioms factor_at_root
#print axioms geom_factor
#print axioms geom_derivative_remainder
#print axioms residue
#print axioms term_vanish
#print axioms division_free
#print axioms scale_term
#print axioms lagrange
#print axioms rectangle_power
#print axioms rectangle_power_degree
#print axioms finite_lagrange
#print axioms unique_branch
#print axioms contract
#print axioms exists_unique_branch
#print axioms branch_formula
#print axioms interpolation_budget

end
end ECIdentity.Implicit

