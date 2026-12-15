import ECIdentity.Implicit
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Finite residue kernels in arbitrary characteristic

Work after total-degree truncation of the parameter ring: the ideal I
of parameters now satisfies I^(K+1)=0. No restriction is placed on the
number of generators of I. The sole power series variable here is V.
-/

namespace ECIdentity.ResidueKernel

open Finset PowerSeries
open ECIdentity.Implicit (geom geom_factor geom_sub)
noncomputable section

variable {R : Type*} [CommRing R] {I : Ideal R}
variable {A H D f : R⟦X⟧} {v : R} {K m n j : ℕ}


/-- Membership in the weighted filtration (parameters have weight two,
V weight one). -/
def AtLeast (I : Ideal R) (A : R⟦X⟧) (n : ℕ) : Prop :=
  ∀ j : ℕ, coeff j A ∈ I^((n+1-j)/2)

lemma in_power_zero (I : Ideal R) (a : R) : a ∈ I^0 := by simp [Ideal.one_eq_top]

theorem weight_zero (I : Ideal R) (A : R⟦X⟧) : AtLeast I A 0 := by
  intro j
  rw [show (0+1-j)/2=0 by omega]
  exact in_power_zero I _

theorem weight_one (h : coeff 0 A ∈ I) : AtLeast I A 1 := by
  intro j
  by_cases h0 : j = 0
  · subst j
    simpa using h
  rw [show (1+1-j)/2=0 by omega]
  exact in_power_zero I _

theorem weight_two (h0 : coeff 0 H ∈ I) (h1 : coeff 1 H ∈ I) : AtLeast I H 2 := by
  intro j
  by_cases hz : j = 0
  · subst j
    simpa using h0
  by_cases hs : j = 1
  · subst j
    simpa using h1
  rw [show (2+1-j)/2=0 by omega]
  exact in_power_zero I _

theorem AtLeast.mul (ha : AtLeast I A m) (hb : AtLeast I H n) :
    AtLeast I (A*H) (m+n) := by
  intro j
  rw [coeff_mul]
  apply Ideal.sum_mem
  intro p hp
  have h := Ideal.mul_mem_mul (ha p.1) (hb p.2)
  rw [← pow_add] at h
  apply Ideal.pow_le_pow_right _ h
  have hp' := mem_antidiagonal.mp hp
  omega

theorem AtLeast.pow (ha : AtLeast I A m) (k : ℕ) :
    AtLeast I (A^k) (k*m) := by
  induction k with
  | zero => simpa using weight_zero I (A^0)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul ha

theorem weight_geom (ha : AtLeast I A 2) (hb : AtLeast I H 2) (m : ℕ) :
    AtLeast I (geom m A H) (2*m) := by
  intro j
  rw [geom, map_sum]
  apply Ideal.sum_mem
  intro k hk
  have h := (ha.pow k).mul (hb.pow (m-k))
  have hk' : k ≤ m := by simpa using hk
  rw [show k*2 + (m-k)*2 = 2*m by omega] at h
  exact h j

theorem AtLeast.vanish (ha : AtLeast I A m) (hnil : I^(K+1) = ⊥)
    (h : 2*K+j < m) : coeff j A = 0 := by
  have hh : coeff j A ∈ I^(K+1) := Ideal.pow_le_pow_right (by omega) (ha j)
  rw [hnil, Ideal.mem_bot] at hh
  exact hh

theorem nil_pow (hnil : I^(K+1) = ⊥) (hv : v ∈ I) (hn : K < n) : v^n = 0 := by
  have h : v^n ∈ I^(K+1) := Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow hv _)
  rwa [hnil, Ideal.mem_bot] at h

/-- Evaluation at a parameter point, after truncation. -/
def value (K : ℕ) (A : R⟦X⟧) (v : R) : R :=
  ∑ k ∈ range (K+1), coeff k A * v^k

theorem value_stable (hnil : I^(K+1) = ⊥) (hv : v ∈ I) (A : R⟦X⟧)
    (hm : K ≤ m) : value m A v = value K A v := by
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hm))
  intro k _ hk
  have hb : K < k := by simpa using hk
  rw [nil_pow hnil hv hb, mul_zero]

/-- The formal Cauchy kernel gives substitution at the parameter point. -/
theorem cauchy (A : R⟦X⟧) (v : R) (m : ℕ) :
    coeff m (A * geom m (C v) X) = value m A v := by
  rw [geom, mul_sum, map_sum, value]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ m := by simpa using hj
  rw [← mul_assoc, coeff_mul_X_pow', if_pos (by omega), show m-(m-j)=j by omega,
    ← map_pow, coeff_mul_C]


def tail (K : ℕ) (H : R⟦X⟧) (v : R) (j : ℕ) : R :=
  ∑ k ∈ range (K+1), coeff (k+j) H * v^k

theorem tail_step (hnil : I^(K+1) = ⊥) (hv : v ∈ I) (H : R⟦X⟧) (j : ℕ) :
    tail K H v j = coeff j H + v * tail K H v (j+1) := by
  unfold tail
  have h : (∑ k ∈ range (K+2), coeff (k+j) H * v^k) =
      ∑ k ∈ range (K+1), coeff (k+j) H * v^k := by
    rw [sum_range_succ, nil_pow hnil hv (Nat.lt_succ_self K), mul_zero, add_zero]
  rw [← h, sum_range_succ', Nat.zero_add, pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ, show i+1+j = i+(j+1) by omega]
  ring

/-- Formal division at the chosen root. Its constant term is not assumed
to be nonzero; the stronger fact used later is D(0) in I. -/
theorem factor_root (hnil : I^(K+1) = ⊥) (hv : v ∈ I)
    (h1 : coeff 1 H ∈ I) (hroot : value K H v = v) :
    ∃ D : R⟦X⟧, H = C v + (X - C v)*D ∧ coeff 0 D ∈ I := by
  let D := PowerSeries.mk fun j => tail K H v (j+1)
  have hD (j : ℕ) : coeff j D = tail K H v (j+1) := by
    simp only [D, coeff_mk]
  refine ⟨D, ?_, ?_⟩
  · apply PowerSeries.ext
    intro n
    rw [map_add, sub_mul, map_sub, coeff_C_mul, hD]
    cases n with
    | zero =>
      rw [coeff_zero_C, show coeff 0 (X*D) = 0 by simp, zero_sub]
      exact eq_add_neg_of_add_eq ((tail_step hnil hv H 0).symm.trans hroot)
    | succ n =>
      rw [coeff_succ_C, zero_add, coeff_succ_X_mul, hD]
      exact eq_sub_of_add_eq (tail_step hnil hv H (n+1)).symm
  · rw [hD, tail_step hnil hv H (0+1), mul_comm]
    exact I.add_mem h1 (I.mul_mem_left _ hv)

theorem derivative_factor (hf : H = C v + (X-C v)*D) :
    1 - derivative R H = (1-D) - (X-C v) * derivative R D := by
  simp [hf, Derivation.leibniz, smul_eq_mul]
  ring

theorem weighted_cauchy (hnil : I^(K+1) = ⊥) (hv : v ∈ I)
    (hH : AtLeast I H 2) (hf : H = C v + (X-C v)*D) (hD : coeff 0 D ∈ I)
    (A : R⟦X⟧) (hm : 2*K ≤ m) :
    coeff m (A*((1-D)*geom m H X)) = value K A v := by
  have hv₂ : AtLeast I (C v) 2 := weight_two (by rw [coeff_zero_C]; exact hv) (by simp)
  have ht := (weight_zero I A).mul ((weight_one hD).mul (weight_geom hv₂ hH m))
  rw [geom_factor hf, mul_sub, map_sub, cauchy, value_stable hnil hv A (by omega),
    ht.vanish hnil (show 2*K+m < 0 + (1 + 2*m) by omega), sub_zero]

theorem derivative_remainder (hnil : I^(K+1) = ⊥)
    (hH : AtLeast I H 2) (hf : H = C v + (X-C v)*D) (hD : coeff 0 D ∈ I)
    (A : R⟦X⟧) (hm : 2*K ≤ m) :
    coeff m (A*(((X-C v) * derivative R D) * geom m H X)) = 0 := by
  have hu : IsUnit (1-D) := by
    rw [isUnit_iff_constantCoeff, map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply]
    exact IsNilpotent.isUnit_one_sub ⟨K+1, nil_pow hnil hD (by omega)⟩
  obtain ⟨U, hU⟩ := isUnit_iff_exists_inv.mp hu
  have hsub : (X-C v) = (X-H) * U := by
    calc
      _ = (X-C v) * ((1-D)*U) := by rw [hU, mul_one]
      _ = _ := by rw [hf]; ring
  have hg : geom m H X * (X-H) = X^(m+1) - H^(m+1) := by
    rw [← neg_sub H X, mul_neg, geom_sub, neg_sub]
  have hprod : A*(((X-C v) * derivative R D) * geom m H X) =
      A * U * derivative R D * (X^(m+1)-H^(m+1)) := by
    rw [hsub, ← hg]
    ring
  have ht := (weight_zero I (A * U * derivative R D)).mul (hH.pow (m+1))
  rw [hprod, mul_sub, map_sub, ht.vanish hnil (show 2*K+m < 0 + (m+1)*2 by omega),
    sub_zero, coeff_mul_X_pow', if_neg (by omega)]

theorem fixed_point_residue (hnil : I^(K+1) = ⊥) (hv : v ∈ I)
    (h0 : coeff 0 H ∈ I) (h1 : coeff 1 H ∈ I) (hroot : value K H v = v)
    (A : R⟦X⟧) (hm : 2*K ≤ m) :
    coeff m (A * ((1-derivative R H) * geom m H X)) = value K A v := by
  obtain ⟨D, hf, hD⟩ := factor_root hnil hv h1 hroot
  have hH := weight_two h0 h1
  rw [derivative_factor hf, sub_mul, mul_sub, map_sub,
    weighted_cauchy hnil hv hH hf hD A hm, derivative_remainder hnil hH hf hD A hm,
    sub_zero]


/-- a is the reciprocal of the initial V derivative c. Keeping the
reciprocal as ring data makes change of coefficient ring transparent. -/
def step (a : R) (f : R⟦X⟧) := X - C a * f

/-- The homogeneous geometric sum makes sense even when the two
arguments coincide; this polynomial expression needs no division by f. -/
def kernel (m : ℕ) (a : R) (f : R⟦X⟧) :=
  (C a * derivative R f) * geom m (step a f) X

theorem kernel_explicit (m : ℕ) (a : R) (f : R⟦X⟧) :
    kernel m a f = (C a * derivative R f) *
      ∑ k ∈ range (m+1), X^(m-k) * (X-C a*f)^k := by
  unfold kernel geom step
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem step_simple {a c : R} (hinv : a*c = 1)
    (hz : coeff 0 f ∈ I) (hc : coeff 1 f - c ∈ I) :
    coeff 0 (step a f) ∈ I ∧ coeff 1 (step a f) ∈ I := by
  constructor
  · rw [step, map_sub, coeff_C_mul, show coeff 0 (X : R⟦X⟧) = 0 by simp, zero_sub]
    exact I.neg_mem (I.mul_mem_left a hz)
  · rw [step, map_sub, coeff_C_mul, show coeff 1 (X : R⟦X⟧) = 1 by simp]
    have h : 1-a*coeff 1 f = -a * (coeff 1 f - c) := by
      rw [neg_mul, mul_sub, hinv]
      ring
    rw [h]
    exact I.mul_mem_left _ hc

theorem value_X (hnil : I^(K+1) = ⊥) (hv : v ∈ I) :
    value K X v = v := by
  rw [← value_stable hnil hv X (Nat.le_succ K), value]
  rw [sum_eq_single_of_mem 1 (by simp)]
  · simp
  · intro k _ hk
    rw [coeff_X, if_neg hk, zero_mul]

theorem value_step (hnil : I^(K+1) = ⊥) (hv : v ∈ I)
    (a : R) (f : R⟦X⟧) :
    value K (step a f) v = v - a * value K f v := by
  have h : value K (step a f) v = value K X v - a * value K f v := by
    unfold value step
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [map_sub, coeff_C_mul, sub_mul, mul_assoc]
  rw [h, value_X hnil hv]

theorem kernel_step (m : ℕ) (a : R) (f : R⟦X⟧) :
    kernel m a f = (1 - derivative R (step a f)) * geom m (step a f) X := by
  unfold kernel
  congr 1
  simp [step, Derivation.leibniz, smul_eq_mul]

/-- Finite residue kernel after parameter truncation. There is no
inversion of a positive integer, including when K exceeds the characteristic. -/
theorem smallres_nil {a c : R} (hinv : a*c = 1)
    (hnil : I^(K+1) = ⊥) (hz : coeff 0 f ∈ I) (hc : coeff 1 f - c ∈ I)
    (hv : v ∈ I) (hroot : value K f v = 0)
    (A : R⟦X⟧) (hm : 2*K ≤ m) :
    coeff m (A * kernel m a f) = value K A v := by
  obtain ⟨h0,h1⟩ := step_simple hinv hz hc
  have h : value K (step a f) v = v := by
    rw [value_step hnil hv, hroot, mul_zero, sub_zero]
  rw [kernel_step]
  exact fixed_point_residue hnil hv h0 h1 h A hm


section Transport

variable {T : Type*} [CommRing T] (φ : R →+* T)

theorem map_derivative (f : R⟦X⟧) :
    PowerSeries.map φ (derivative R f) = derivative T (PowerSeries.map φ f) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_map, coeff_derivative, coeff_derivative, coeff_map, map_mul,
    map_add, map_natCast, map_one]

theorem map_value (K : ℕ) (A : R⟦X⟧) (v : R) :
    φ (value K A v) = value K (PowerSeries.map φ A) (φ v) := by
  simp only [value, map_sum, map_mul, map_pow, coeff_map]

theorem map_kernel (m : ℕ) (a : R) (f : R⟦X⟧) :
    PowerSeries.map φ (kernel m a f) = kernel m (φ a) (PowerSeries.map φ f) := by
  simp only [kernel, geom, step, map_mul, map_C, map_derivative, map_sum, map_pow,
    map_sub, map_X]

end Transport

/-- Ideal-adic version valid for arbitrarily many generators of I.
The hypothesis on the root is just the equation f(v)=0 through degree K,
where terms of V-degree > K already lie in I^(K+1). -/
theorem smallres {a c : R} (hinv : a*c = 1)
    (hz : coeff 0 f ∈ I) (hc : coeff 1 f - c ∈ I)
    (hv : v ∈ I) (hroot : value K f v ∈ I^(K+1))
    (A : R⟦X⟧) (hm : 2*K ≤ m) :
    coeff m (A * kernel m a f) - value K A v ∈ I^(K+1) := by
  let π := Ideal.Quotient.mk (I^(K+1))
  let J := I.map π
  have hnil : J^(K+1) = ⊥ := by
    unfold J
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    unfold π
    rw [Ideal.mk_ker]
  have h0 : coeff 0 (PowerSeries.map π f) ∈ J := by
    rw [coeff_map]
    exact Ideal.mem_map_of_mem π hz
  have h1 : coeff 1 (PowerSeries.map π f) - π c ∈ J := by
    rw [coeff_map, ← map_sub]
    exact Ideal.mem_map_of_mem π hc
  have hv' : π v ∈ J := Ideal.mem_map_of_mem π hv
  have hroot' : value K (PowerSeries.map π f) (π v) = 0 := by
    rw [← map_value]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hroot
  have hπ : π a * π c = 1 := by rw [← map_mul, hinv, map_one]
  apply Ideal.Quotient.eq.mp
  change π _ = π _
  rw [← coeff_map, map_mul, map_kernel, map_value]
  exact smallres_nil hπ hnil h0 h1 hv' hroot' _ hm

/-- Exactly m=2K for the choice of cut in the manuscript. -/
theorem smallres_twice {a c : R} (hinv : a*c = 1)
    (hz : coeff 0 f ∈ I) (hc : coeff 1 f - c ∈ I)
    (hv : v ∈ I) (hroot : value K f v ∈ I^(K+1))
    (A : R⟦X⟧) :
    value K A v -
      coeff (2*K) (A * ((C a * derivative R f) *
        ∑ k ∈ range (2*K+1), X^(2*K-k) * (X-C a*f)^k)) ∈ I^(K+1) := by
  rw [← kernel_explicit, ← neg_sub]
  exact (I^(K+1)).neg_mem (smallres hinv hz hc hv hroot A le_rfl)


/-! ## Existence and uniqueness at every finite order -/

lemma geom_mem {u : R} (hu : u ∈ I) (hv : v ∈ I) (n : ℕ) :
    geom (n+1) u v ∈ I := by
  rw [ECIdentity.Implicit.geom_step]
  exact I.add_mem (I.pow_mem_of_mem hu _ (by omega)) (I.mul_mem_right _ hv)

theorem value_mem (h0 : coeff 0 H ∈ I) (hv : v ∈ I) (K : ℕ) :
    value K H v ∈ I := by
  apply Ideal.sum_mem
  intro j _
  cases j with
  | zero => simpa using h0
  | succ j => exact I.mul_mem_left _ (I.pow_mem_of_mem hv _ (by omega))

theorem contract {u : R} (h1 : coeff 1 H ∈ I)
    (hu : u ∈ I) (hv : v ∈ I) (he : u-v ∈ I^n) (K : ℕ) :
    value K H u - value K H v ∈ I^(n+1) := by
  rw [value, value, ← sum_sub_distrib, pow_succ']
  apply Ideal.sum_mem
  intro j _
  rw [← mul_sub]
  cases j with
  | zero => simp
  | succ j =>
    rw [← geom_sub, ← mul_assoc]
    apply Ideal.mul_mem_mul _ he
    cases j with
    | zero =>
      have h : geom 0 u v = 1 := by simp [geom]
      rw [h, mul_one]
      exact h1
    | succ j => exact I.mul_mem_left _ (geom_mem hu hv j)

def iterate (K : ℕ) (H : R⟦X⟧) : ℕ → R
  | 0 => 0
  | n+1 => value K H (iterate K H n)

theorem iterate_mem (h0 : coeff 0 H ∈ I) (K n : ℕ) :
    iterate K H n ∈ I := by
  induction n with
  | zero => rw [iterate]; exact I.zero_mem
  | succ n ih => rw [iterate]; exact value_mem h0 ih K

theorem iteration_gain (h0 : coeff 0 H ∈ I) (h1 : coeff 1 H ∈ I) (K n : ℕ) :
    value K H (iterate K H n) - iterate K H n ∈ I^(n+1) := by
  induction n with
  | zero =>
    rw [pow_one]
    exact I.sub_mem (value_mem h0 (iterate_mem h0 _ _) _) (iterate_mem h0 _ _)
  | succ n ih =>
    rw [iterate]
    exact contract h1 (iterate_mem h0 K (n+1)) (iterate_mem h0 K n) ih K

theorem fixed_unique {u : R} (h1 : coeff 1 H ∈ I)
    (hnil : I^(K+1) = ⊥)
    (hu : u ∈ I) (hv : v ∈ I)
    (hfu : value K H u = u) (hfv : value K H v = v) : u = v := by
  have hall (n : ℕ) : u-v ∈ I^n := by
    induction n with
    | zero => exact in_power_zero I _
    | succ n ih =>
      have h := contract h1 hu hv ih K
      rwa [hfu, hfv] at h
  have h := hall (K+1)
  rwa [hnil, Ideal.mem_bot, sub_eq_zero] at h

theorem branch_nil {a c : R} (hinv : a*c = 1)
    (hnil : I^(K+1) = ⊥) (hz : coeff 0 f ∈ I) (hc : coeff 1 f - c ∈ I) :
    ∃! v : R, v ∈ I ∧ value K f v = 0 := by
  obtain ⟨h0,h1⟩ := step_simple hinv hz hc
  let v := iterate K (step a f) K
  have hv : v ∈ I := iterate_mem h0 K K
  have hfix : value K (step a f) v = v := by
    have h := iteration_gain h0 h1 K K
    rwa [hnil, Ideal.mem_bot, sub_eq_zero] at h
  have hf : value K f v = 0 := by
    have h := hfix
    rw [value_step hnil hv, sub_eq_self] at h
    calc
      _ = 1 * value K f v := (one_mul _).symm
      _ = 0 := by rw [← hinv, mul_comm a c, mul_assoc, h, mul_zero]
  refine ⟨v, ⟨hv, hf⟩, ?_⟩
  rintro u ⟨hu, he⟩
  apply fixed_unique h1 hnil hu hv _ hfix
  rw [value_step hnil hu, he, mul_zero, sub_zero]

/-- Characteristic-free substitution with no existence or uniqueness premise
on the branch and no restriction on the number of parameters. -/
theorem branch_residue {a c : R} (hinv : a*c = 1)
    (hnil : I^(K+1) = ⊥) (hz : coeff 0 f ∈ I) (hc : coeff 1 f - c ∈ I) :
    ∃! v : R, v ∈ I ∧ value K f v = 0 ∧
      ∀ (A : R⟦X⟧) (m : ℕ), 2*K ≤ m →
        coeff m (A * kernel m a f) = value K A v := by
  obtain ⟨v, ⟨hv,hf⟩, huniq⟩ := branch_nil hinv hnil hz hc
  exact ⟨v, ⟨hv, hf, fun A _ hm => smallres_nil hinv hnil hz hc hv hf A hm⟩,
    fun u hu => huniq u ⟨hu.1,hu.2.1⟩⟩


/-! ## Computing the scalar geometric kernel by halving -/

theorem geom_split (x y : R) (a b : ℕ) :
    geom (a+b+1) x y = y^(b+1) * geom a x y + x^(a+1) * geom b x y := by
  induction b with
  | zero =>
    have hzero : geom 0 x y = 1 := by simp [geom]
    rw [Nat.add_zero, ECIdentity.Implicit.geom_step, hzero, pow_one]
    ring
  | succ b ih =>
    rw [show a+(b+1)+1 = a+b+1+1 by omega, ECIdentity.Implicit.geom_step, ih,
      ECIdentity.Implicit.geom_step b x y, show a+b+1+1 = a+1+(b+1) by omega,
      pow_add, pow_succ y (b+1)]
    ring

theorem geom_odd (x y : R) (j : ℕ) :
    geom (2*j+1) x y = (x^(j+1)+y^(j+1)) * geom j x y := by
  rw [two_mul, geom_split]
  ring

theorem geom_even (x y : R) (j : ℕ) :
    geom (2*j+2) x y = x^(2*j+2) + y*(x^(j+1)+y^(j+1))*geom j x y := by
  rw [ECIdentity.Implicit.geom_step, geom_odd, mul_assoc y]

#print axioms AtLeast.mul
#print axioms AtLeast.pow
#print axioms AtLeast.vanish
#print axioms cauchy
#print axioms factor_root
#print axioms weighted_cauchy
#print axioms derivative_remainder
#print axioms fixed_point_residue
#print axioms kernel_explicit
#print axioms smallres_nil
#print axioms map_kernel
#print axioms smallres
#print axioms smallres_twice
#print axioms contract
#print axioms iteration_gain
#print axioms branch_nil
#print axioms branch_residue
#print axioms geom_split
#print axioms geom_odd
#print axioms geom_even

end
end ECIdentity.ResidueKernel

