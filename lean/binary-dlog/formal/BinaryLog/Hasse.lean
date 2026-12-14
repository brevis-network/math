import BinaryLog.Gap
import BinaryLog.Moment
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Elimination of a short-coefficient relation by Hasse differentiation

The main identity used here is the Hasse product rule with cleared
denominators.  We prove the coefficient bounds by a triangular recurrence,
without introducing formal reciprocals. The denominator can be taken as the
product of the distinct linear factors, regardless of their multiplicities.
-/

open Polynomial Finset

namespace BinaryLog.Hasse

noncomputable section

variable {K : Type*} [Field K]

/-- An interval of zero coefficients with a half-open upper end. -/
def Gap (P : K[X]) (a b : ℕ) : Prop :=
  ∀ n, a ≤ n → n < b → P.coeff n = 0

variable {P Q F : K[X]} {a b d : ℕ}

theorem Gap.mul_left (h : Gap P a b) (hQ : Q.natDegree ≤ d) :
    Gap (Q * P) (a + d) b := by
  intro n hlo hhi
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have heq := Finset.mem_antidiagonal.mp hij
  by_cases hi : d < ij.1
  · rw [coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hi), zero_mul]
  · rw [h ij.2 (by omega) (by omega), mul_zero]

theorem Gap.hasse (h : Gap P a b) (k : ℕ) :
    Gap (hasseDeriv k P) a (b - k) := by
  intro n hlo hhi
  rw [hasseDeriv_coeff, h (n+k) (by omega) (by omega), mul_zero]

/-- A common denominator for all logarithmic Hasse derivatives of `P`. -/
def Denom (P F : K[X]) : Prop :=
  ∀ k : ℕ, P ∣ F^k * hasseDeriv k P

theorem Denom.of_dvd (h : P ∣ F) : Denom P F := by
  intro k
  by_cases hk : k = 0
  · simp [hk]
  · exact dvd_mul_of_dvd_left (h.trans (dvd_pow_self F hk)) _

theorem Denom.mul (hp : Denom P F) (hq : Denom Q F) : Denom (P * Q) F := by
  intro k
  rw [hasseDeriv_mul, Finset.mul_sum]
  refine Finset.dvd_sum fun ij hij => ?_
  have heq := Finset.mem_antidiagonal.mp hij
  rw [← heq, pow_add, mul_mul_mul_comm]
  exact mul_dvd_mul (hp ij.1) (hq ij.2)

theorem Denom.pow (hp : Denom P F) (n : ℕ) : Denom (P^n) F := by
  induction n with
  | zero => rw [pow_zero]; exact Denom.of_dvd (one_dvd _)
  | succ n ih => rw [pow_succ]; exact ih.mul hp

theorem Denom.prod {ι : Type*} (s : Finset ι) (f : ι → K[X])
    (h : ∀ i ∈ s, Denom (f i) F) : Denom (∏ i ∈ s, f i) F := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Denom.of_dvd (one_dvd _)
  | @insert x s hx ih =>
    rw [prod_insert hx]
    exact (h x (mem_insert_self ..)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem Denom.prod_pow {ι : Type*} (s : Finset ι) (f : ι → K[X]) (w : ι → ℕ) :
    Denom (∏ i ∈ s, (f i)^(w i)) (∏ i ∈ s, f i) := by
  exact Denom.prod _ _ fun i hi =>
    (Denom.of_dvd (Finset.dvd_prod_of_mem f hi)).pow (w i)

/-- The cleared numerator has degree at most `k * F.natDegree`. -/
theorem Denom.numerator (hp : Denom P F) (hP : P ≠ 0) (k : ℕ) :
    ∃ B : K[X], F^k * hasseDeriv k P = P * B ∧ B.natDegree ≤ k * F.natDegree := by
  obtain ⟨B,hB⟩ := hp k
  refine ⟨B,hB,?_⟩
  by_cases h : B = 0
  · simp [h]
  have hdeg : (F^k * hasseDeriv k P).natDegree ≤ k * F.natDegree + P.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add natDegree_pow_le
      ((natDegree_hasseDeriv_le P k).trans (Nat.sub_le _ _)))
  rw [hB, natDegree_mul hP h] at hdeg
  omega

/-- Differentiate only the right factor of a product. Clearing a common
denominator costs `l * d` coefficients at the lower end of the gap and
`l` coefficients at the upper end. -/
theorem gap_transfer (hp : Denom P F) (hP : P ≠ 0) (hd : F.natDegree ≤ d)
    (h : Gap (P * Q) a b) (l : ℕ) :
    Gap (F^l * P * hasseDeriv l Q) (a + l * d) (b - l) := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    have hdeg : (F^l).natDegree ≤ l * d :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd)
    have htop := (h.hasse l).mul_left hdeg
    intro n hlo hhi
    have hz := htop n hlo hhi
    rw [hasseDeriv_mul, Finset.mul_sum, finsetSum_coeff] at hz
    have hmem : (0,l) ∈ Finset.antidiagonal l := Finset.mem_antidiagonal.mpr (zero_add _)
    rw [Finset.sum_eq_single_of_mem (0,l) hmem] at hz
    · simpa only [hasseDeriv_zero', mul_assoc] using hz
    · intro ij hij hne
      obtain ⟨i,j⟩ := ij
      simp only at *
      have hij' : i + j = l := Finset.mem_antidiagonal.mp hij
      have hj : j < l := by
        have hi : i ≠ 0 := by
          intro hi
          exact hne (Prod.ext hi (by omega))
        omega
      obtain ⟨B,hB,hdegB⟩ := hp.numerator hP i
      have heq :
          F^l * (hasseDeriv i P * hasseDeriv j Q) =
          B * (F^j * P * hasseDeriv j Q) := by
        rw [← hij', pow_add, mul_mul_mul_comm, hB]
        ring
      rw [heq]
      apply (ih j hj).mul_left (hdegB.trans (Nat.mul_le_mul_left i hd)) n
      · rw [← hij', add_mul] at hlo
        omega
      · omega

/-- Vanishing of the first `q-1` nonconstant Hasse derivatives. -/
def Frozen (P : K[X]) (q : ℕ) : Prop :=
  ∀ j, 0 < j → j < q → hasseDeriv j P = 0

variable {q l m k : ℕ}

theorem Frozen.mul_right (hP : Frozen P q) (Q : K[X]) (hl : l < q) :
    hasseDeriv l (P * Q) = P * hasseDeriv l Q := by
  rw [hasseDeriv_mul, Finset.sum_eq_single_of_mem (0,l)
    (Finset.mem_antidiagonal.mpr (zero_add l))]
  · simp
  · intro ij hij hne
    have heq := Finset.mem_antidiagonal.mp hij
    have hpos : 0 < ij.1 := by
      by_contra h
      exact hne (Prod.ext (by omega) (by omega))
    rw [hP ij.1 hpos (by omega), zero_mul]

theorem Frozen.mul (hP : Frozen P q) (hQ : Frozen Q q) : Frozen (P * Q) q := by
  intro j hj hj'
  rw [hP.mul_right _ hj', hQ j hj hj', mul_zero]

theorem Frozen.C (c : K) (q : ℕ) : Frozen (Polynomial.C c) q := by
  intro j hj _
  exact hasseDeriv_C j c hj

theorem Frozen.X_pow [CharP K 2] (hq : q = 2^k) : Frozen (X^q : K[X]) q := by
  subst q
  intro j hj hj'
  have hz : (↑((2^k).choose j) : K) = 0 :=
    (CharP.cast_eq_zero_iff K 2 _).mpr (Nat.prime_two.dvd_choose_pow hj.ne' hj'.ne)
  rw [← one_mul (X ^ _), ← C_1, C_mul_X_pow_eq_monomial, hasseDeriv_monomial, hz]
  simp

theorem Frozen.expand [CharP K 2] (hq : q = 2^k) (U : K[X]) :
    Frozen (Polynomial.expand K q U) q := by
  induction U using Polynomial.induction_on with
  | C c => rw [expand_C]; exact Frozen.C c q
  | add A B hA hB =>
    intro j hj hj'
    rw [map_add, map_add, hA j hj hj', hB j hj hj', add_zero]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, expand_X]
    exact ih.mul (Frozen.X_pow hq)

theorem hasseDeriv_X_pow_le (i : ℕ) (hi : i ≤ l) :
    hasseDeriv l (X ^ i : K[X]) = if i = l then 1 else 0 := by
  by_cases h : i = l
  · subst i
    rw [if_pos rfl, ← one_mul (X^l), ← C_1, C_mul_X_pow_eq_monomial, hasseDeriv_monomial]
    simp
  · rw [if_neg h]
    exact hasseDeriv_eq_zero_of_lt_natDegree _ _ (by rw [natDegree_X_pow]; omega)

/-- A row of the dual coefficient matrix, encoded in reverse column order. -/
def row (M : Matrix (Fin (m+1)) (Fin m) K) (i : Fin (m+1)) : K[X] :=
  ∑ j : Fin m, C (M i j) * X ^ (m - (j.val + 1))

/-- Pack the rows at strides `q` and use one-based row offsets. -/
def pack (M : Matrix (Fin (m+1)) (Fin m) K) (q : ℕ) : K[X] :=
  ∑ i : Fin (m+1), expand K q (row M i) * X ^ (i.val + 1)

theorem coeff_row (M : Matrix (Fin (m+1)) (Fin m) K) (i : Fin (m+1)) (j : Fin m) :
    (row M i).coeff (m - (j.val+1)) = M i j := by
  rw [row, finsetSum_coeff, Finset.sum_eq_single_of_mem j (mem_univ _)]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro j' _ hne
    rw [coeff_C_mul_X_pow, if_neg]
    intro heq
    exact hne (Fin.ext (by omega))

theorem degree_row (M : Matrix (Fin (m+1)) (Fin m) K) (i : Fin (m+1)) :
    (row M i).natDegree ≤ m - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

/-- The Hasse derivative of order given by the last nonzero row
selects precisely that row, expanded by `q`. -/
theorem select_row [CharP K 2] (hq : q = 2^k)
    (hmq : m + 1 < q) (M : Matrix (Fin (m+1)) (Fin m) K) (hM : M ≠ 0) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ m + 1 ∧ ∃ U : K[X],
      U ≠ 0 ∧ U.natDegree ≤ m - 1 ∧ hasseDeriv l (pack M q) = expand K q U := by
  classical
  let s := univ.filter fun i => row M i ≠ 0
  have hs : s.Nonempty := by
    by_contra hnone
    apply hM
    ext i j
    have hz : row M i = 0 := by
      by_contra h
      exact hnone ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    rw [← coeff_row M i j, hz, coeff_zero, Matrix.zero_apply]
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image s (fun i => i.val) hs
  refine ⟨i.val + 1, by omega, by omega, row M i, (mem_filter.mp hi).2, degree_row M i, ?_⟩
  rw [pack, map_sum, sum_eq_single_of_mem i (mem_univ _)]
  · rw [(Frozen.expand hq _).mul_right _ (by omega), hasseDeriv_X_pow_le _ le_rfl,
      if_pos rfl, mul_one]
  · intro j _ hne
    by_cases hz : row M j = 0
    · rw [hz, map_zero, zero_mul, map_zero]
    have hj := hmax j (mem_filter.mpr ⟨mem_univ _,hz⟩)
    have hne' : j.val + 1 ≠ i.val + 1 := fun h => hne (Fin.ext (by omega))
    rw [(Frozen.expand hq _).mul_right _ (by omega), hasseDeriv_X_pow_le _ (by omega),
      if_neg hne', mul_zero]

open BinaryLog.Moment

/-- One exponent in the packed polynomial against the reflected target index. -/
theorem pack_term (P : K[X]) (c : K) (i j q m u : ℕ)
    (hj : j ≤ m) (hu : u ≤ m*q) :
    (P * (expand K q (C c * X^(m-j)) * X^i)).coeff (m*q-u) =
      entry P.coeff q u i j * c := by
  rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul, mul_assoc (C c), ← pow_add,
      ← mul_assoc, coeff_mul_X_pow', mul_comm P, coeff_C_mul]
  have he : q*(m-j) + q*j = m*q := by rw [← mul_add, Nat.sub_add_cancel hj, mul_comm]
  unfold entry
  split_ifs with h h'
  · rw [show m*q-u-(q*(m-j)+i) = q*j-(i+u) by omega, mul_comm]
  · omega
  · omega
  · rw [zero_mul]

/-- Coefficients in the middle block are precisely the pairings with
the augmented carry matrices. -/
theorem coeff_pack (P : K[X]) (M : Matrix (Fin (m+1)) (Fin m) K) (u : ℕ)
    (hu : u ≤ m*q) :
    (P * pack M q).coeff (m*q-u) =
      ∑ i, ∑ j, augmented P.coeff q u m i j * M i j := by
  rw [pack, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row, map_sum, Finset.sum_mul, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact pack_term P (M i j) (i.val+1) (j.val+1) q m u (by omega) hu

/-- Coordinates of a linear functional in the standard matrix basis. -/
def dualMatrix (φ : Matrix (Fin (m+1)) (Fin m) K →ₗ[K] K) :
    Matrix (Fin (m+1)) (Fin m) K := Matrix.of fun i j => φ (Matrix.single i j 1)

theorem dualMatrix_apply (φ : Matrix (Fin (m+1)) (Fin m) K →ₗ[K] K)
    (A : Matrix (Fin (m+1)) (Fin m) K) :
    (∑ i, ∑ j, A i j * dualMatrix φ i j) = φ A := by
  have hA : (∑ i, ∑ j, A i j • Matrix.single i j (1:K)) = A := by
    ext i j
    simp [Matrix.sum_apply, Matrix.smul_single, Matrix.single_apply, ite_and]
  simpa only [map_sum, map_smul, dualMatrix, Matrix.of_apply, smul_eq_mul] using
    congrArg φ hA

theorem dualMatrix_ne_zero (φ : Matrix (Fin (m+1)) (Fin m) K →ₗ[K] K)
    (hφ : φ ≠ 0) : dualMatrix φ ≠ 0 := by
  intro hz
  apply hφ
  ext A
  rw [← dualMatrix_apply φ A, hz]
  simp

/-- Missing span forces an entire coefficient band in the product. -/
theorem gap_of_not_span (P : K[X]) (hm : 0 < m)
    (h : Submodule.span K (Set.range fun u : ↥(Set.Icc 1 (q-3)) =>
      augmented P.coeff q u.val m) ≠ ⊤) :
    ∃ M : Matrix (Fin (m+1)) (Fin m) K,
      M ≠ 0 ∧ Gap (P * pack M q) ((m-1)*q+3) (m*q) := by
  obtain ⟨φ,hφ,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  refine ⟨dualMatrix φ, dualMatrix_ne_zero φ hφ, ?_⟩
  intro n hlo hhi
  have he : (m-1)*q + q = m*q := by
    rw [← Nat.succ_mul, show (m-1).succ = m by omega]
  let u : ↥(Set.Icc 1 (q-3)) := ⟨m*q-n, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have he' : m*q-u.val = n := by dsimp [u]; omega
  have hu : u.val ≤ m*q := Nat.sub_le _ _
  rw [← he', coeff_pack P _ u.val hu, dualMatrix_apply]
  exact LinearMap.mem_ker.mp ((Submodule.span_le.mp hker) (Set.mem_range_self u))

/-- Split off a nonzero initial segment. This is stated directly in the
degree and coefficient language needed for the subsequent square peeling. -/
theorem split_gap {W : K[X]} {r s δ : ℕ} (hW : W ≠ 0)
    (ht : W.natTrailingDegree ≤ r)
    (h : ∀ n, r + δ < n → n + δ < s → W.coeff n = 0) :
    ∃ L J : K[X], L ≠ 0 ∧ L.natDegree ≤ r + δ ∧
      (∀ n, n + δ < s → J.coeff n = 0) ∧ W = L + J := by
  let L := ∑ n ∈ range (r + δ + 1), monomial n (W.coeff n)
  have hlow (n : ℕ) : L.coeff n = if n ≤ r + δ then W.coeff n else 0 := by
    simp [L,finsetSum_coeff,coeff_monomial]
  refine ⟨L, W-L, ?_, ?_, ?_, by abel⟩
  · intro hz
    have hc := hlow W.natTrailingDegree
    rw [hz, coeff_zero, if_pos (by omega)] at hc
    exact (trailingCoeff_nonzero_iff_nonzero.mpr hW) hc.symm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hlow, if_neg (by omega)]
  · intro n hn
    rw [coeff_sub, hlow]
    split_ifs with h'
    · exact sub_self _
    · rw [h n (by omega) hn, sub_zero]

variable {ι : Type*} [Fintype ι]

theorem degree_factors (β : ι → K) :
    (∏ i, (1 + C (β i) * X)).natDegree ≤ Fintype.card ι := by
  refine (natDegree_prod_le _ _).trans ?_
  have h : ∀ i ∈ (univ : Finset ι), (1 + C (β i) * X).natDegree ≤ 1 := by
    intro i _
    refine (natDegree_add_le ..).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le ..).trans (by simp)
  simpa using Finset.sum_le_card_nsmul _ _ 1 h

theorem trailing_bound (β : ι → K) (a : ι → ℕ) (U : K[X])
    (hU : U ≠ 0) (hq : 0 < q) :
    (BinaryLog.Gap.factors β a * expand K q U).natTrailingDegree ≤
      U.natDegree * q := by
  have ht : (BinaryLog.Gap.factors β a).natTrailingDegree = 0 := by
    apply natTrailingDegree_eq_zero.mpr
    right
    rw [coeff_zero_eq_eval_zero, BinaryLog.Gap.factors_at_zero]
    exact one_ne_zero
  rw [natTrailingDegree_mul (BinaryLog.Gap.factors_ne_zero _ _) ((expand_ne_zero hq).mpr hU), ht, zero_add]
  exact (natTrailingDegree_le_natDegree _).trans (le_of_eq (natDegree_expand q U))

/-- For a polynomial that is a product of powers of linear factors,
differentiate away all but the last row of a packed relation. -/
theorem packed_elimination [CharP K 2] (β : ι → K) (a : ι → ℕ)
    (hq : q = 2^k) (hmq : m + 1 < q)
    (M : Matrix (Fin (m+1)) (Fin m) K) (hM : M ≠ 0)
    (h : Gap ((∏ i, (1 + C (β i) * X)^(a i)) * pack M q) ((m-1)*q+3) (m*q)) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ m + 1 ∧ ∃ U : K[X],
      U ≠ 0 ∧ U.natDegree ≤ m-1 ∧
      Gap ((∏ i, (1 + C (β i) * X)^(a i + l)) * expand K q U)
        ((m-1)*q + 3 + l * Fintype.card ι) (m*q - l) := by
  obtain ⟨l,hpos,hbound,U,hU,hdeg,hderive⟩ := select_row hq hmq M hM
  refine ⟨l,hpos,hbound,U,hU,hdeg,?_⟩
  have hh := gap_transfer (Denom.prod_pow univ (fun i => 1 + C (β i) * X) a)
    (BinaryLog.Gap.factors_ne_zero β a) (degree_factors β) h l
  rw [hderive] at hh
  simp_rw [pow_add]
  rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_comm (∏ i, (1 + C (β i) * X)^a i)]
  exact hh

/-- If the carry matrices fail to span, some offset yields the two
polynomials in the gap argument. No division by a factorial is needed. -/
theorem split_of_not_span [CharP K 2] (β : ι → K) (a : ι → ℕ) (δ : ℕ)
    (hq : q = 2^k) (hm : 0 < m) (hmq : m + 1 < q)
    (hδ : 3 + (m+1)*Fintype.card ι ≤ δ) (hδ' : m+1 ≤ δ)
    (h : Submodule.span K (Set.range fun u : ↥(Set.Icc 1 (q-3)) =>
      augmented (∏ i, (1 + C (β i) * X)^(a i)).coeff q u.val m) ≠ ⊤) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ m + 1 ∧ ∃ U L J : K[X],
      U ≠ 0 ∧ U.natDegree ≤ m-1 ∧ L ≠ 0 ∧ L.natDegree ≤ (m-1)*q+δ ∧
      (∀ n, n+δ < m*q → J.coeff n = 0) ∧
      (∏ i, (1 + C (β i) * X)^(a i + l)) * U.comp (X^q) = L + J := by
  obtain ⟨M,hM,hgap⟩ := gap_of_not_span _ hm h
  obtain ⟨l,hl,hl',U,hU,hUdeg,hband⟩ := packed_elimination β a hq hmq M hM hgap
  have hq0 : 0 < q := by omega
  have hW := mul_ne_zero (BinaryLog.Gap.factors_ne_zero β (fun i => a i + l)) ((expand_ne_zero hq0).mpr hU)
  have ht := (trailing_bound β (fun i => a i + l) U hU hq0).trans
    (Nat.mul_le_mul_right q hUdeg)
  have hlcard := Nat.mul_le_mul_right (Fintype.card ι) hl'
  obtain ⟨L,J,hL,hdeg,hJ,heq⟩ := split_gap (δ := δ) (s := m*q) hW ht
    (fun n hn hn' => hband n (by omega) (by omega))
  exact ⟨l,hl,hl',U,L,J,hU,hUdeg,hL,hdeg,hJ,heq⟩


/-- Full span of the augmented carry matrices, derived from the binary
weight inequalities rather than assumed. -/
theorem augmented_span [CharP K 2] [PerfectRing K 2]
    (β : ι → K) (a : ι → ℕ) (k q m δ : ℕ)
    (hq : q = 2^k) (hm : 0 < m) (hmq : m + 1 < q)
    (hinj : Function.Injective β) (hβ : ∀ i, β i ≠ 0)
    (hδ : 3 + (m+1)*Fintype.card ι ≤ δ) (hδ' : m+1 ≤ δ)
    (ha : ∀ i, a i + (m+1) < q)
    (htot : (m-1)*q + δ < ∑ i, a i)
    (hgap : ∀ l : ℕ, 1 ≤ l → l ≤ m+1 → ∀ b : ℕ, b < k →
      2 * δ + 2^b * (∑ i, (a i+l) / 2^b % 2) < q + ∑ i, (a i+l) % (2^b)) :
    Submodule.span K (Set.range fun u : ↥(Set.Icc 1 (q-3)) =>
      augmented (BinaryLog.Gap.factors β a).coeff q u.val m) = ⊤ := by
  by_contra h
  obtain ⟨l,hl,hl',U,L,J,_,_,hL,hdeg,hJ,heq⟩ :=
    split_of_not_span β a δ hq hm hmq hδ hδ' h
  exact BinaryLog.Gap.no_gap β (fun i => a i+l) U L J k q m δ hq hm hinj hβ
    (fun i => (Nat.add_le_add_left hl' (a i)).trans_lt (ha i))
    (htot.trans_le (Finset.sum_le_sum fun i _ => Nat.le_add_right (a i) l))
    (hgap l hl hl') hL hdeg hJ heq
end

end BinaryLog.Hasse
