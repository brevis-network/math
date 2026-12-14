import BinaryHermite.Basic
import BinaryLog.Hasse

/-!
# The Hermite equations and their shifts

The starting polynomial with arbitrary exponents is built by repeated
multiplication by linear factors. The same operation proves the
endpoint shift used in the search. Multiplication by a power of two
does not change the auxiliary polynomials at all, and can be cancelled
at every tabulated point where the factor is nonzero.
-/

namespace BinaryHermite
open Polynomial
open BinaryLog.Hasse

variable {K : Type*} [Field K]

theorem linear_hasse_mul (a : K) (P : K[X]) (j : ℕ) :
    hasseDeriv (j+1) (P * factor a) =
      hasseDeriv (j+1) P * factor a + hasseDeriv j P * C a := by
  rw [factor,mul_comm P,hasseDeriv_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => hasseDeriv i (1 + C a * X) * hasseDeriv k P)]
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  have hz (i : ℕ) : hasseDeriv (i+1+1) (1 + C a * X) = 0 := by
    apply hasseDeriv_eq_zero_of_lt_natDegree
    have h : (1 + C a * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    omega
  simp only [hz,zero_mul,Finset.sum_const_zero,zero_add,hasseDeriv_zero',Nat.sub_zero,
    hasseDeriv_one',derivative_add,derivative_one,derivative_C_mul,
    derivative_X,mul_one,Nat.add_sub_cancel]
  ring

theorem linear_frozen [CharP K 2] (a : K) {r k : ℕ} (hr : r = 2^k) :
    Frozen ((1 + C a * X)^r) r := by
  have he : (1 + C a * X)^r = expand K r (1 + C (a^r) * X) := by
    rw [map_add,map_one,map_mul,expand_C,expand_X,hr,add_pow_char_pow,one_pow,mul_pow,C_pow]
  rw [he]
  exact Frozen.expand hr _

noncomputable def shifted (a : K) (G : K[X]) (A : ℕ → K[X]) : ℕ → K[X]
  | 0 => A 0
  | j+1 => A (j+1) + C a * G * A j

theorem shifted_degree (a : K) {G : K[X]} {A : ℕ → K[X]} {r d : ℕ}
    (hG : G.natDegree ≤ d-1)
    (hA : ∀ j < r, (A j).natDegree ≤ j * (d-1)) :
    ∀ j < r, (shifted a G A j).natDegree ≤ j * (d-1) := by
  intro j hj
  cases j with
  | zero => exact hA 0 hj
  | succ j =>
    rw [shifted]
    apply (natDegree_add_le _ _).trans
    apply max_le (hA (j+1) hj)
    have hb := (natDegree_C_mul_le a G).trans hG
    refine natDegree_mul_le.trans ((Nat.add_le_add hb (hA j (by omega))).trans ?_)
    rw [Nat.succ_mul,add_comm]

theorem shifted_eq (a : K) {F G P : K[X]} {A : ℕ → K[X]} {z R : K} {r : ℕ}
    (hF : F = factor a * G)
    (hA : ∀ j < r, (F.eval z)^j * (hasseDeriv j P).eval z = R * (A j).eval z) :
    ∀ j < r, (F.eval z)^j * (hasseDeriv j (P * factor a)).eval z =
      (R * (factor a).eval z) * (shifted a G A j).eval z := by
  intro j hj
  cases j with
  | zero =>
    have h := hA 0 hj
    simp only [pow_zero,one_mul,hasseDeriv_zero'] at h
    rw [shifted,hasseDeriv_zero',eval_mul,pow_zero,one_mul,h]
    ring
  | succ j =>
    rw [linear_hasse_mul,eval_add,eval_mul,eval_mul,eval_C,shifted,eval_add,eval_mul,eval_mul,eval_C]
    calc
      _ = (factor a).eval z * ((F.eval z)^(j+1) * (hasseDeriv (j+1) P).eval z) +
          F.eval z * a * ((F.eval z)^j * (hasseDeriv j P).eval z) := by rw [pow_succ]; ring
      _ = _ := by rw [hA _ hj,hA j (by omega),hF,eval_mul]; ring

variable {d r : ℕ} {b : Fin d → K} {Ω : Finset K} {R S : K → K}
  {P : K[X]} {A : ℕ → K[X]}

/-- The complementary product avoids polynomial division. -/
noncomputable def cofactor (b : Fin d → K) (i : Fin d) : K[X] :=
  ∏ t ∈ Finset.univ.erase i, factor (b t)

theorem factor_cofactor (b : Fin d → K) (i : Fin d) :
    F b = factor (b i) * cofactor b i :=
  (Finset.mul_prod_erase _ (fun j => factor (b j)) (Finset.mem_univ i)).symm

theorem cofactor_degree (b : Fin d → K) (i : Fin d) :
    (cofactor b i).natDegree ≤ d - 1 := by
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _t ∈ Finset.univ.erase i, 1 := by
      apply Finset.sum_le_sum
      intro t _
      unfold factor
      exact (natDegree_add_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    _ = d - 1 := by
      rw [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ,Fintype.card_fin]

theorem Equations.eval_eq (h : Equations r b Ω R P A) (hr : 0 < r)
    {z : K} (hz : z ∈ Ω) : P.eval z = R z := by
  simpa only [pow_zero,one_mul,hasseDeriv_zero',h.first,eval_one,mul_one] using h.value z hz 0 hr

/-- Multiplication by one factor updates the auxiliary by one step
of the cleared Hasse product rule. -/
theorem Equations.mul_linear (h : Equations r b Ω R P A) (i : Fin d) :
    Equations r b Ω (fun z => R z * (factor (b i)).eval z) (P * factor (b i))
      (shifted (b i) (cofactor b i) A) where
  first := h.first
  degree := shifted_degree _ (cofactor_degree b i) h.degree
  value z hz := shifted_eq _ (factor_cofactor b i) (h.value z hz)

theorem Solves.eval_eq (h : Solves r b Ω R P) (hr : 0 < r)
    {z : K} (hz : z ∈ Ω) : P.eval z = R z := by
  obtain ⟨_,ha⟩ := h
  exact ha.eval_eq hr hz

/-- Only values on the tabulated set enter the equations. -/
theorem Solves.congr (h : Solves r b Ω R P) (he : ∀ z ∈ Ω, R z = S z) :
    Solves r b Ω S P := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A,hA.first,hA.degree,?_⟩
  intro z hz j hj
  rw [← he z hz]
  exact hA.value z hz j hj

theorem Solves.mul_linear (h : Solves r b Ω R P) (i : Fin d) :
    Solves r b Ω (fun z => R z * (factor (b i)).eval z) (P * factor (b i)) := by
  obtain ⟨_,hA⟩ := h
  exact ⟨_,hA.mul_linear i⟩

section Power

variable [CharP K 2]

/-- All positive Hasse derivatives of order below r ignore this
factor, so the same auxiliary family works. -/
theorem Equations.mul_pow (h : Equations r b Ω R P A) (hr : ∃ k : ℕ, r = 2^k) (i : Fin d) :
    Equations r b Ω (fun z => R z * (factor (b i)).eval z ^ r) (P * factor (b i)^r) A := by
  obtain ⟨k,hk⟩ := hr
  have hf : Frozen (factor (b i)^r) r := linear_frozen (b i) hk
  refine ⟨h.first,h.degree,?_⟩
  intro z hz j hj
  rw [mul_comm P,hf.mul_right P hj,eval_mul,eval_pow,mul_left_comm,h.value z hz j hj]
  ring

/-- Cancellation is valid because none of the tabulated points is a
root of the linear factor. -/
theorem Equations.div_pow (hr : ∃ k : ℕ, r = 2^k) (i : Fin d)
    (hn : ∀ z ∈ Ω, (factor (b i)).eval z ≠ 0)
    (h : Equations r b Ω (fun z => R z * (factor (b i)).eval z ^ r)
      (P * factor (b i)^r) A) :
    Equations r b Ω R P A := by
  obtain ⟨k,hk⟩ := hr
  have hf : Frozen (factor (b i)^r) r := linear_frozen (b i) hk
  refine ⟨h.first,h.degree,?_⟩
  intro z hz j hj
  have he := h.value z hz j hj
  rw [mul_comm P,hf.mul_right P hj,eval_mul,eval_pow,mul_left_comm] at he
  apply mul_left_cancel₀ (pow_ne_zero r (hn z hz))
  rw [he]
  ring

theorem Solves.mul_pow (h : Solves r b Ω R P) (hr : ∃ k : ℕ, r = 2^k) (i : Fin d) :
    Solves r b Ω (fun z => R z * (factor (b i)).eval z ^ r) (P * factor (b i)^r) := by
  obtain ⟨_,hA⟩ := h
  exact ⟨_,hA.mul_pow hr i⟩

theorem Solves.div_pow (hr : ∃ k : ℕ, r = 2^k) (i : Fin d)
    (hn : ∀ z ∈ Ω, (factor (b i)).eval z ≠ 0)
    (h : Solves r b Ω (fun z => R z * (factor (b i)).eval z ^ r)
      (P * factor (b i)^r)) :
    Solves r b Ω R P := by
  obtain ⟨_,hA⟩ := h
  exact ⟨_,Equations.div_pow hr i hn hA⟩

end Power

/-- A constant polynomial solves the constant table without needing
its value to be nonzero. -/
theorem constant_solves (r : ℕ) (b : Fin d → K) (Ω : Finset K) (u : K) :
    Solves r b Ω (fun z => (C u).eval z) (C u) := by
  refine ⟨fun j => if j = 0 then 1 else 0,by simp,?_,?_⟩
  · intro j _
    split <;> simp
  · intro z _ j _
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj,hasseDeriv_C j u (Nat.pos_of_ne_zero hj)]

/-- Any power of one factor is allowed, with no bound on its exponent. -/
theorem Solves.mul_factor_pow (h : Solves r b Ω (fun z => P.eval z) P)
    (i : Fin d) (n : ℕ) :
    Solves r b Ω (fun z => (P * factor (b i)^n).eval z) (P * factor (b i)^n) := by
  induction n with
  | zero => simpa only [pow_zero,mul_one] using h
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    exact (ih.mul_linear i).congr (fun _ _ => eval_mul.symm)

/-- The true polynomial with arbitrary exponents and common scalar
solves the Hermite equations for its own values. -/
theorem actual_solves (r : ℕ) (b : Fin d → K) (Ω : Finset K) (y : Fin d → ℕ) (u : K) :
    Solves r b Ω (fun z => (actual b y u).eval z) (actual b y u) := by
  have go (s : Finset (Fin d)) :
      Solves r b Ω (fun z => (C u * ∏ i ∈ s, factor (b i) ^ y i).eval z)
        (C u * ∏ i ∈ s, factor (b i) ^ y i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty,mul_one] using constant_solves r b Ω u
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,mul_comm (factor (b i) ^ y i),← mul_assoc]
      exact ih.mul_factor_pow i (y i)
  exact go Finset.univ

/-- A table specified only on Ω can be used directly. -/
theorem Solves.actual (y : Fin d → ℕ) (u : K)
    (he : ∀ z ∈ Ω, (BinaryHermite.actual b y u).eval z = R z) :
    Solves r b Ω R (BinaryHermite.actual b y u) :=
  (actual_solves r b Ω y u).congr he

section Degrees

theorem factor_ne_zero (x : K) : factor x ≠ 0 := by
  intro h
  have he := congrArg (eval 0) h
  simp [factor] at he

theorem factor_degree {x : K} (hx : x ≠ 0) : (factor x).natDegree = 1 := by
  rw [factor,natDegree_add_eq_right_of_natDegree_lt,natDegree_C_mul_X x hx]
  rw [natDegree_C_mul_X x hx,natDegree_one]
  exact Nat.zero_lt_one

theorem factor_degree_le (x : K) : (factor x).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

theorem powers_ne_zero (b : Fin d → K) (y : Fin d → ℕ) : powers b y ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (factor_ne_zero _)

theorem actual_ne_zero (b : Fin d → K) (y : Fin d → ℕ) {u : K} (hu : u ≠ 0) :
    actual b y u ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr hu) (powers_ne_zero b y)

theorem powers_degree_le (b : Fin d → K) (y : Fin d → ℕ) :
    (powers b y).natDegree ≤ ∑ i, y i := by
  apply (natDegree_prod_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [natDegree_pow]
  exact (Nat.mul_le_mul_left (y i) (factor_degree_le _)).trans (Nat.mul_one _).le

theorem powers_degree (hb : ∀ i, b i ≠ 0) (y : Fin d → ℕ) :
    (powers b y).natDegree = ∑ i, y i := by
  rw [powers,natDegree_prod _ _ (fun i _ => pow_ne_zero _ (factor_ne_zero _))]
  simp only [natDegree_pow,factor_degree (hb _),mul_one]

theorem actual_degree_le (b : Fin d → K) (y : Fin d → ℕ) (u : K) :
    (actual b y u).natDegree ≤ ∑ i, y i :=
  (natDegree_C_mul_le _ _).trans (powers_degree_le b y)

theorem actual_degree (hb : ∀ i, b i ≠ 0) (y : Fin d → ℕ) {u : K} (hu : u ≠ 0) :
    (actual b y u).natDegree = ∑ i, y i := by
  rw [actual,natDegree_C_mul hu,powers_degree hb]

theorem F_degree_le (b : Fin d → K) : (F b).natDegree ≤ d := by
  have h := powers_degree_le b (fun _ => 1)
  simpa [powers,F] using h

theorem F_degree (hb : ∀ i, b i ≠ 0) : (F b).natDegree = d := by
  simpa [powers,F] using powers_degree hb (fun _ => 1)

end Degrees

end BinaryHermite
