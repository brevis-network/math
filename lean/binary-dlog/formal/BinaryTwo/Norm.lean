import BinaryHermite.Basic

/-!
# The local Artin–Schreier norm

The polynomial `U` is the low trace sum multiplied by `X^s`. Its
Artin–Schreier conjugate is therefore `U + X^s`. After multiplying
the norm by `X` we can replace every occurrence of `X^s` in its
coefficients by `ξ^s` modulo `(X - C ξ)^s`. The resulting quadratic
form has no nontrivial zero, by comparison of leading degrees.
-/

noncomputable section

namespace BinaryTwo.Norm

open Polynomial Finset
open BinaryHermite (U)

variable {K : Type*} [Field K] {s l n : ℕ} {η c ξ : K} {P Q : K[X]}

private def term (s : ℕ) (c : K) (i : ℕ) : K[X] :=
  X^(s+2^i) + C (c^(2^i)) * X^(s-2^i)

section Trace

variable [CharP K 2]

private theorem term_sq (c : K) {i : ℕ} (hi : 2^(i+1) ≤ s) :
    term s c i ^ 2 = X^s * term s c (i+1) := by
  rw [pow_succ] at hi
  rw [term,term,CharTwo.add_sq,mul_pow,← map_pow,← pow_mul,← pow_mul,← pow_mul,
    pow_succ 2 i,mul_add,← pow_add,mul_left_comm (X^s) (C _),← pow_add,
    show (s+2^i)*2 = s+(s+2^i*2) by omega,
    show (s-2^i)*2 = s+(s-2^i*2) by omega]

private theorem telescope (c : K) {k : ℕ} (hs : s = 2^k) :
    (∑ i ∈ range k, term s c i)^2 + X^s * (∑ i ∈ range k, term s c i) =
      X^s * (term s c k + term s c 0) := by
  rw [CharTwo.sum_sq,Finset.mul_sum,← Finset.sum_add_distrib,
    ← CharTwo.sub_eq_add (term s c k),← Finset.sum_range_sub,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [term_sq c ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (mem_range.mp hi)).trans_eq hs.symm),CharTwo.sub_eq_add,mul_add]

omit [CharP K 2] in
private theorem first_term (c : K) (hs : 1 ≤ s) :
    X * term s c 0 = (X^2 + C c) * X^s := by
  rw [term,pow_zero,pow_one,pow_succ,mul_add,mul_left_comm X (C _),
    ← pow_succ',Nat.sub_add_cancel hs]
  ring

/-- The cleared trace equation, allowing arbitrary constant shift `η`. -/
theorem trace_identity (hs : ∃ k : ℕ, s = 2^k) (η c : K) :
    X * (U s η c ^ 2 + X^s * U s η c) =
      (X^2 + C c) * (X^s)^2 +
      X * (C (η^2+η) * (X^s)^2 + (X^s)^3 + C (c^s) * X^s) := by
  obtain ⟨k,hk⟩ := hs
  have hlog : s.log2 = k := by rw [hk,Nat.log2_two_pow]
  have hlast : term s c k = (X^s)^2 + C (c^s) := by
    rw [term,← hk,Nat.sub_self,pow_zero,mul_one,pow_add,pow_two]
  let T := ∑ i ∈ range k, term s c i
  have hU : U s η c = C η * X^s + T := by rw [U,hlog]; rfl
  have hT : T^2 + X^s * T = X^s * (term s c k + term s c 0) := telescope c hk
  have hfirst := first_term c (show 0 < s by rw [hk]; positivity)
  rw [hU,CharTwo.add_sq,map_add,map_pow]
  calc
    _ = X * (C η ^ 2 * (X^s)^2 + C η * (X^s)^2 + (T^2 + X^s * T)) := by ring
    _ = X * (C η ^ 2 * (X^s)^2 + C η * (X^s)^2 + X^s * ((X^s)^2 + C (c^s))) +
        X^s * (X * term s c 0) := by rw [hT,hlast]; ring
    _ = _ := by rw [hfirst]; ring

end Trace

/-- The coefficient of `P²` after replacing `X^s` by the scalar `z`. -/
def quadratic (z a c : K) : K[X] := (X^2 + C c) * C (z^2) + X * C a

/-- Polynomial norm after specializing the high power. -/
def form (z a c : K) (P Q : K[X]) : K[X] :=
  quadratic z a c * P^2 + X * ((Q + C z * P) * Q)

variable {z : K}

theorem quadratic_degree (hz : z ≠ 0) (a c : K) :
    (quadratic z a c).natDegree = 2 := by
  have h : (X^2 + C c).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    rw [natDegree_C,natDegree_X_pow]
    decide
  rw [quadratic,natDegree_add_eq_left_of_natDegree_lt,natDegree_mul_C (pow_ne_zero _ hz),h]
  rw [natDegree_mul_C (pow_ne_zero _ hz),h]
  exact lt_of_le_of_lt (natDegree_mul_C_le _ _) (by rw [natDegree_X]; decide)

/-- The leading term comes either from the quadratic times `P²` or from
`X Q²`. Their degrees have opposite parity. -/
theorem form_degree (hz : z ≠ 0) (a c : K)
    (hP : P.natDegree < l) (hQ : Q.natDegree < l) (hne : P ≠ 0 ∨ Q ≠ 0) :
    0 < (form z a c P Q).natDegree ∧ (form z a c P Q).natDegree ≤ 2*l := by
  by_cases hp : P = 0
  · have hq := hne.resolve_left (not_not.mpr hp)
    rw [form,hp,zero_pow two_ne_zero,mul_zero,zero_add,mul_zero,add_zero,
      natDegree_mul X_ne_zero (mul_ne_zero hq hq),natDegree_X,natDegree_mul hq hq]
    omega
  have hd := quadratic_degree hz a c
  have hl : (quadratic z a c * P^2).natDegree = 2 + 2 * P.natDegree := by
    rw [natDegree_mul (ne_zero_of_natDegree_gt (show 0 < (quadratic z a c).natDegree by omega))
      (pow_ne_zero _ hp),hd,natDegree_pow]
  rcases le_or_gt Q.natDegree P.natDegree with h | h
  · have hr : (X * ((Q + C z * P) * Q)).natDegree ≤ 1 + (P.natDegree + Q.natDegree) := by
      refine natDegree_mul_le.trans (Nat.add_le_add (le_of_eq natDegree_X) ?_)
      refine natDegree_mul_le.trans (Nat.add_le_add ?_ le_rfl)
      exact (natDegree_add_le _ _).trans (max_le h (natDegree_C_mul_le _ _))
    rw [form,natDegree_add_eq_left_of_natDegree_lt (by omega),hl]
    omega
  · have hq := ne_zero_of_natDegree_gt h
    have he : (Q + C z * P).natDegree = Q.natDegree := by
      rw [natDegree_add_eq_left_of_natDegree_lt]
      exact lt_of_le_of_lt (natDegree_C_mul_le _ _) h
    have hu := ne_zero_of_natDegree_gt (h.trans_eq he.symm)
    have hr : (X * ((Q + C z * P) * Q)).natDegree = 1 + (Q.natDegree + Q.natDegree) := by
      rw [natDegree_mul X_ne_zero (mul_ne_zero hu hq),natDegree_X,natDegree_mul hu hq,he]
    rw [form,natDegree_add_eq_right_of_natDegree_lt (by omega),hr]
    omega

/-- The scalar coefficient contributed by the shifted trace equation. -/
def shift (s : ℕ) (η c z : K) : K := (η^2+η) * z^2 + z^3 + c^s * z

private theorem specialize (s : ℕ) (η c z : K) (Y P Q : K[X]) :
    Y - C z ∣
      ((X^2 + C c) * Y^2 + X * (C (η^2+η) * Y^2 + Y^3 + C (c^s) * Y)) * P^2 +
      X * ((Q + Y * P) * Q) - form z (shift s η c z) c P Q := by
  refine ⟨((X^2 + C c) * (Y + C z) +
    X * (C (η^2+η) * (Y + C z) + (Y^2 + Y*C z + C z^2) + C (c^s))) * P^2 +
    X * P * Q, ?_⟩
  simp only [form,quadratic,shift,map_add,map_mul,map_pow]
  ring

variable [CharP K 2]

/-- Exact product with the conjugate, before taking a local congruence. -/
theorem norm_identity (hs : ∃ k : ℕ, s = 2^k) (η c : K) (P Q : K[X]) :
    X * (U s η c * P + Q) * ((U s η c + X^s) * P + Q) =
      ((X^2 + C c) * (X^s)^2 +
        X * (C (η^2+η) * (X^s)^2 + (X^s)^3 + C (c^s) * X^s)) * P^2 +
      X * ((Q + X^s * P) * Q) := by
  rw [← trace_identity hs η c,add_mul,add_right_comm (U s η c * P) (X^s * P),
    mul_assoc,mul_add (U s η c * P + Q),← pow_two,CharTwo.add_sq]
  ring

/-- At precision `s` the norm is a polynomial of low degree in `X`. -/
theorem norm_mod (hs : ∃ k : ℕ, s = 2^k) (η c ξ : K) (P Q : K[X]) :
    (X - C ξ)^s ∣ X * (U s η c * P + Q) * ((U s η c + X^s) * P + Q) -
      form (ξ^s) (shift s η c (ξ^s)) c P Q := by
  have he : (X - C ξ)^s = X^s - C (ξ^s) := by
    obtain ⟨k,rfl⟩ := hs
    rw [sub_pow_char_pow,map_pow]
  rw [he,norm_identity hs]
  exact specialize s η c (ξ^s) (X^s) P Q

/-- A nontrivial low-degree combination of `U` and `1` cannot vanish
to order more than `2*l` within the available precision `s`. -/
theorem bound (hs : ∃ k : ℕ, s = 2^k) (hξ : ξ ≠ 0)
    (hP : P.natDegree < l) (hQ : Q.natDegree < l) (hne : P ≠ 0 ∨ Q ≠ 0)
    (hn : n ≤ s) (hdiv : (X-C ξ)^n ∣ U s η c * P + Q) : n ≤ 2*l := by
  have hd := (pow_dvd_pow _ hn).trans (norm_mod hs η c ξ P Q)
  have hform := (dvd_sub_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv X) _)).mp hd
  obtain ⟨hpos,hle⟩ := form_degree (pow_ne_zero s hξ) (shift s η c (ξ^s)) c hP hQ hne
  have hb := (natDegree_le_of_dvd hform (ne_zero_of_natDegree_gt hpos)).trans hle
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using hb

end BinaryTwo.Norm
