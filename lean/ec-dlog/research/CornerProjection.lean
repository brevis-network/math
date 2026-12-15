import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.FieldTheory.Finite.Basic

/-!
The finite-field projection of the corner coefficients in a multiaffine
polynomial.  The coefficient indices are actual finitely supported
exponents. The application to principal minors uses a separate geometric
identification of the zero coefficients.
-/
namespace ECIdentity.CornerProjection

open MvPolynomial
noncomputable section

variable {ι R : Type*}

def corner (s : Finset ι) (m : ℕ) : ι →₀ ℕ :=
  Finsupp.indicator s fun _ _ => m

theorem corner_apply [DecidableEq ι] (s : Finset ι) (m : ℕ) (i : ι) :
    corner s m i = if i ∈ s then m else 0 := by
  simp [corner, Finsupp.indicator_apply]

theorem corner_zero (s : Finset ι) : corner s 0 = 0 := by
  classical
  ext i
  simp [corner_apply]

theorem corner_succ (s : Finset ι) (m : ℕ) :
    corner s (m+1) = corner s m + corner s 1 := by
  classical
  ext i
  simp only [Finsupp.add_apply, corner_apply]
  split <;> omega

theorem corner_forced {s t : Finset ι} {m : ℕ}
    (le : corner t 1 ≤ corner s (m+1))
    (tail : ∀ i, (corner s (m+1) - corner t 1) i ≤ m) : t = s := by
  classical
  ext i
  specialize tail i
  have h := Finsupp.le_def.mp le i
  simp only [Finsupp.tsub_apply, corner_apply] at tail h
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht] at *

variable [CommSemiring R] [Fintype ι] [DecidableEq ι]

def multi (c : Finset ι → R) : MvPolynomial ι R :=
  ∑ s : Finset ι, monomial (corner s 1) (c s)

theorem support_step (v : Finset ι → R) (f : MvPolynomial ι R) (m : ℕ)
    (b : ∀ e, coeff e f ≠ 0 → ∀ i, e i ≤ m) (e : ι →₀ ℕ)
    (ne : coeff e (multi v * f) ≠ 0) (i : ι) : e i ≤ m+1 := by
  rw [multi, Finset.sum_mul, coeff_sum] at ne
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  rw [coeff_monomial_mul'] at hs
  split_ifs at hs with _hle
  · have hn : coeff (e - corner s 1) f ≠ 0 := by
      intro he
      rw [he, mul_zero] at hs
      contradiction
    have hb := b _ hn i
    simp only [Finsupp.tsub_apply, corner_apply] at hb
    split at hb <;> omega
  · contradiction

theorem support_pow (c : Finset ι → R) (m : ℕ) (e : ι →₀ ℕ)
    (ne : coeff e (multi c ^ m) ≠ 0) (i : ι) : e i ≤ m := by
  induction m generalizing e i with
  | zero =>
    rw [pow_zero, coeff_one] at ne
    split_ifs at ne with h
    · subst e
      simp
    · contradiction
  | succ m ih =>
    rw [pow_succ'] at ne
    exact support_step c _ m ih e ne i

omit [DecidableEq ι] in
theorem step (v : Finset ι → R) (f : MvPolynomial ι R) (m : ℕ)
    (b : ∀ e, coeff e f ≠ 0 → ∀ i, e i ≤ m) (s : Finset ι) :
    coeff (corner s (m+1)) (multi v * f) =
      v s * coeff (corner s m) f := by
  rw [multi, Finset.sum_mul, coeff_sum, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · rw [corner_succ, add_comm (corner s m), coeff_monomial_mul]
  · intro t _ hne
    rw [coeff_monomial_mul']
    split_ifs with hle
    · have hz : coeff (corner s (m+1) - corner t 1) f = 0 := by
        by_contra h
        exact hne (corner_forced hle (b _ h))
      rw [hz, mul_zero]
    · rfl

theorem power_corner (c : Finset ι → R) (m : ℕ) (s : Finset ι) :
    coeff (corner s m) (multi c ^ m) = c s ^ m := by
  induction m with
  | zero => simp [corner_zero]
  | succ m ih =>
    rw [pow_succ', step c _ m (support_pow c m), ih, pow_succ']

theorem mixed_corner (v c : Finset ι → R) (m : ℕ) (s : Finset ι) :
    coeff (corner s (m+1)) (multi v * multi c ^ m) = v s * c s ^ m := by
  rw [step v _ m (support_pow c m), power_corner]


theorem coeff_multi (v : Finset ι → R) (s : Finset ι) :
    coeff (corner s 1) (multi v) = v s := by
  simpa using mixed_corner v v 0 s

theorem binary_support (v : Finset ι → R) (e : ι →₀ ℕ)
    (ne : coeff e (multi v) ≠ 0) : ∀ i, e i ≤ 1 := by
  exact support_pow v 1 e (by simpa)

theorem as_corner (e : ι →₀ ℕ) (h : ∀ i, e i ≤ 1) :
    ∃ s : Finset ι, e = corner s 1 := by
  refine ⟨Finset.univ.filter (fun i => e i = 1), ?_⟩
  ext i
  specialize h i
  simp only [corner_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  split <;> omega

omit [Fintype ι] in
theorem smul_corner (s : Finset ι) (j : ℕ) : j • corner s 1 = corner s j := by
  ext i
  simp only [Finsupp.nsmul_apply, corner_apply, smul_eq_mul]
  split <;> simp

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

def projected (c v : Finset ι → k) (s : Finset ι) : k :=
  coeff (corner s (Fintype.card k)) (multi v * multi c ^ (Fintype.card k - 1))

/-- All coefficients after retaining the q-divisible exponent vectors. -/
theorem full_projection (c v : Finset ι → k) (e : ι →₀ ℕ) :
    coeff e (multi (projected c v)) =
      coeff (Fintype.card k • e) (multi v * multi c ^ (Fintype.card k - 1)) := by
  by_cases h : ∀ i, e i ≤ 1
  · obtain ⟨s, rfl⟩ := as_corner e h
    rw [smul_corner, coeff_multi]
    rfl
  · have hl : coeff e (multi (projected c v)) = 0 := by
      by_contra hn
      exact h (binary_support _ _ hn)
    rw [hl]
    symm
    by_contra hn
    have he := support_step v _ _ (support_pow c (Fintype.card k - 1)) _ hn
    have hq : 1 < Fintype.card k := Fintype.one_lt_card
    apply h
    intro i
    specialize he i
    rw [Finsupp.nsmul_apply, smul_eq_mul, Nat.sub_add_cancel (by omega)] at he
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card k by omega)
    simpa using he

theorem projected_eq (c v : Finset ι → k) (s : Finset ι) :
    projected c v s = if c s = 0 then 0 else v s := by
  have h : 1 < Fintype.card k := Fintype.one_lt_card
  rw [projected, show corner s (Fintype.card k) = corner s (Fintype.card k - 1 + 1)
      from congrArg (corner s) (by omega), mixed_corner]
  split_ifs with hz
  · rw [hz, zero_pow (by omega), mul_zero]
  · rw [FiniteField.pow_card_sub_one_eq_one _ hz, mul_one]

theorem projected_twice (c v : Finset ι → k) :
    projected c (projected c v) = projected c v := by
  funext s
  simp only [projected_eq]
  split <;> rfl

theorem projected_kernel (c v : Finset ι → k) :
    projected c v = 0 ↔ ∀ s, c s ≠ 0 → v s = 0 := by
  constructor
  · intro h s hs
    simpa only [projected_eq, hs, if_false, Pi.zero_apply] using congrFun h s
  · intro h
    funext s
    rw [projected_eq, Pi.zero_apply]
    split_ifs with hs
    · rfl
    · exact h _ hs

theorem one_missing_corner (c : Finset ι → k) (t : Finset ι)
    (only : ∀ s, c s = 0 ↔ s = t) :
    multi (fun _ => (1 : k)) - multi (projected c (fun _ => 1)) =
      monomial (corner t 1) 1 := by
  rw [multi, multi, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  · simp [projected_eq, only]
  · intro s _ hne
    simp [projected_eq, only, hne]

/-- The last strict inequality after removal of the inseparable part in
the local-product criterion. Here pPow is the removed power of p. -/
theorem jet_contradiction (d b pPow order support : ℕ)
    (hp : 0 < pPow) (hd : b + pPow ≤ d)
    (hs : support * pPow ≤ 2*(d-b))
    (hzero : 3*d+1-b ≤ (order+1)*pPow)
    (hpole : order ≤ support) : False := by
  have hu := Nat.mul_le_mul_right pPow hpole
  rw [Nat.add_mul, one_mul] at hzero
  omega

#print axioms corner_apply
#print axioms corner_zero
#print axioms corner_succ
#print axioms corner_forced
#print axioms support_step
#print axioms support_pow
#print axioms step
#print axioms power_corner
#print axioms mixed_corner
#print axioms coeff_multi
#print axioms binary_support
#print axioms as_corner
#print axioms smul_corner
#print axioms full_projection
#print axioms projected_eq
#print axioms projected_twice
#print axioms projected_kernel
#print axioms one_missing_corner
#print axioms jet_contradiction

end
end ECIdentity.CornerProjection
