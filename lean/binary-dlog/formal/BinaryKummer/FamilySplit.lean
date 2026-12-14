import BinaryKummer.FamilyOrbit
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp

/-!
# The linear factors needed for the family

The polynomial `X^j - z`, for `z^(q+1) = 1`, divides `X^(q²) - X`.
Thus testing all elements of a field of size `q²` supplies the full
factorization, including the case `z = 1`.
-/

open Polynomial Finset

namespace BinaryKummer.Family

variable {a s q b j : ℕ} {L K : Type*} [Field L] [Field K]

/-- A list of roots found by direct testing in the coefficient field. -/
def rootsAt [Fintype L] [DecidableEq L] (j : ℕ) (z : L) : Finset L :=
  univ.filter fun w => w^j = z

theorem linear_dvd (p : Parameters a s q b j) {z : L} (hz : z^(q+1) = 1) :
    (X^j - C z) ∣ (X^(q^2) - X : L[X]) := by
  have h : j*((q+1)*b) + 1 = q^2 := by
    calc
      _ = b*j*(q+1) + 1 := by ring
      _ = (q-1)*(q+1)+1 := by rw [p.hj]
      _ = q^2 := by
        have hq := p.hq3
        have hrw : q = (q-1)+1 := by omega
        conv_rhs => rw [hrw]
        nth_rw 2 [hrw]
        ring
  have hdiv := sub_dvd_pow_sub_pow (X^j : L[X]) (C z) ((q+1)*b)
  rw [← pow_mul, ← map_pow, pow_mul z, hz, one_pow, map_one] at hdiv
  rw [← h, pow_succ]
  have ht := dvd_mul_of_dvd_left hdiv X
  rwa [sub_mul,one_mul] at ht

variable [Fintype L] [DecidableEq L]

theorem linear_factorization (p : Parameters a s q b j)
    (hc : Fintype.card L = q^2) {z : L} (hz : z^(q+1) = 1) :
    (X^j - C z) = ∏ w ∈ rootsAt j z, (X-C w) := by
  let P : L[X] := X^j - C z
  have hdiv : P ∣ (X^(Fintype.card L) - X) := hc.symm ▸ linear_dvd p hz
  have hne := FiniteField.X_pow_card_sub_X_ne_zero L (Fintype.one_lt_card (α := L))
  have hs : Splits (X^(Fintype.card L) - X : L[X]) := by
    rw [← Nat.card_eq_fintype_card]
    exact splits_X_pow_nat_card_sub_X
  have hle : P.roots ≤ (univ : Finset L).val := by
    rw [← FiniteField.roots_X_pow_card_sub_X]
    exact roots.le_of_dvd hne hdiv
  have hn : P.roots.Nodup := Multiset.nodup_of_le hle (Finset.nodup _)
  have hroots : rootsAt j z = P.roots.toFinset := by
    ext w
    have hp : P ≠ 0 := X_pow_sub_C_ne_zero p.hpos z
    simp only [rootsAt, mem_filter, mem_univ, true_and, Multiset.mem_toFinset, mem_roots hp,
      IsRoot, P, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  have hval : (rootsAt j z).val = P.roots := by
    rw [hroots,Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
  rw [Finset.prod_eq_multiset_prod, hval]
  exact (hs.of_dvd hne hdiv).eq_prod_roots_of_monic (monic_X_pow_sub_C z p.hpos.ne')

theorem rootsAt_count (p : Parameters a s q b j) (hc : Fintype.card L = q^2)
    {z : L} (hz : z^(q+1) = 1) : (rootsAt j z).card = j := by
  have he := congrArg Polynomial.natDegree (linear_factorization p hc hz)
  rw [natDegree_X_pow_sub_C, natDegree_prod _ _ (by
    intro w _
    exact X_sub_C_ne_zero w)] at he
  simpa using he.symm

theorem linear_prod [CharP K 2] (p : Parameters a s q b j) (f : L →+* K)
    (hc : Fintype.card L = q^2) (θ : K) {z : L} (hz : z^(q+1) = 1) :
    θ^j + f z = ∏ w ∈ rootsAt j z, (θ + f w) := by
  have ht := congrArg (eval₂RingHom f θ) (linear_factorization p hc hz)
  have hx : eval₂RingHom f θ X = θ := eval₂_X _ _
  have hC (c : L) : eval₂RingHom f θ (C c) = f c := eval₂_C _ _
  simpa only [map_sub, map_pow, map_prod, hx, hC, CharTwo.sub_eq_add] using ht

/-- Aggregate a supplied linear logarithm table over the computed roots. -/
def rootSum (j : ℕ) (logs : L → ℕ) (z : L) : ℕ :=
  ∑ w ∈ rootsAt j z, logs w

theorem rootSum_correct [CharP K 2] (p : Parameters a s q b j) (f : L →+* K)
    (hc : Fintype.card L = q^2) {θ G : K} {logs : L → ℕ}
    (hl : ∀ w, G ^ logs w = θ + f w)
    {z : L} (hz : z^(q+1) = 1) :
    G ^ rootSum j logs z = θ^j + f z := by
  rw [rootSum, ← prod_pow_eq_pow_sum, linear_prod p f hc θ hz]
  exact Finset.prod_congr rfl (fun w _ => hl w)

section Ratio

omit [Fintype L] [DecidableEq L] in
theorem ratio_denom [CharP L 2] {ω y : L} (hw : ω^(q^2) = ω) (hm : ω^q ≠ ω)
    (hy : y^q = y) : y + ω^q ≠ 0 := by
  intro he
  have h := CharTwo.add_eq_zero.mp he
  rw [h,← pow_mul, ← sq,hw] at hy
  exact hm hy.symm

/-- A point of norm one parametrized by an element fixed under `x ↦ x^q`. -/
def ratio (q : ℕ) (ω y : L) : L := (y + ω)/(y + ω^q)

omit [Fintype L] [DecidableEq L] in
theorem ratio_norm [CharP L 2] (p : Parameters a s q b j)
    {ω y : L} (hw : ω^(q^2) = ω) (hm : ω^q ≠ ω)
    (hy : y^q = y) : (ratio q ω y)^(q+1) = 1 := by
  have hd := ratio_denom hw hm hy
  have hn : y+ω ≠ 0 := by
    intro he
    rw [CharTwo.add_eq_zero.mp he] at hy
    exact hm hy
  have hpow (x z : L) : (x+z)^q = x^q+z^q := by
    rw [p.hqpow,add_pow_char_pow]
  unfold ratio
  rw [pow_succ, div_pow, hpow, hpow, hy, ← pow_mul, ← sq, hw, div_mul_div_cancel₀ hn,
    div_self hd]

omit [Fintype L] [DecidableEq L] in
theorem beta_shift [CharP K 2] [CharP L 2] (p : Parameters a s q b j) (f : L →+* K)
    {θ : K} {ω y : L} (t : Pair q θ (f ω)) (hw : ω^(q^2) = ω)
    (hm : ω^q ≠ ω) (hy : y^q = y) :
    beta q j θ (f ω) + f y =
      f (y + ω^q) * (θ^j + f (ratio q ω y)) / (θ^j + 1) := by
  have hden := (map_ne_zero f).mpr (ratio_denom hw hm hy)
  rw [map_add,map_pow] at hden
  have hd := t.denominator p
  rw [beta,frac,ratio,map_div₀,map_add,map_add,map_pow,add_comm (θ^j) 1]
  field_simp
  ring

end Ratio

end BinaryKummer.Family
