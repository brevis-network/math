import BinaryHermite.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Local multiplicities in the sparse Hermite argument

All calculations take place in the polynomial ring. Taylor translation
preserves the restriction on exponents, by Lucas's theorem. Root orders
therefore avoid the same residue classes. This turns a moderate order
bound on each numerator into divisibility by a full power of the local
linear factor after removing the common determinant.
-/

namespace BinaryHermite

open Polynomial

namespace Local

variable {K : Type*} [Field K] {P D : K[X]} {Q h k n m : ℕ}

/-- If the low k bits of the lower index are larger, some bit goes
against the binomial parity condition. -/
theorem choose_even (k : ℕ) (hnm : n % 2^k < m % 2^k) : 2 ∣ n.choose m := by
  induction k generalizing n m with
  | zero => rw [pow_zero,Nat.mod_one,Nat.mod_one] at hnm; omega
  | succ k ih =>
    rw [pow_succ'] at hnm
    apply Nat.modEq_zero_iff_dvd.mp
    refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
    apply Nat.modEq_zero_iff_dvd.mpr
    by_cases h : n % 2 < m % 2
    · rw [Nat.choose_eq_zero_of_lt h,zero_mul]
      exact dvd_zero _
    apply dvd_mul_of_dvd_right
    apply ih
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self]
    have hn : n % (2*2^k) % 2 = n % 2 := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
    have hm : m % (2*2^k) % 2 = m % 2 := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
    omega

/-- Divisibility by the local parameter is a Taylor coefficient condition. -/
theorem local_pow_iff (ξ : K) (P : K[X]) (n : ℕ) :
    (X-C ξ)^n ∣ P ↔ ∀ i < n, (taylor ξ P).coeff i = 0 := by
  rw [← X_pow_dvd_iff]
  constructor
  · rintro ⟨A,rfl⟩
    rw [taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]
    exact dvd_mul_right _ _
  · rintro ⟨A,hA⟩
    have he := congrArg (taylor (-ξ)) hA
    rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X,
      map_neg,← sub_eq_add_neg] at he
    exact ⟨_,he⟩

/-- Taking a Hasse derivative of order k loses at most k factors of a
local parameter, including when the derivative vanishes identically. -/
theorem hasse_drop (ξ : K) (k : ℕ) (hP : (X-C ξ)^n ∣ P) :
    (X-C ξ)^(n-k) ∣ hasseDeriv k P := by
  rw [local_pow_iff] at hP ⊢
  intro i hi
  have he := hP (i+k) (by omega)
  rw [taylor_coeff] at he ⊢
  rw [← LinearMap.comp_apply,hasseDeriv_comp,LinearMap.smul_apply,eval_smul,he,smul_zero]

/-- Multiplicities are additive in a power of a nonzero polynomial. -/
theorem order_pow (ξ : K) (hD : D ≠ 0) (m : ℕ) :
    rootMultiplicity ξ (D^m) = m * rootMultiplicity ξ D := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hD) hD),ih,Nat.succ_mul]

theorem order_le (ξ : K) (hD : D ≠ 0) : rootMultiplicity ξ D ≤ D.natDegree := by
  have h := natDegree_le_of_dvd (pow_rootMultiplicity_dvd D ξ) hD
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using h

/-- The first allowed residue above l+h is at least Q+l. -/
theorem jump {l : ℕ} (hQ : 0 < Q) (hn : l+h ≤ n) (hm : (n + (Q-1)*l) % Q < h) :
    Q+l ≤ n := by
  by_contra! hc
  have he : n + (Q-1)*l = n-l + l*Q := by
    rw [Nat.sub_mul,one_mul,mul_comm Q l]
    have : l ≤ l*Q := Nat.le_mul_of_pos_right l hQ
    omega
  rw [he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)] at hm
  omega

variable [CharP K 2]

/-- Taylor translation preserves the low exponent bound. -/
theorem sparse_taylor (ξ : K) (hQ : Q=2^k)
    (hP : W Q h P) :
    ∀ n, (taylor ξ P).coeff n ≠ 0 → n%Q<h := by
  intro i hi
  by_contra! hn
  apply hi
  have hz : hasseDeriv i P = 0 := by
    ext j
    rw [hasseDeriv_coeff,coeff_zero]
    by_cases hj : P.coeff (j+i) = 0
    · rw [hj,mul_zero]
    have h := (hP _ hj).trans_le hn
    rw [hQ] at h
    rw [(CharP.cast_eq_zero_iff K 2 _).mpr (choose_even k h),zero_mul]
  rw [taylor_coeff,hz,eval_zero]

theorem sparse_order (ξ : K) (hQ : Q=2^k)
    (hP : W Q h P) (hp : P ≠ 0) :
    rootMultiplicity ξ P % Q < h := by
  rw [rootMultiplicity_eq_natTrailingDegree,← taylor_apply]
  apply sparse_taylor ξ hQ hP
  exact trailingCoeff_nonzero_iff_nonzero.mpr (by rwa [taylor_apply,Ne,comp_X_add_C_eq_zero_iff])


end Local

variable {K : Type*} [Field K] {P : K[X]} {Q h n : ℕ}

theorem W.root_mod [CharP K 2] (hP : W Q h P) (ξ : K) (hQ : ∃ k, Q=2^k) (hp : P ≠ 0) :
    rootMultiplicity ξ P % Q < h := by
  obtain ⟨k,hk⟩ := hQ
  exact Local.sparse_order ξ hk hP hp

namespace Local

theorem delta_degree (hh : 0 < h) (c : K) : (Δ h c).natDegree = 8*h := by
  have hl : (X^(8*h) + X^(6*h) : K[X]).natDegree = 8*h := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow,natDegree_X_pow]
    omega
  rw [Δ,natDegree_add_eq_left_of_natDegree_lt,hl]
  rw [hl,natDegree_C]
  omega

theorem delta_nonzero (hh : 0 < h) (c : K) : Δ h c ≠ 0 := by
  intro he
  have hd := delta_degree hh c
  rw [he,natDegree_zero] at hd
  omega

/-- The operator involves only Hasse derivatives of orders at most 4h. -/
theorem E_drop (ξ : K) (h : ℕ) (hp : (X-C ξ)^n ∣ P) :
    (X-C ξ)^(n-4*h) ∣ E h P := by
  unfold E
  apply dvd_mul_of_dvd_right
  apply dvd_add
  · exact dvd_mul_of_dvd_right (hasse_drop ξ (4*h) hp) _
  · apply dvd_mul_of_dvd_right
    exact (pow_dvd_pow _ (by omega : n-4*h ≤ n-2*h)).trans (hasse_drop ξ (2*h) hp)

variable {J Z : K[X]} {ξ η c : K}

theorem M₂_drop (Z : K[X]) (hJ : (X-C ξ)^(13*h) ∣ J) :
    (X-C ξ)^(9*h) ∣ M₂ h J Z := by
  rw [M₂,show 9*h=13*h-4*h by omega]
  exact E_drop ξ h (dvd_mul_of_dvd_left hJ Z)

theorem M₁_drop (Q : ℕ) (η c : K) (Z : K[X]) (hJ : (X-C ξ)^(13*h) ∣ J) :
    (X-C ξ)^(9*h) ∣ M₁ Q h η c J Z := by
  unfold M₁
  apply dvd_sub
  · apply dvd_mul_of_dvd_right
    exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : 9*h ≤ 13*h)).trans hJ) _
  · exact dvd_mul_of_dvd_right (M₂_drop Z hJ) _

/-- For l the order of Δ, a numerator of order at least 9h has order
at least l+h. Its product with Δ^(Q-1) has order at least lQ+h.
The sparse residue condition forces order at least (l+1)Q. -/
theorem upgrade [CharP K 2] (hQ : ∃ k, Q = 2^k) (hh : 0 < h)
    (hP : (X-C ξ)^(9*h) ∣ P) (hw : W Q h (P * Δ h c ^ (Q-1))) :
    (X-C ξ)^(Q+rootMultiplicity ξ (Δ h c)) ∣ P := by
  by_cases hp : P=0
  · rw [hp]
    exact dvd_zero _
  have hD := delta_nonzero hh c
  have hl := order_le ξ hD
  rw [delta_degree hh] at hl
  have hn := (le_rootMultiplicity_iff hp).mpr hP
  have hne := mul_ne_zero hp (pow_ne_zero (Q-1) hD)
  have hm := hw.root_mod ξ hQ hne
  rw [rootMultiplicity_mul hne,order_pow ξ hD] at hm
  obtain ⟨k,hk⟩ := hQ
  exact (le_rootMultiplicity_iff hp).mp (jump (by rw [hk]; positivity) (by omega) hm)

/-- Cancel the factor Δ by subtracting its exact order. The additional
monomial contributes order zero because the chosen root is nonzero. -/
theorem cancel_delta (hξ : ξ ≠ 0) (hh : 0 < h)
    (hP : (X-C ξ)^(Q+rootMultiplicity ξ (Δ h c)) ∣ X^Q * Δ h c * P) :
    (X-C ξ)^Q ∣ P := by
  by_cases hp : P=0
  · rw [hp]
    exact dvd_zero _
  have hx : rootMultiplicity ξ (X^Q) = 0 :=
    rootMultiplicity_eq_zero (by rw [IsRoot.def,eval_pow,eval_X]; exact pow_ne_zero _ hξ)
  have hu := mul_ne_zero (pow_ne_zero Q (X_ne_zero (R:=K))) (delta_nonzero hh c)
  have he := (le_rootMultiplicity_iff (mul_ne_zero hu hp)).mpr hP
  rw [rootMultiplicity_mul (mul_ne_zero hu hp),rootMultiplicity_mul hu,hx] at he
  exact (le_rootMultiplicity_iff hp).mp (by omega)

/-- Local divisibility from the two isolated equations. Only polynomial
operations are used, including at roots of the determinant. -/
theorem local_dvd [CharP K 2] {d r : ℕ} (p : Size d r Q h)
    (hξ : ξ ≠ 0) (hJ : (X-C ξ)^(13*h) ∣ J)
    (h₁ : W Q h (M₁ Q h η c J Z * Δ h c ^ (Q-1)))
    (h₂ : W Q h (M₂ h J Z * Δ h c ^ (Q-1))) :
    (X-C ξ)^Q ∣ J * Z := by
  have hh : 0 < h := by have := p.low; omega
  have hM₁ := upgrade p.Qpow hh (M₁_drop Q η c Z hJ) h₁
  have hM₂ := upgrade p.Qpow hh (M₂_drop Z hJ) h₂
  have he := dvd_add hM₁ (dvd_mul_of_dvd_right hM₂ (U Q η c))
  rw [M₁,sub_add_cancel] at he
  exact cancel_delta hξ hh he

end Local
end BinaryHermite
