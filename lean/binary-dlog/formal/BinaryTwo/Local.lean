import BinaryTwo.Basic
import BinaryTwo.Norm
import BinaryHermite.Local

/-!
# Local multiplicities for the two-polynomial method

At a point ξ, remove the largest common power of (X − ξ)^s from
the two sparse components. In Taylor coordinates this drops whole
blocks of s coefficients. The first remaining block of each component
is supported in [0,l), and at least one of these blocks is nonzero.
The Artin–Schreier norm of the resulting pair bounds the residue of
the multiplicity by twice the width of this interval.
-/

namespace BinaryTwo.Local

open Polynomial
open BinaryHermite (W U)
open BinaryHermite.Local (sparse_taylor local_pow_iff)

variable {K : Type*} [Field K] {d s l m : ℕ} {H A B A' : K[X]}

/-- A common block divides the combination, so its order bounds the
number of common blocks even when one component is zero. -/
private theorem remove_blocks (ξ : K) (hs : 0 < s) (hn : H*A+B ≠ 0) :
    ∃ (m : ℕ) (A' B' : K[X]),
      A = (X-C ξ)^(s*m) * A' ∧ B = (X-C ξ)^(s*m) * B' ∧
      ¬ ((X-C ξ)^s ∣ A' ∧ (X-C ξ)^s ∣ B') := by
  classical
  let D (m : ℕ) := (X-C ξ)^(s*m) ∣ A ∧ (X-C ξ)^(s*m) ∣ B
  have limit (m : ℕ) (hm : D m) : m ≤ (H*A+B).rootMultiplicity ξ :=
    (Nat.le_mul_of_pos_left m hs).trans ((le_rootMultiplicity_iff hn).mpr
      (dvd_add (dvd_mul_of_dvd_right hm.1 H) hm.2))
  let m := Nat.findGreatest D ((H*A+B).rootMultiplicity ξ)
  have hm : D m := Nat.findGreatest_spec (Nat.zero_le _) (by simp [D])
  have hmax : ¬ D (m+1) := fun h =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self m) (limit _ h) h
  obtain ⟨⟨A',hA⟩,⟨B',hB⟩⟩ := hm
  refine ⟨m,A',B',hA,hB,?_⟩
  rintro ⟨⟨P,hP⟩,⟨Q,hQ⟩⟩
  apply hmax
  unfold D
  rw [Nat.mul_succ,pow_add,hA,hB,hP,hQ,← mul_assoc,← mul_assoc]
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

variable [CharP K 2]

/-- The leading Taylor coefficient of the remainder is also a
coefficient of the original polynomial at the same residue modulo s. -/
private theorem first_block (ξ : K) (hs : ∃ k : ℕ, s = 2^k) (hl : 0 < l)
    (hA : W s l A) (he : A = (X-C ξ)^(s*m) * A') :
    ∃ P : K[X], P.natDegree < l ∧ (X-C ξ)^s ∣ A'-P := by
  obtain ⟨k,hk⟩ := hs
  let F := (X-C ξ)^s
  let P := A' %ₘ F
  have hdiv : (X-C ξ)^s ∣ A'-P := by
    refine ⟨A' /ₘ F,?_⟩
    unfold P
    rw [modByMonic_eq_sub_mul_div,sub_sub_cancel]
  refine ⟨P,?_,hdiv⟩
  by_cases hp : P = 0
  · rwa [hp,natDegree_zero]
  have hF : F.natDegree = s := by rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  have hF1 : F ≠ 1 := by
    intro hf
    rw [hf,natDegree_one,hk] at hF
    exact (pow_ne_zero k (by decide : (2:ℕ) ≠ 0)) hF.symm
  have hdeg : P.natDegree < s :=
    (natDegree_modByMonic_lt A' ((monic_X_sub_C ξ).pow s) hF1).trans_eq hF
  have hc := (local_pow_iff ξ _ _).mp hdiv _ hdeg
  rw [map_sub,coeff_sub,coeff_taylor_natDegree,sub_eq_zero] at hc
  have hne : (taylor ξ A).coeff (P.natDegree+s*m) ≠ 0 := by
    rw [he,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right,
      coeff_X_pow_mul,hc]
    exact leadingCoeff_ne_zero.mpr hp
  have h := sparse_taylor ξ hk hA _ hne
  rwa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hdeg] at h

/-- Remove complete common blocks without changing the residue of the
order. Reducing the quotients to their first blocks preserves divisibility
to the precision of that residue. -/
theorem reduce (ξ : K) (hs : ∃ k : ℕ, s = 2^k) (hl : 0 < l)
    (hA : W s l A) (hB : W s l B) (hn : H*A+B ≠ 0) :
    ∃ P Q : K[X], P.natDegree < l ∧ Q.natDegree < l ∧ (P ≠ 0 ∨ Q ≠ 0) ∧
      (X-C ξ)^((H*A+B).rootMultiplicity ξ % s) ∣ H*P+Q := by
  have hs0 : 0 < s := by obtain ⟨k,rfl⟩ := hs; positivity
  obtain ⟨m,A',B',ha,hb,hmax⟩ := remove_blocks ξ hs0 hn
  obtain ⟨P,hP,hPA⟩ := first_block ξ hs hl hA ha
  obtain ⟨Q,hQ,hQB⟩ := first_block ξ hs hl hB hb
  refine ⟨P,Q,hP,hQ,?_,?_⟩
  · by_contra! h
    rw [h.1,sub_zero] at hPA
    rw [h.2,sub_zero] at hQB
    exact hmax ⟨hPA,hQB⟩
  have he : H*A+B = (H*A'+B') * (X-C ξ)^(s*m) := by rw [ha,hb]; ring
  have hn' : H*A'+B' ≠ 0 := by
    intro hz
    apply hn
    rw [he,hz,zero_mul]
  rw [he,rootMultiplicity_mul_X_sub_C_pow hn',Nat.add_mul_mod_self_left]
  let n := (H*A'+B').rootMultiplicity ξ
  have h₁ : (X-C ξ)^(n%s) ∣ H*A'+B' :=
    (le_rootMultiplicity_iff hn').mp (Nat.mod_le n s)
  have h₂ : (X-C ξ)^(n%s) ∣ H*(A'-P)+(B'-Q) :=
    (pow_dvd_pow _ (Nat.mod_lt n hs0).le).trans
      (dvd_add (dvd_mul_of_dvd_right hPA H) hQB)
  rw [show H*P+Q = H*A'+B'-(H*(A'-P)+(B'-Q)) by ring]
  exact dvd_sub h₁ h₂

/-- The residue is at most twice the width of the allowed interval. -/
theorem bound_of_width (hs : ∃ k : ℕ, s = 2^k) (hl : 0 < l)
    {η c ξ : K} (hξ : ξ ≠ 0) (hA : W s l A) (hB : W s l B)
    (hn : U s η c * A + B ≠ 0) :
    (U s η c * A + B).rootMultiplicity ξ % s ≤ 2*l := by
  obtain ⟨P,Q,hP,hQ,hne,hdiv⟩ := reduce ξ hs hl hA hB hn
  have hs0 : 0 < s := by obtain ⟨k,rfl⟩ := hs; positivity
  exact Norm.bound hs hξ hP hQ hne (Nat.mod_lt _ hs0).le hdiv

/-- The local estimate for the two-polynomial interpolation window. -/
theorem bound (p : Size d s) (η c : K) (A B Z : K[X])
    (hA : W s (2*d+2) A) (hB : W s (2*d+2) B)
    (he : Z = U s η c * A + B) (hn : Z ≠ 0) (ξ : K) (hξ : ξ ≠ 0) :
    Z.rootMultiplicity ξ % s ≤ 4*d+4 := by
  subst Z
  have h := bound_of_width p.spow (by omega) hξ hA hB hn
  omega

end BinaryTwo.Local
