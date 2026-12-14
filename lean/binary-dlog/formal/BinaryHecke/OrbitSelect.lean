import BinaryHecke.Orbit
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Existence of the translation parameter on the affine line

The search is over the field with s⁴ elements only. Its trace polynomial
has degree s⁴/2. Adding the s² excluded roots still leaves a strict
degree bound.
-/

namespace BinaryHecke.Orbit

open Polynomial Finset

variable {K : Type*} [Field K] {k s d : ℕ} {A : K}

private noncomputable def tracePoly (m : ℕ) : K[X] :=
  ∑ i ∈ Finset.range m, X ^ (2^i)

private theorem tracePoly_nz {m : ℕ} (hm : 0 < m) (b : K) :
    tracePoly m + C b ≠ 0 := by
  intro h
  have hc := congrArg (fun p : K[X] => p.coeff 1) h
  dsimp only [tracePoly] at hc
  rw [coeff_add,coeff_C,if_neg (by decide), add_zero, coeff_zero, finsetSum_coeff,
    sum_eq_single_of_mem 0 (mem_range.mpr hm)] at hc
  · simp at hc
  · intro i _ hi
    rw [coeff_X_pow]
    exact if_neg (Nat.one_lt_pow hi (by decide)).ne

private theorem tracePoly_deg (m : ℕ) (b : K) :
    (tracePoly m + C b).natDegree ≤ 2^(m-1) := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i hi
  rw [natDegree_X_pow]
  have := mem_range.mp hi
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem tracePoly_eval (m : ℕ) (x : K) :
    (tracePoly m).eval x = tr m x := by
  simp [tracePoly,tr,eval_finsetSum]

variable [CharP K 2]

/-- An auxiliary subfield of size s⁴ contains an admissible shift c.
The conclusion includes nonmembership in the field of size s². -/
theorem choose_shift {J : Type*} [Field J] [Fintype J] (ι : J →+* K)
    (hs : s=2^k) (hs₁ : 1 < s) (hc : Fintype.card J=s^4) (hA : A^(s^8)=A) :
    ∃ c : K, c^(s^4)=c ∧ c^(s^2)≠c ∧ tr (4*k) c = 1+tr (8*k) A := by
  have hk : 0 < k := by
    by_contra! h
    rw [hs,Nat.eq_zero_of_le_zero h,pow_zero] at hs₁
    omega
  have hs₂ := Nat.one_lt_pow (by decide : 2 ≠ (0:ℕ)) hs₁
  let P : K[X] := (X^(s^2)-X) * (tracePoly (4*k) + C (tr (8*k) A))
  have hne : P ≠ 0 := mul_ne_zero (FiniteField.X_pow_card_sub_X_ne_zero K hs₂)
    (tracePoly_nz (by omega) _)
  have hdeg : P.natDegree < Fintype.card J := by
    apply lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add
      (FiniteField.X_pow_card_sub_X_natDegree_eq K hs₂).le (tracePoly_deg _ _)))
    have he : s^4 = 2^(4*k-1) * 2 := by
      rw [hs,← pow_mul,Nat.mul_comm k 4,← pow_succ,Nat.sub_add_cancel (by omega)]
    have hh : s^2 < 2^(4*k-1) := by
      rw [hs,← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [hc,he]
    omega
  obtain ⟨x,hx⟩ := BinaryLog.exists_eval_ne_zero_on_image ι P hne hdeg
  dsimp only [P] at hx
  rw [eval_mul,eval_sub,eval_pow,eval_X,eval_add,eval_C,tracePoly_eval,
    mul_ne_zero_iff,sub_ne_zero] at hx
  simp only [ne_eq,CharTwo.add_eq_zero] at hx
  have hfix : (ι x)^(s^4) = ι x := by rw [← map_pow,← hc,FiniteField.pow_card]
  refine ⟨ι x,hfix,hx.1,?_⟩
  have h₁ := tr_bit (k:=4*k) (x:=ι x) (by rw [Nat.mul_comm 4 k,pow_mul,← hs,hfix])
  have h₂ := tr_bit (k:=8*k) (x:=A) (by rw [Nat.mul_comm 8 k,pow_mul,← hs,hA])
  have hd := hx.2
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> simp [h₁,h₂,CharTwo.add_self_eq_zero] at *

/-- In the ambient field the auxiliary subfield embedding follows from
the cardinality, so it need not be supplied as additional data. -/
theorem choose_shift_finite [Fintype K] (hs : s=2^k) (hs₁ : 1 < s) (_hdp : 0 < d)
    (hK : Fintype.card K=s^(8*d)) (hA : A^(s^8)=A) :
    ∃ c : K, c^(s^4)=c ∧ c^(s^2)≠c ∧ tr (4*k) c = 1+tr (8*k) A := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  have hk : 0 < k := by
    by_contra! h
    rw [hs,Nat.eq_zero_of_le_zero h,pow_zero] at hs₁
    omega
  let J := GaloisField 2 (4*k)
  let _ : Fintype J := Fintype.ofFinite _
  have hc : Fintype.card J = s^4 := by
    rw [← Nat.card_eq_fintype_card,hs,← pow_mul, Nat.mul_comm k 4]
    exact GaloisField.card 2 _ (by omega)
  have hr : Module.finrank (ZMod 2) K = k*(8*d) := by
    apply Nat.pow_right_injective (a:=2) (by decide)
    change (2:ℕ)^Module.finrank (ZMod 2) K = 2^(k*(8*d))
    rw [FiniteField.pow_finrank_eq_card,hK,hs,pow_mul (2:ℕ) k (8*d)]
  have hd : Module.finrank (ZMod 2) J ∣ Module.finrank (ZMod 2) K := by
    rw [hr]
    change Module.finrank (ZMod 2) (GaloisField 2 (4*k)) ∣ _
    rw [GaloisField.finrank 2 (by omega)]
    exact ⟨2*d, by ring⟩
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hd
  exact choose_shift ι.toRingHom hs hs₁ hc hA

end BinaryHecke.Orbit
