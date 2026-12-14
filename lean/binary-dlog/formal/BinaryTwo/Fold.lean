import BinaryTwo.Basic
import BinaryHermite.Product

/-!
# One fold for the two low-degree polynomials

Start with V(X) X G(X^s), where negative shifts in V are represented
by nonnegative powers modulo s²−1. Every original exponent has residue
at most one modulo s and lies below (2d+1)(s²−1). Reducing modulo
s²−1 therefore increases that residue by at most 2d. This also covers
the endpoint where the degree of G equals 2ds.
-/

noncomputable section

namespace BinaryTwo.Fold

open Polynomial Finset BinaryHermite

variable {K : Type*} [Field K] {s d n i : ℕ} {μ : Finset K}

/-- The shifts allowed in the multiplier, including zero. -/
def Shifts (s : ℕ) (R : K[X]) : Prop :=
  ∀ k ∈ R.support, k+s ≤ s*s ∧ (s ∣ k ∨ s ∣ k+1)

theorem shifts_one (p : BinaryTwo.Size d s) : Shifts s (1 : K[X]) := by
  intro k hk
  have h : k=0 := by simpa [mem_support_iff,coeff_one] using hk
  have hs : 0 < s := by have := p.hd; have := p.hs; omega
  rw [h,zero_add]
  exact ⟨Nat.le_mul_of_pos_right _ hs,Or.inl (dvd_zero _)⟩

theorem shifts_V (p : BinaryTwo.Size d s) (c : K) : Shifts s (V s s c) := by
  intro k hk
  have hs : 0 < s := by have := p.hd; have := p.hs; omega
  have hlo := (BinaryHermite.Fold.high_V hs hs c k hk).2
  refine ⟨?_,hlo⟩
  rw [mem_support_iff,V,finsetSum_coeff] at hk
  obtain ⟨a,ha,ha'⟩ := exists_ne_zero_of_sum_ne_zero hk
  have hb : 2^a < s :=
    (Nat.pow_lt_pow_right (by decide : (1:ℕ) < 2) (mem_range.mp ha)).trans_le
      (Nat.log2_self_le hs.ne')
  by_cases h : k = 2^a*s
  · rw [h,← Nat.succ_mul]
    exact Nat.mul_le_mul_right s hb
  have hn : k = s*s-1-2^a*s := by
    by_contra h'
    rw [coeff_add,coeff_C_mul_X_pow,if_neg h'] at ha'
    simp [coeff_X_pow,h] at ha'
  have he : s ≤ 2^a*s := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have ht : s ≤ s*s := Nat.le_mul_of_pos_left _ hs
  omega

/-- Reduction modulo s²−1 adds the quotient to the residue modulo s. -/
theorem reduce_mod (hs : 1 < s) (n : ℕ) :
    n%(s*s-1)%s = (n%s+n/(s*s-1))%s := by
  let M := s*s-1
  have he : M.succ = s*s := Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))
  have hi : n+n/M = n%M+((n/M)*s)*s := by
    calc
      _ = n%M+(n/M)*M+n/M := by rw [Nat.mul_comm _ M,Nat.mod_add_div]
      _ = _ := by rw [Nat.add_assoc,← Nat.mul_succ,he,← Nat.mul_assoc]
  rw [Nat.mod_add_mod,hi,Nat.add_mul_mod_self_right]

theorem reduce_bound (p : BinaryTwo.Size d s)
    (hn : n < (2*d+1)*(s*s-1)) (hlo : n%s ≤ 1) :
    n%(s*s-1)%s < 2*d+2 ∧ n%(s*s-1) ≤ (s-1)*s+2*d+1 := by
  have hs : 1 < s := by have := p.hd; have := p.hs; omega
  have hp : 0 < s*s-1 := by nlinarith
  have hh := (Nat.div_lt_iff_lt_mul hp).mpr hn
  have h : n%(s*s-1)%s < 2*d+2 := by
    rw [reduce_mod hs]
    exact (Nat.mod_le _ _).trans_lt (by omega)
  have ht := Nat.mod_lt n hp
  have hw : n%(s*s-1)/s < s :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < s)).mpr (by omega)
  have hmul := Nat.mul_le_mul_right s (show n%(s*s-1)/s ≤ s-1 by omega)
  rw [Nat.mul_comm _ s] at hmul
  have he := Nat.div_add_mod (n%(s*s-1)) s
  exact ⟨h,by omega⟩

theorem exponent_bound (p : BinaryTwo.Size d s)
    {k : ℕ} (hk : k+s ≤ s*s) (hk' : s ∣ k ∨ s ∣ k+1)
    (hi : i ≤ 2*d*s*s) (hi' : s ∣ i) :
    k+(1+i) < (2*d+1)*(s*s-1) ∧ (k+(1+i))%s ≤ 1 := by
  have hd := p.hd
  have hs := p.hs
  constructor
  · rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.add_mul,Nat.one_mul,
      ← Nat.mul_assoc (2*d) s s]
    omega
  · rcases hk' with h|h
    · rw [show k+(1+i) = 1+(k+i) by omega,Nat.add_mod,
        Nat.mod_eq_zero_of_dvd (Nat.dvd_add h hi'),add_zero,Nat.mod_mod]
      exact Nat.mod_le _ _
    · rw [← Nat.add_assoc,Nat.mod_eq_zero_of_dvd (Nat.dvd_add h hi')]
      omega

/-- The fold uses the same coefficient reduction for both multipliers. -/
def folded (s : ℕ) (R G : K[X]) : K[X] :=
  BinaryHermite.Fold.product (s*s) R (expand K s G)

theorem folded_support (p : BinaryTwo.Size d s) {R G : K[X]}
    (hR : Shifts s R) (hG : G.natDegree ≤ 2*d*s)
    (hn : n ∈ (folded s R G).support) :
    n%s < 2*d+2 ∧ n ≤ (s-1)*s+2*d+1 := by
  have hs : 0 < s := by have := p.hd; have := p.hs; omega
  obtain ⟨e,he,hn'⟩ := BinaryHermite.Fold.reduce_support hn
  obtain ⟨k,hk,j,hj,he'⟩ := BinaryHermite.Fold.mul_support he
  obtain ⟨u,hu,i,hi,hj'⟩ := BinaryHermite.Fold.mul_support hj
  rw [support_X,mem_singleton] at hu
  subst u j e n
  have hle := le_natDegree_of_mem_supp _ hi
  rw [natDegree_expand] at hle
  have hdvd : s ∣ i := by
    rw [mem_support_iff,coeff_expand hs] at hi
    by_contra hh
    exact hi (if_neg hh)
  obtain ⟨h₁,h₂⟩ := exponent_bound p (hR k hk).1 (hR k hk).2
    (hle.trans (Nat.mul_le_mul_right _ hG)) hdvd
  exact reduce_bound p h₁ h₂

theorem folded_spec (p : BinaryTwo.Size d s) (M : UnitsAt (s*s) μ) {R G : K[X]}
    (hR : Shifts s R) (hG : G.natDegree ≤ 2*d*s) :
    W s (2*d+2) (folded s R G) ∧ (folded s R G).natDegree ≤ (s-1)*s+2*d+1 ∧
      ∀ z ∈ μ, (folded s R G).eval z = R.eval z * (z * G.eval (z^s)) := by
  refine ⟨fun _ hn => (folded_support p hR hG (mem_support_iff.mpr hn)).1,?_,?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_contra h
    exact hj.not_ge (folded_support p hR hG (mem_support_iff.mpr h)).2
  · intro z hz
    have hs : 0 < s := by have := p.hd; have := p.hs; omega
    have hp : z^(s*s-1)=1 := by
      apply mul_right_cancel₀ (M.nz _ hz)
      rw [← pow_succ,Nat.sub_add_cancel (Nat.mul_pos hs hs),M.fixed _ hz,one_mul]
    rw [folded,BinaryHermite.Fold.product_eval _ _ hp,expand_eval]

theorem exists_AB (p : BinaryTwo.Size d s) (M : UnitsAt (s*s) μ) (c : K) (G : K[X])
    (hG : G.natDegree ≤ 2*d*s) :
    ∃ A B : K[X], W s (2*d+2) A ∧ W s (2*d+2) B ∧
      A.natDegree ≤ (s-1)*s+2*d+1 ∧ B.natDegree ≤ (s-1)*s+2*d+1 ∧
      ∀ z ∈ μ, A.eval z = z*G.eval (z^s) ∧
        B.eval z = (V s s c).eval z * (z*G.eval (z^s)) := by
  obtain ⟨hwa,hda,hea⟩ := folded_spec p M (shifts_one p) hG
  obtain ⟨hwb,hdb,heb⟩ := folded_spec p M (shifts_V p c) hG
  exact ⟨_,_,hwa,hwb,hda,hdb,fun z hz =>
    ⟨by rw [hea z hz,eval_one,one_mul],heb z hz⟩⟩

theorem z_degree (p : BinaryTwo.Size d s) (η c : K) (A B : K[X])
    (hA : A.natDegree ≤ (s-1)*s+2*d+1) (hB : B.natDegree ≤ (s-1)*s+2*d+1) :
    (U s η c * A + X^s * B).natDegree ≤ s*s+2*s := by
  have hd := p.hd
  have hs := p.hs
  have he : (s-1)*s+s=s*s := by rw [← Nat.succ_mul,show (s-1).succ=s by omega]
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (by have := Product.U_degree s η c; omega)
  · exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)

end BinaryTwo.Fold
