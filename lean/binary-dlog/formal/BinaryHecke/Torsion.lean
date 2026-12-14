import BinaryHecke.Lang
import BinaryHecke.Multiples

/-!
# A bound for torsion on the ordinary model

Choose a point U of large 2-power order over an algebraic closure.
Translation by U moves all n-torsion points into a single fibre of
the multiplication map at which the rational representation is valid.
The abscissae in this fibre are distinct. The corresponding polynomial
is nonzero by testing it at 2U.
-/

namespace BinaryHecke.Model

open Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP k 2]
  [CharP K 2] [DecidableEq K] {A C : k} {n : ℕ}

section Closed

variable [IsAlgClosed K]

/-- Halving a nonzero point uses a square root and a quadratic equation. -/
theorem half_point (hc : C ≠ 0) (Q : Point K A C) (hq : Q ≠ 0) :
    ∃ P, 2 • P = Q := by
  let c := algebraMap k K C
  have hc' : c ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).mpr hc
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (x Q) (by decide : 0 < 2)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (u^3 + c) (by decide : 0 < 2)
  obtain ⟨z,hz⟩ := ordinate 0 v u
  rw [Kloosterman.eqn,zero_mul,add_zero,hv,CharTwo.add_cancel_left] at hz
  have hn : z ≠ 0 := by intro he; simp [he] at hz; exact hc' hz.symm
  have he : z + c/z = u := by
    apply mul_right_cancel₀ hn
    rw [add_mul,div_mul_cancel₀ _ hn,← hz,sq,CharTwo.add_cancel_left]
  obtain ⟨w,hw⟩ := ordinate (algebraMap k K A) c z
  obtain ⟨P,hp,hx,_⟩ := realize (A:=A) hc z w hw
  have hp' : x P ≠ 0 := hx ▸ hn
  have h₂ : 2 • P ≠ 0 := mt (x_eq_zero_iff P).mpr hp'
  have he' : x (2 • P) = x Q := by rw [double P hp hp',hx,he,hu]
  rcases pair _ _ h₂ hq he' with h|h
  · exact ⟨P,h⟩
  exact ⟨-P,by rw [smul_neg,h,neg_neg]⟩

private theorem many (K : Type*) [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
    [IsAlgClosed K] (A : k) (hc : C ≠ 0) (m : ℕ) :
    ∃ P : Point K A C, Multiple.Regular m P := by
  obtain ⟨Z,hz,hx,_⟩ := realize (A:=A) hc (0:K) (algebraMap k K C)
    (by simp [Kloosterman.eqn])
  have h₂ := (x_eq_zero_iff Z).mp hx
  have hpow : ∀ j : ℕ, ∃ P : Point K A C, 2^j • P = Z := by
    intro j
    induction j with
    | zero => exact ⟨Z,by simp⟩
    | succ i ih =>
      obtain ⟨Q,hq⟩ := ih
      have hq' : Q ≠ 0 := by intro h; simp [h] at hq; exact hz hq.symm
      obtain ⟨P,hp⟩ := half_point hc Q hq'
      exact ⟨P,by rw [pow_succ,mul_smul,hp,hq]⟩
  obtain ⟨P,hp⟩ := hpow m
  have ho : addOrderOf P = 2^(m+1) := by
    apply addOrderOf_eq_prime_pow
    · rwa [hp]
    rw [pow_succ',mul_smul,hp,h₂]
  refine ⟨P,fun i hi him he => ?_⟩
  have hle := Nat.le_of_dvd hi (addOrderOf_dvd_of_nsmul_eq_zero he)
  rw [ho] at hle
  exact (Nat.lt_two_pow_self (n:=m+1)).not_ge (by omega)

end Closed

namespace Multiple

variable {E : Type*} [AddCommGroup E]

private theorem regular_fibre {U P : E} (hn : 0 < n)
    (hu : Regular (n*(n+3)) U) (he : n • P = n • U) : Regular n P := by
  intro i hi hin hiP
  have hz : (n*i) • U = 0 := by
    rw [Nat.mul_comm,mul_smul,← he,smul_comm,hiP,smul_zero]
  exact hu _ (Nat.mul_pos hn hi) (Nat.mul_le_mul_left _ (by omega)) hz

private theorem regular_double {U : E} (hn : 0 < n)
    (hu : Regular (n*(n+3)) U) : Regular n (2 • U) := by
  intro i hi hin
  rw [← mul_smul]
  exact hu _ (by omega) (Nat.mul_le_mul hin (by omega))

omit [CharP k 2] [CharP K 2] in
private theorem separate {U : Point K A C} (hn : 0 < n)
    (hu : Regular (n*(n+3)) U) :
    x (n • (2 • U)) ≠ x (n • U) := by
  have h1 := regular_fibre hn hu (P:=U) rfl n hn le_rfl
  have h2 := regular_double hn hu n hn le_rfl
  intro he
  rcases pair _ _ h2 h1 he with h|h
  · rw [two_nsmul,smul_add] at h
    exact h1 (add_eq_left.mp h)
  have h3 : (n*3) • U = 0 := by
    rw [mul_smul,show (3:ℕ) = 2+1 by decide,add_smul,one_smul,smul_add,h,neg_add_cancel]
  exact hu _ (by omega) (Nat.mul_le_mul_left _ (by omega)) h3

omit [CharP k 2] [CharP K 2] in
private theorem fibre_injective {U : Point K A C} (hn : 0 < n)
    (hu : Regular (n*(n+3)) U) {P Q : Point K A C}
    (hp : n • P = n • U) (hq : n • Q = n • U) (hx : x P = x Q) : P = Q := by
  have hp' : P ≠ 0 := by simpa using regular_fibre hn hu hp 1 (by decide) hn
  have hq' : Q ≠ 0 := by simpa using regular_fibre hn hu hq 1 (by decide) hn
  rcases pair P Q hp' hq' hx with h|h
  · exact h
  have he : (n*2) • U = 0 := by
    rw [mul_smul,two_nsmul,smul_add]
    nth_rw 1 [← hp]
    rw [← hq,h,smul_neg,neg_add_cancel]
  exact (hu _ (by omega) (Nat.mul_le_mul_left _ (by omega)) he).elim

/-- The bound applies to any injectively indexed family of n-torsion points. -/
theorem bound_closed [IsAlgClosed K] (hc : C ≠ 0) (hn : 0 < n)
    {I : Type*} (f : I → Point K A C) (hf : Function.Injective f)
    (ht : ∀ i, n • f i = 0) : Nat.card I < 2*n^2 := by
  obtain ⟨U,hu⟩ := many K A hc (n*(n+3))
  obtain ⟨p,q,hp,hq,he⟩ := rational K A C n hn
  let g := p - Polynomial.C (x (n • U)) * q
  have hg : g ≠ 0 := by
    intro h
    obtain ⟨hne,hx⟩ := he _ (regular_double hn hu)
    have hz := congrArg (eval (x (2 • U))) h
    unfold g at hz
    rw [eval_sub,eval_mul,eval_C,eval_zero,sub_eq_zero] at hz
    exact separate hn hu (hx.trans ((div_eq_iff hne).mpr hz))
  have hdeg : g.natDegree < 2*n^2 := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [max_lt_iff]
    refine ⟨hp,lt_of_le_of_lt natDegree_mul_le ?_⟩
    rw [natDegree_C,zero_add]
    exact hq
  have hU (i : I) : n • (U+f i) = n • U := by rw [smul_add,ht,add_zero]
  have hroot (i : I) : x (U+f i) ∈ g.roots.toFinset := by
    obtain ⟨hne,hx⟩ := he _ (regular_fibre hn hu (hU i))
    rw [hU i] at hx
    rw [Multiset.mem_toFinset,mem_roots hg,IsRoot]
    unfold g
    rw [eval_sub,eval_mul,eval_C,sub_eq_zero]
    exact (div_eq_iff hne).mp hx.symm
  let j : I → g.roots.toFinset := fun i => ⟨x (U+f i),hroot i⟩
  have hj : Function.Injective j := by
    intro i l h
    exact hf (add_left_cancel (fibre_injective hn hu (hU i) (hU l) (congrArg Subtype.val h)))
  have hle := Nat.card_le_card_of_injective j hj
  rw [Nat.card_eq_fintype_card (α:= ↥g.roots.toFinset),Fintype.card_coe] at hle
  exact lt_of_le_of_lt (hle.trans ((Multiset.toFinset_card_le _).trans (card_roots' g))) hdeg

/-- Apply the geometric bound to the original points via scalar extension. -/
theorem bound [DecidableEq k] (hc : C ≠ 0) (hn : 0 < n)
    {I : Type*} (f : I → Point k A C) (hf : Function.Injective f)
    (ht : ∀ i, n • f i = 0) : Nat.card I < 2*n^2 := by
  classical
  apply bound_closed (K:=AlgebraicClosure k) hc hn
    (fun i => includePoint _ A C (f i)) (include_injective.comp hf)
  intro i
  rw [← map_nsmul,ht,map_zero]

end Multiple

end BinaryHecke.Model
