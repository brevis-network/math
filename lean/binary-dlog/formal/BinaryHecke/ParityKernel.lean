import BinaryHecke.PairedSum
import BinaryHecke.ParityProduct
import Mathlib.Data.Fintype.Option

/-!
# Translating the even cyclic kernel and its odd coset

The only geometric input is a point of exact order 2n on the given
Mathlib curve. In positive characteristic two a natural cast to K records
the parity of its index. Using the point (Q,1) in the product with the
additive group of K records both the translate and its parity.
-/

namespace BinaryHecke.ParityKernel

open BinaryHecke.Model BinaryHecke.PairedSum BinaryHecke.ParityProduct Finset

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
  {A C : k} {n : ℕ}

abbrev Index (n : ℕ) := Option (Fin (n-1))

def index (n : ℕ) : Index n → ℕ
  | none => n
  | some i => i.val+1

def parity (n : ℕ) (i : Index n) : K := (index n i : K)

variable (Q P : Point K A C) (hn : 0 < n) (hQ : addOrderOf Q = 2*n)

def t (Q : Point K A C) (n : ℕ) (i : Index n) : K := x (index n i • Q)
def c (Q : Point K A C) (n : ℕ) : Index n → K
  | none => algebraMap k K C
  | some i => abscissa Q n i

def B₁ (Q : Point K A C) (n : ℕ) : K := ∑ i : Index n, parity n i * c Q n i

def weighted (R : Point K A C × K) : K := R.2 * x R.1

def phase (Q : Point K A C) (n : ℕ) (P : Point K A C) (a : K) : K :=
  cosetSum weighted (2*n) (Q,1) (P,a)

def X₁ (Q : Point K A C) (n : ℕ) (P : Point K A C) : K := phase Q n P 0

def X (Q : Point K A C) (n : ℕ) (P : Point K A C) : K := cosetSum x (2*n) Q P

omit [DecidableEq K] in
theorem parity_sq (i : Index n) : (parity n i : K)^2 = parity n i := by
  dsimp [parity]
  induction index n i with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ,CharTwo.add_sq,ih,one_pow]

include hn hQ in
theorem t_none : t Q n none = 0 := (midpoint Q hn hQ).2.1

include hn hQ in
theorem t_injective : Function.Injective (t Q n) := by
  intro i j he
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      rw [t_none Q hn hQ] at he
      exact (abscissa_ne Q hQ j he.symm).elim
  | some i =>
    cases j with
    | none =>
      rw [t_none Q hn hQ] at he
      exact (abscissa_ne Q hQ i he).elim
    | some j => exact congrArg some (abscissa_injective Q hQ (a₁:=i) (a₂:=j) he)

include hQ in
theorem order_pair : addOrderOf (Q,(1:K)) = 2*n := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [Prod.smul_mk,← hQ,addOrderOf_nsmul_eq_zero,hQ,nsmul_eq_mul,
      Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul,zero_mul]
    rfl
  · have h := congrArg Prod.fst (addOrderOf_nsmul_eq_zero (Q,(1:K)))
    rw [Prod.smul_mk,Prod.fst_zero] at h
    rw [← hQ]
    exact addOrderOf_dvd_of_nsmul_eq_zero h

include hn hQ in
theorem phase_formula (a : K) :
    phase Q n P a = a*x P + (a+n)*x (P+n • Q) +
      ∑ i : Fin (n-1), (a+((i.val+1:ℕ):K))*
        (x (P+(i.val+1) • Q)+x (P-(i.val+1) • Q)) := by
  rw [phase,cosetSum_pairs _ _ _ hn (order_pair Q hQ)]
  simp only [weighted,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,nsmul_eq_mul,mul_one,CharTwo.sub_eq_add,mul_add]

include hn hQ in
theorem phase_kernel (j : ℕ) : phase Q n (j • Q) j = 0 := by
  have h : phase Q n (j • Q) j = phase Q n 0 0 := by
    have h := cosetSum_shift weighted (Q,(1:K)) 0 (order_pair Q hQ) j
    rw [zero_add,Prod.smul_mk,nsmul_eq_mul,mul_one] at h
    exact h
  rw [h,phase_formula Q _ hn hQ,zero_mul,zero_add,zero_add,zero_add,
    (midpoint Q hn hQ).2.1,mul_zero,zero_add]
  apply sum_eq_zero
  intro i _
  rw [zero_add,zero_add,zero_sub,x_neg,CharTwo.add_self_eq_zero,mul_zero]

include hn hQ in
theorem row (i : Index n) (hi : t Q n i ≠ 0) :
    parity n i * c Q n i +
      (∑ j, (parity n i + parity n j) * entry (t Q n i) (t Q n j) (c Q n i) (c Q n j)) = 0 := by
  cases i with
  | none => exact (hi (t_none Q hn hQ)).elim
  | some i =>
    have hp := multiple_ne Q hQ (j:=i.val+1) (by omega) (by omega)
    have h := phase_kernel Q hn hQ (i.val+1)
    rw [phase_formula Q _ hn hQ,midpoint_translate Q _ hn hQ hp hi] at h
    rw [Fintype.sum_option,← add_assoc,t_none Q hn hQ]
    have hmid : entry (t Q n (some i)) 0 (c Q n (some i)) (c Q n none) =
        algebraMap k K C / x ((i.val+1) • Q) := by
      change entry (t Q n (some i)) 0 (t Q n (some i)) (algebraMap k K C) =
        algebraMap k K C / t Q n (some i)
      rw [entry,add_zero]
      field_simp
    rw [hmid]
    apply Eq.trans _ h
    congr 1
    apply sum_congr rfl
    intro j _
    by_cases he : i=j
    · subst j
      simp only [parity,index,CharTwo.add_self_eq_zero,zero_mul]
    · have hne : x ((i.val+1) • Q) + x ((j.val+1) • Q) ≠ 0 := by
        intro hz
        exact he (abscissa_injective Q hQ (CharTwo.add_eq_zero.mp hz))
      rw [sum_diff _ _ hp (multiple_ne Q hQ (by omega) (by omega)) hne]
      rfl

include hn hQ in
theorem odd_eq (hp : ∀ i : ℕ, P+i • Q ≠ 0) :
    X₁ Q n P = oddPart (t Q n) (c Q n) (parity n) (x P) := by
  obtain ⟨hx,ht,_⟩ := outside Q P hn hQ hp
  have hp' : P ≠ 0 := by simpa using hp 0
  rw [X₁,phase_formula Q P hn hQ,oddPart,Fintype.sum_option,t_none Q hn hQ,
    zero_mul,zero_add,zero_add,midpoint_translate Q P hn hQ hp' hx]
  have hz : term 0 (c Q n none) (x P) = algebraMap k K C/x P := by
    rw [term,add_zero,c]
    field_simp
  rw [hz]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [zero_add,sum_diff P _ hp' (multiple_ne Q hQ (by omega) (by omega)) (ht i),
    mul_comm (x P)]
  rfl

include hn hQ in
theorem whole_eq (hp : ∀ i : ℕ, P+i • Q ≠ 0) :
    X Q n P = whole (t Q n) (c Q n) (x P) := by
  obtain ⟨hx,_,he⟩ := outside Q P hn hQ hp
  have hz : term 0 (c Q n none) (x P) = algebraMap k K C/x P := by
    rw [term,add_zero,c]
    field_simp
  rw [X,he,whole,Fintype.sum_option,t_none Q hn hQ,hz,EvenCoordinates.sumX,← add_assoc,
    add_right_comm]
  rfl

include hn hQ in
theorem parity_product (hp : ∀ i : ℕ, P+i • Q ≠ 0) :
    X₁ Q n P * (X Q n P + X₁ Q n P) = B₁ Q n := by
  rw [odd_eq Q P hn hQ hp,whole_eq Q P hn hQ hp]
  apply ParityProduct.product _ _ _ _ (t_injective Q hn hQ) _ parity_sq (row Q hn hQ)
  obtain ⟨hx,ht,_⟩ := outside Q P hn hQ hp
  intro i
  cases i with
  | none => rwa [t_none Q hn hQ,add_zero]
  | some j => exact ht j

include hQ in
theorem odd_shift : X₁ Q n (P+Q) = X Q n P + X₁ Q n P := by
  have hs : phase Q n (P+Q) 0 = phase Q n P 1 := by
    have h := cosetSum_add weighted (Q,(1:K)) (P,1) (order_pair Q hQ)
    rw [show ((P,(1:K))+(Q,1)) = (P+Q,0) from Prod.ext rfl (CharTwo.add_self_eq_zero _)] at h
    exact h
  rw [X₁,hs,X,X₁,phase,phase,cosetSum,cosetSum,cosetSum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [weighted,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,zero_add,
    add_mul,one_mul]

variable [Fintype k]

omit [CharP K 2] in
theorem odd_frob (hfix : π K A C Q = Q) (hlang : π K A C P = P+Q) :
    FiniteField.frobeniusAlgHom k K (X₁ Q n P) = X₁ Q n (P+Q) := by
  rw [X₁,X₁,phase,phase,cosetSum,cosetSum,map_sum]
  apply sum_congr rfl
  intro i _
  simp only [weighted,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,zero_add,
    nsmul_eq_mul,mul_one,map_mul,map_natCast]
  change (i:K) * x (P+i • Q)^Fintype.card k = _
  rw [← x_frob,map_add,map_nsmul,hfix,hlang]

end BinaryHecke.ParityKernel
