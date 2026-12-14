import BinaryHecke.KernelOutside
import BinaryHecke.OrbitFractions

/-!
# Two orbit weights and the abscissae of translated cosets

A common proof covers all translates and the odd ones. Fractional sums
are evaluated by translation symmetry, with no separability assumption
on the selected orbit.
-/

namespace BinaryHecke.OrbitWeights

open BinaryHecke.Model BinaryHecke.PairedSum BinaryHecke.SecantCocycle
  BinaryHecke.KernelOutside BinaryHecke.ParityProduct BinaryHecke.ParityKernel
  BinaryHecke.OrbitFractions Finset

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
  {A C : k} {n : ℕ} {Q U V : Point K A C}

variable (hn : 0 < n) (hQ : addOrderOf Q = 2*n)

include hQ in
theorem shift_weight (U : Point K A C) (f : Point K A C → K) (a b : K) (j : ℕ)
    (hb : b*j=0) :
    ∑ i ∈ range (2*n), (a+b*i)*f (U+i • Q+j • Q) =
      ∑ i ∈ range (2*n), (a+b*i)*f (U+i • Q) := by
  have h := cosetSum_shift (fun W : Point K A C × K => (a+b*W.2)*f W.1)
    (Q,1) (U,0) (order_pair Q hQ) j
  simp only [cosetSum,Prod.snd_add,Prod.smul_snd,Prod.fst_add,Prod.smul_fst,
    nsmul_eq_mul,mul_one,zero_add,mul_add,hb] at h
  simpa only [add_right_comm U (j • Q)] using h

include hQ in
theorem frac_zero (hu : Outside Q U) (a b : K) (j : ℕ)
    (hj : 0 < j) (hj' : j < 2*n) (hb : b*j=0) :
    ∑ i ∈ range (2*n), (a+b*i)*frac (x (j • Q)) (x (U+i • Q)) = 0 := by
  let f := fun W => slope W (-(j • Q))
  have hh (i : ℕ) : frac (x (j • Q)) (x (U+i • Q)) =
      f (U+i • Q+j • Q)+f (U+i • Q) := by
    have h1 := (hu.shift i).reverse hQ hj hj'
    have h2 := paired (U+i • Q) (j • Q)
    have h3 : frac (x (j • Q)) (x (U+i • Q)) + x (j • Q)/(x (U+i • Q)+x (j • Q)) = 1 := by
      rw [frac,← add_div,div_self ((hu.shift i).denom hQ hj hj')]
    unfold f
    grind
  simp_rw [hh,mul_add]
  rw [sum_add_distrib,shift_weight hQ U f a b j hb,CharTwo.add_self_eq_zero]

include hQ in
theorem odd_shift_all (U : Point K A C) (j : ℕ) :
    X₁ Q n (U+j • Q) = X₁ Q n U + j * X Q n U := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul,← add_assoc,odd_shift _ _ hQ,ih,Nat.cast_succ]
    unfold X
    rw [cosetSum_shift x Q U hQ]
    ring

include hn hQ in
theorem all_denom (hu : Outside Q U) (j : Index n) : x U + t Q n j ≠ 0 := by
  apply hu.denom hQ
  · cases j <;> simp [index,hn]
  · cases j <;> simp only [index] <;> omega

include hn hQ in
theorem even_eq (hu : Outside Q U) : X Q n U + X₁ Q n U =
    whole (t Q n) (fun j => (1+parity n j)*c Q n j) (x U) := by
  rw [odd_eq _ _ hn hQ hu,whole_eq _ _ hn hQ hu,whole,whole,oddPart,add_assoc,
    ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold term
  ring

def F (Q : Point K A C) (n : ℕ) (U V : Point K A C) : K :=
  ∑ i ∈ range (2*n), frac (x V) (x (U+i • Q))

def F₁ (Q : Point K A C) (n : ℕ) (U V : Point K A C) : K :=
  ∑ i ∈ range (2*n), (i:K)*frac (x V) (x (U+i • Q))

include hn hQ in
theorem full_orbit (h : Apart Q U V) :
    F Q n U V * (X Q n U+X Q n V) = X Q n U := by
  have hz (j : Index n) : ∑ i ∈ range (2*n), (1:K)*1*frac (t Q n j) (x (U+i • Q)) = 0 := by
    have hj : 0 < index n j := by cases j <;> simp [index,hn]
    have hj' : index n j < 2*n := by cases j <;> simp only [index] <;> omega
    simpa [t] using frac_zero hQ h.left 1 0 (index n j) hj hj' (zero_mul _)
  have hv (i : ℕ) (_ : i ∈ range (2*n)) :
      (1:K)*whole (t Q n) (fun j => 1*c Q n j) (x (U+i • Q)) = 1*X Q n U := by
    simp only [one_mul,← whole_eq _ _ hn hQ (h.left.shift i)]
    exact cosetSum_shift x Q U hQ i
  have he := orbit (range (2*n)) (fun i => x (U+i • Q)) (fun _ => 1)
    (t Q n) (c Q n) (fun _ => 1) (x V) (X Q n U)
    (fun i _ => all_denom hn hQ (h.left.shift i)) (all_denom hn hQ h.right)
    (fun i _ => (h.shift i).distinct) (by simp) (by simp) hz hv
  simp only [one_mul,← whole_eq _ _ hn hQ h.right] at he
  exact he

include hn hQ in
theorem odd_orbit (h : Apart Q U V) :
    F₁ Q n U V * (X₁ Q n U+(X Q n V+X₁ Q n V)) = X₁ Q n U := by
  have hz (j : Index n) :
      ∑ i ∈ range (2*n), (1+parity n j)*(i:K)*frac (t Q n j) (x (U+i • Q)) = 0 := by
    have hj : 0 < index n j := by cases j <;> simp [index,hn]
    have hj' : index n j < 2*n := by cases j <;> simp only [index] <;> omega
    have hb : (1+parity n j)*(index n j:K) = 0 := by
      change (1+parity n j)*(parity n j:K)=0
      rw [add_mul,one_mul,← pow_two,parity_sq,CharTwo.add_self_eq_zero]
    simpa only [zero_add,t] using frac_zero hQ h.left 0 (1+parity n j) (index n j) hj hj' hb
  have hid (i : ℕ) : (i:K)^2=i := by
    induction i with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ,CharTwo.add_sq,ih,one_pow]
  have hv (i : ℕ) (_ : i ∈ range (2*n)) :
      (i:K)*whole (t Q n) (fun j => (1+parity n j)*c Q n j) (x (U+i • Q)) =
        i*X₁ Q n U := by
    rw [← even_eq hn hQ (h.left.shift i),odd_shift_all hQ]
    unfold X
    rw [cosetSum_shift x Q U hQ]
    have := hid i
    grind
  have he := orbit (range (2*n)) (fun i => x (U+i • Q)) (fun i => i)
    (t Q n) (c Q n) (fun j => 1+parity n j) (x V) (X₁ Q n U)
    (fun i _ => all_denom hn hQ (h.left.shift i)) (all_denom hn hQ h.right)
    (fun i _ => (h.shift i).distinct) (fun i _ => hid i)
    (fun j => by rw [CharTwo.add_sq,one_pow,parity_sq]) hz hv
  rw [← even_eq hn hQ h.right] at he
  simpa only [F₁,X₁,phase,cosetSum,weighted,Prod.snd_add,Prod.smul_snd,
    Prod.fst_add,Prod.smul_fst,nsmul_eq_mul,mul_one,zero_add] using he

end BinaryHecke.OrbitWeights
