import BinaryCircle.MarkedConstruction
import BinaryCircle.RabinCost

/-!
# Arithmetic budget for the marked extension search

The coefficient-field operations and comparisons are charged as in
RabinCost. A scalar multiple jQ reserves j curve additions and one
coordinate read. List construction, indexing and bit-level arithmetic
are excluded. The successful fiber is charged again after the search,
as in the executable definition of the modulus.
-/

namespace BinaryCircle.MarkedConstruction.Cost

open BinaryHecke BinaryLog.Search BinaryTwo VectorField.Cost

variable {k : Type*} [Field k] {q n d H : ℕ}

/-- Every new factor requires three convolutions by quadratics. -/
def accumulation (u : Fin (n-1) → k) : List (Fin (n-1)) → ℕ
  | [] => 0
  | i::is =>
    let p := MarkedPolynomial.accumulate u is
    let a := u i
    let f := [a^2,a+a,1]
    (i.val+1)+1+2 + convolution f p.1 + convolution f p.2 +
      convolution [0,0,a] p.1 +
      min (Dense.mul f p.2).length (Dense.mul [0,0,a] p.1).length + accumulation u is

theorem accumulation_bound (u : Fin (n-1) → k) (is : List (Fin (n-1))) :
    accumulation u is ≤ (n+40*(is.length+1))*is.length := by
  induction is with
  | nil => simp [accumulation]
  | cons i is ih =>
    let f := [(u i)^2,u i+u i,1]
    let p := MarkedPolynomial.accumulate u is
    have hf : f.length = 3 := rfl
    have h₁ : p.1.length = 2*is.length+1 := (MarkedPolynomial.accumulate_length u is).1
    have h₂ : p.2.length ≤ 2*is.length+1 := (MarkedPolynomial.accumulate_length u is).2
    have hp := convolution_bound f p.1
    have hq := convolution_bound f p.2
    have hr := convolution_bound [0,0,u i] p.1
    have hs := Dense.mul_length f p.2
    rw [hf] at hp hq hs
    rw [show ([0,0,u i] : List k).length = 3 from rfl] at hr
    have hi : i.val < n := by omega
    rw [accumulation,List.length_cons]
    have ht : (i.val+1)+1+2 + convolution f p.1 + convolution f p.2 +
        convolution [0,0,u i] p.1 +
        min (Dense.mul f p.2).length (Dense.mul [0,0,u i] p.1).length ≤ n+40*(is.length+1) := by
      omega
    exact (Nat.add_le_add ht ih).trans (by nlinarith)

variable [DecidableEq k] [Fintype k] (b : CurveSearch.Rational k d H)

def trial (n : ℕ) (t : k) : ℕ :=
  let u := PairedSum.abscissa b.Q n
  let is := List.finRange (n-1)
  let p := MarkedPolynomial.accumulate u is
  accumulation u is + convolution [b.c,t,1] p.1 +
    min (Dense.mul [b.c,t,1] p.1).length p.2.length

theorem trial_bound (he : d=2*n) (t : k) : trial b n t ≤ 50*(d+1)^2 := by
  let u := PairedSum.abscissa b.Q n
  let is := List.finRange (n-1)
  let p := MarkedPolynomial.accumulate u is
  have hlen : is.length ≤ d := by unfold is; rw [List.length_finRange]; omega
  have ha := accumulation_bound u is
  have hp : p.1.length = 2*is.length+1 := (MarkedPolynomial.accumulate_length u is).1
  have hq : p.2.length ≤ 2*is.length+1 := (MarkedPolynomial.accumulate_length u is).2
  have hconv := convolution_bound [b.c,t,1] p.1
  rw [show ([b.c,t,1] : List k).length = 3 from rfl] at hconv
  have hl : accumulation u is ≤ (d+40*(d+1))*d :=
    ha.trans (Nat.mul_le_mul (by omega) hlen)
  have hh : convolution [b.c,t,1] p.1 +
      min (Dense.mul [b.c,t,1] p.1).length p.2.length ≤ 14*d+7 := by omega
  unfold trial
  dsimp only
  rw [add_assoc]
  exact (Nat.add_le_add hl hh).trans (by nlinarith)

variable (enc : k ≃ Fin q)

def search (n : ℕ) : ℕ :=
  Rabin.Cost.search q.log2 (MarkedPolynomial.coefficients b n) (trial b n) (elements enc) +
    trial b n (parameter enc b n)

theorem search_bound (hd : 2 < d) (he : d=2*n) :
    search b enc n ≤ (50*(d+1)^2 + Rabin.Cost.budget q.log2 d)*q + 50*(d+1)^2 := by
  unfold search
  apply Nat.add_le_add _ (trial_bound b he _)
  have h := Rabin.Cost.search_bound q.log2 (MarkedPolynomial.coefficients b n)
    (trial b n) (elements enc) (fun t => (MarkedPolynomial.monic b hd he t).natDegree_eq)
    (MarkedPolynomial.length b hd he) (trial_bound b he)
  rwa [length_elements] at h

theorem polynomial_bound (hd : 2 < d) (he : d=2*n) :
    search b enc n ≤ 128*(q+1)*(d+2)^4*(q.log2+1) := by
  apply (search_bound b enc hd he).trans
  unfold Rabin.Cost.budget
  have hdiv : d/2 ≤ d := Nat.div_le_self _ _
  calc
    _ ≤ (50*(d+1)^2 + (d+2 + (42*(d+2)^2*q.log2+16*(d+2)^3)*d))*q + 50*(d+1)^2 := by
      gcongr
    _ ≤ _ := by
      ring_nf
      omega

end BinaryCircle.MarkedConstruction.Cost
