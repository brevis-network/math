import BinaryPT.SmoothPH

/-!
# The smooth branch and the small-prime part of the large branch

The executable factorization is obtained by trial division. If the
inputs have the required period, the report is independent of the
chosen factorization by uniqueness of a valid report.
-/

namespace BinaryPT

open BinaryHermite (Square Report)
open BinaryTwo.TrialSplit (split split_eq)

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    [∀ i, DecidableEq (K i)] {x y : ∀ i, K i} {n : I → ℕ}

namespace PField

variable {q a d : I → ℕ}

theorem phTrial (hK : PField X K) (sq : ∀ i, Square (n i) (a i) (q i) (d i))
    (hn : P X n) (hs : Small X n) (hq : P X q) (hqs : Small X q)
    (hx : P X x) (hy : P X y) :
    P X (fun i => Report.ph _ (split (sq i)).factors (x i) (y i)) := by
  have hM := (SmoothSplit.smooth sq hn hs hq hqs).congr
    (z := fun i => (split (sq i)).S) fun i => (split_eq (sq i)).1.symm
  exact hK.phFactors (fun i => (split (sq i)).factors) hM
    (SmoothSplit.splitP sq hn hs hq hqs).snd ((Small.const X 2).mul hqs)
    (fun i => (split (sq i)).support) hx hy

theorem phSmooth (hK : PField X K) (sq : ∀ i, Square (n i) (a i) (q i) (d i))
    (hn : P X n) (hs : Small X n) (hq : P X q) (hqs : Small X q)
    (hx : P X x) (hy : P X y)
    (hxS : ∀ i, x i ^ Square.smooth (n i) (q i) = 1)
    (hyS : ∀ i, y i ^ Square.smooth (n i) (q i) = 1) :
    P X (fun i => Report.ph _ (sq i).factors (x i) (y i)) := by
  apply (hK.phTrial sq hn hs hq hqs hx hy).congr
  intro i
  exact Report.Valid.unique
    (Report.ph_correct (split (sq i)).factors
      (by rw [(split_eq (sq i)).1,hxS]) (by rw [(split_eq (sq i)).1,hyS]))
    (Report.ph_correct _ (hxS i) (hyS i))

theorem ph (hK : PField X K) (sq : ∀ i, Square (n i) (a i) (q i) (d i))
    (hn : P X n) (hs : Small X n) (hq : P X q) (hqs : Small X q)
    (hx : P X x) (hy : P X y)
    (hxM : ∀ i, x i ^ (2^n i-1) = 1) (hyM : ∀ i, y i ^ (2^n i-1) = 1) :
    P X (fun i => Report.ph _ (sq i).factors
      (x i ^ Square.remaining (n i) (q i)) (y i ^ Square.remaining (n i) (q i))) := by
  have hL := SmoothSplit.remaining sq hn hs hq hqs
  exact hK.phSmooth sq hn hs hq hqs (hK.pow hx hL) (hK.pow hy hL)
    (fun i => by rw [← pow_mul,Nat.mul_comm,(sq i).smooth_mul,hxM])
    (fun i => by rw [← pow_mul,Nat.mul_comm,(sq i).smooth_mul,hyM])

end PField

open BinaryTwo.Parameters (q square)

theorem Params.smoothReport [∀ i, Fintype (K i)] (p : Params X n)
    (hK : PField X K) (hx : P X x) (hy : P X y)
    (hL : ∀ i, Square.remaining (n i) (q (2*n i)) = 1)
    (hcard : ∀ i, Fintype.card (K i) = 2^n i)
    (hx0 : ∀ i, x i ≠ 0) (hy0 : ∀ i, y i ≠ 0) :
    P X (fun i => (square (by have := p.four i; omega : 2 ≤ n i)).smoothReport (x i) (y i)) := by
  have sq := fun i => square (by have := p.four i; omega : 2 ≤ n i)
  have ht := hK.ph sq p.degree p.small p.cardinal p.qsmall hx hy
    (fun i => by rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one _ (hx0 i))
    (fun i => by rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one _ (hy0 i))
  apply ht.congr
  intro i
  rw [hL,pow_one,pow_one]
  rfl

end BinaryPT
