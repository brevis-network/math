import BinaryPT.SmoothSplit
import BinaryPT.Integer

/-!
# Recovering a report from modular exponents

Both the linear congruence and the CRT use binary integer arithmetic.
The negative branches still compute the period.
-/

namespace BinaryPT.P

open BinaryHermite (Report)
open BinaryLog (solveLinear bezoutExponent)

variable {I : Type} {X : I → Tree} {m a b : I → ℕ}
    {r t : I → Report} {o : I → Option ℕ}

theorem reportMk (hm : P X m) (ho : P X o) :
    P X (fun i => Report.mk (m i) (o i)) :=
  hm.pair ho

theorem reportPeriod (hr : P X r) : P X (fun i => (r i).period) :=
  hr.raw.left

theorem reportAnswer (hr : P X r) : P X (fun i => (r i).answer) :=
  hr.raw.right

theorem bezout (hm : P X m) (ha : P X a) (hb : P X b) :
    P X (fun i => bezoutExponent (m i) (a i) (b i)) :=
  (((ha.gcdA hm).imul (hb.ndiv (ha.gcd hm)).intCast).imod hm.intCast).itoNat

theorem linearCongruence (hm : P X m) (ha : P X a) (hb : P X b) :
    P X (fun i => solveLinear (m i) (a i) (b i)) :=
  ((ha.gcd hm).ndvd hb).ite ((hm.bezout ha hb).nmod (hm.ndiv (ha.gcd hm))).some
    (P.const X (Option.none : Option ℕ))

theorem fromLogs (hm : P X m) (ha : P X a) (hb : P X b) :
    P X (fun i => Report.fromLogs (m i) (a i) (b i)) :=
  (hm.ndiv (hm.gcd ha)).reportMk (hm.linearCongruence ha hb)

theorem reportMerge (hr : P X r) (ht : P X t) :
    P X (fun i => Report.merge (r i) (t i)) := by
  have hp := hr.reportPeriod
  have hq := ht.reportPeriod
  apply (hp.nmul hq).reportMk
  have hc : P X (fun i => decide ((r i).period.Coprime (t i).period)) :=
    ((hp.gcd hq).eq (P.const X 1)).congr fun _ => by simp [Nat.Coprime]
  apply hc.boolCases
  · intro J Y σ h hh
    have hcop := fun j => of_decide_eq_true (hh j)
    have hu := hr.reportAnswer.pull h
    have hv := ht.reportAnswer.pull h
    have hz := P.const Y 0
    have hw := (hp.pull h).chineseRemainder (hq.pull h) (hu.getD hz) (hv.getD hz) hcop
    apply ((hu.isSome.band hv.isSome).bite hw.some (P.const Y (Option.none : Option ℕ))).congr
    intro j
    simp only [dif_pos (hcop j)]
    cases (r (σ j)).answer <;> cases (t (σ j)).answer <;> rfl
  · intro J Y σ _ hh
    apply (P.const Y (Option.none : Option ℕ)).congr
    intro j
    simp only [dif_neg (of_decide_eq_false (hh j))]

end BinaryPT.P
