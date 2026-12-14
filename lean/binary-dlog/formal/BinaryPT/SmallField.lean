import BinaryPT.Rabin
import BinaryCircle.SmallField

/-!
# Deterministic search for small binary field presentations

The enumeration requires a numerical bound on the number of candidates.
Computing a single candidate only requires a numerical bound on its degree.
-/

namespace BinaryPT.P

open BinaryCircle.SmallField

variable {I : Type} {X : I → Tree} {d j : I → ℕ}

theorem smallFieldCandidate (hd : P X d) (hs : Small X d) (hj : P X j) :
    P X (fun i => candidate (d i) (j i)) := by
  unfold candidate
  apply hd.succ.ofFn hs.succ
  intro J Y σ h k hk
  have hb : Small Y (fun t => (k t).val) :=
    (hs.pull h).mono fun t => Nat.le_of_lt_succ (k t).isLt
  have two := P.const Y 2
  have digit := two.znatCast (((hj.pull h).ndiv (two.npow hk.finVal hb)).nmod two)
  refine ((hk.finVal.nlt (hd.pull h)).ite digit (P.const Y (1 : ZMod 2))).congr ?_
  intro t
  simp only [BinaryLog.Radix.unpack, dite_eq_ite]

private theorem find_scan (d i t : ℕ) :
    ((List.range' i t).find? (accept d)).getD 0 = scan d i t := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [List.range'_succ, scan]
    split
    next h => rw [List.find?_cons_of_pos h, Option.getD_some]
    next h => rw [List.find?_cons_of_neg h, ih]

theorem smallFieldIndex (hd : P X d) (hs : Small X (fun i => 2 ^ d i)) :
    P X (fun i => index (d i)) := by
  have hsd : Small X d := hs.mono fun _ => Nat.lt_two_pow_self.le
  have ht := (P.const X 2).npow hd hsd
  have hlist := (P.const X 0).range' ht hs
  refine ((hlist.find? (p := fun i => accept (d i)) ?_).getD (P.const X 0)).congr
    fun _ => find_scan _ _ _
  intro J Y σ h k _ hk
  exact ((hd.pull h).smallFieldCandidate (hsd.pull h) hk).binaryRabin

/-- Select exactly the first polynomial of the canonical binary presentation. -/
theorem smallFieldFirst (hd : P X d) (hs : Small X (fun i => 2 ^ d i)) :
    P X (fun i => first (d i)) :=
  hd.smallFieldCandidate (hs.mono fun _ => Nat.lt_two_pow_self.le) (hd.smallFieldIndex hs)

end BinaryPT.P
