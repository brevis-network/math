import DLog.PairShellNode
import DLog.PairReference

/-!
# A complete reference implementation of the paired search

This specialization evaluates each full-column-rank rational lattice by a
finite direct enumeration. The correctness result is unconditional at every
prime. Direct enumeration comes with no fast running-time guarantee.
-/

namespace DLog.PairShellReference

open DLog.PairReference (evaluator)
open DLog.PairPrimes (dim)

variable {p : ℕ} (g h : (ZMod p)ˣ)

def positive : BallFourier.Evaluator := PairShellNode.positive evaluator

def run : ℕ × Option ℕ := BallFourier.run g h (dim p) positive

def solve : Option ℕ := PairShellNode.solve g h evaluator

theorem run_answer : (run g h).2 = solve g h := rfl

theorem run_eq [Fact p.Prime] : run g h = BallLift.run g h :=
  PairShellNode.run_eq (PairShellNode.accurate_of_correct PairReference.correct)

theorem solve_correct [Fact p.Prime] :
    match solve g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  PairShellNode.solve_correct g h PairReference.correct

theorem solve_eq_none_iff [Fact p.Prime] :
    solve g h = none ↔ h ∉ Subgroup.zpowers g := by
  have hh := solve_correct g h
  cases he : solve g h with
  | none =>
    rw [he] at hh
    exact iff_of_true rfl hh
  | some i =>
    rw [he] at hh
    have hs : g ^ i = h := hh.1
    have hm : h ∈ Subgroup.zpowers g := hs ▸ Subgroup.npow_mem_zpowers g i
    exact iff_of_false (by simp) fun hx => hx hm

theorem solve_eq_some_iff [Fact p.Prime] (i : ℕ) :
    solve g h = some i ↔ IsLeast {j : ℕ | g ^ j = h} i := by
  have hh := solve_correct g h
  cases he : solve g h with
  | none =>
    rw [he] at hh
    refine iff_of_false (by simp) fun hi => ?_
    have hs : g ^ i = h := hi.1
    exact hh (hs ▸ Subgroup.npow_mem_zpowers g i)
  | some j =>
    rw [he] at hh
    exact ⟨fun hs => Option.some.inj hs ▸ hh, fun hi => congrArg some (IsLeast.unique hh hi)⟩

end DLog.PairShellReference
