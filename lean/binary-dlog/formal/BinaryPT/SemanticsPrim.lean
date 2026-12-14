import BinaryPT.SemanticsCompiled

/-!
# Structural primitive instructions on binary stacks

A projection on a leaf returns the encoding of zero. The projection
routines handle this case explicitly. Literal bits are part of the
program's finite control.
-/

namespace BinaryPT.StackVM

open Machine

def pairHead (v : View) : Bool := v.main == (some false, some true)

theorem pairHead_pair (x y : Tree) (s a : Word) :
    pairHead (observe (io ((Tree.pair x y).bits ++ s) a)) = true := rfl

theorem pairHead_num (n : ℕ) (s a : Word) :
    pairHead (observe (io ((Tree.num n).bits ++ s) a)) = false := by
  rw [Tree.bits]
  cases n.bits <;> rfl

def replaceTree (y : Tree) : Machine := discard.seq (pushWord y.bits)

theorem replaceTree_runs (x y : Tree) (s a : Word) :
    (replaceTree y).Runs (io (x.bits ++ s) a) (io (y.bits ++ s) a)
      (moveCost x + (2 * y.width + 1)) := by
  rw [← Tree.bits_length]
  exact (discard_runs x s a).seq (pushWord_runs _ _ _)

def projectLeft : Machine :=
  branch pairHead (unpairTag.seq (stash.seq (discard.seq restore))) (replaceTree (.num 0))

def projectRight : Machine :=
  branch pairHead (unpairTag.seq discard) (replaceTree (.num 0))

def pairCheck : Machine :=
  branch pairHead (replaceTree (.num 1)) (replaceTree (.num 0))

namespace Implements

/-- Linear primitive implementations fit the input-output convention even
at the smallest encodings. -/
theorem linear {p : Prim} {m : Machine} (h : ∀ (x : Tree) (s a : Word),
    m.Runs (io (x.bits ++ s) a) (io ((p.act x).bits ++ s) a)
      (64 * (x.width + (p.act x).width + 2))) : Implements p := by
  refine ⟨m, 7, fun x s a => (h x s a).mono ?_⟩
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul_right _ (show 2^6 ≤ _ from Nat.pow_le_pow_left (by omega) _)

theorem copy : Implements .copy := by
  refine linear (m := atom (fun _ => idle)) ?_
  intro x s a
  exact (atom_runs (fun _ => idle) _).mono (by omega)

theorem lit (y : Tree) : Implements (.lit y) := by
  refine linear (m := replaceTree y) ?_
  intro x s a
  exact (replaceTree_runs x y s a).mono (by simp only [Prim.act, moveCost]; omega)

theorem left : Implements .left := by
  refine linear (m := projectLeft) ?_
  rintro (n | ⟨x, y⟩) s a
  · have h := Runs.no (a := unpairTag.seq (stash.seq (discard.seq restore)))
      (pairHead_num n s a) (replaceTree_runs (.num n) (.num 0) s a)
    exact h.mono (by simp only [moveCost, Tree.width, Nat.size_zero]; omega)
  · have h := Runs.yes (b := replaceTree (.num 0)) (pairHead_pair x y s a)
      ((unpairTag_runs x y s a).seq ((stash_runs x (y.bits ++ s) a).seq
        ((discard_runs y s (x.bits ++ a)).seq (restore_runs x s a))))
    exact h.mono (by simp only [moveCost, Tree.width]; omega)

theorem right : Implements .right := by
  refine linear (m := projectRight) ?_
  rintro (n | ⟨x, y⟩) s a
  · have h := Runs.no (a := unpairTag.seq discard) (pairHead_num n s a)
      (replaceTree_runs (.num n) (.num 0) s a)
    exact h.mono (by simp only [moveCost, Tree.width, Nat.size_zero]; omega)
  · have h := Runs.yes (b := replaceTree (.num 0)) (pairHead_pair x y s a)
      ((unpairTag_runs x y s a).seq (discard_runs x (y.bits ++ s) a))
    exact h.mono (by simp only [moveCost, Tree.width]; omega)

theorem isPair : Implements .isPair := by
  refine linear (m := pairCheck) ?_
  rintro (n | ⟨x, y⟩) s a
  · have h := Runs.no (a := replaceTree (.num 1)) (pairHead_num n s a)
      (replaceTree_runs (.num n) (.num 0) s a)
    exact h.mono (by simp only [moveCost, Tree.width, Nat.size_zero]; omega)
  · have h := Runs.yes (b := replaceTree (.num 0)) (pairHead_pair x y s a)
      (replaceTree_runs (.pair x y) (.num 1) s a)
    exact h.mono (by simp only [moveCost, Tree.width, Nat.size_one]; omega)

end Implements
end BinaryPT.StackVM
