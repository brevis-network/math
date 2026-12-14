import BinaryPT.Public
import BinaryCM.Main

/-!
# Typed views of a public binary input

One legal task carries just the chosen input quotient and two nonzero
elements. Its observable tree is exactly the four public quantities.
This permits reindexing any computation on legal encodings to the task
family. Intermediate choices of models or roots can vary as long as the
period and least-exponent specification is satisfied.
-/

namespace BinaryPT

open BinaryCircle BinaryHermite
open BinaryHermite.Square (remaining)
open BinaryTwo.Parameters (q size_input square)

/-- The typed index for a legal coefficient-list input. -/
structure Task where
  n : ℕ
  M : BinaryInput.Modulus n
  x : M.Extension
  y : M.Extension
  hx : x ≠ 0
  hy : y ≠ 0

namespace Task

abbrev G (i : Task) := i.M.Extension

def raw (i : Task) : Request :=
  ⟨i.n,i.M.cs,BinaryInput.bits (M:=i.M) i.x,BinaryInput.bits (M:=i.M) i.y⟩

def word (i : Task) : Tree := i.raw.word

def answer (i : Task) : Option Report := BinarySecant.handle i.n i.M i.x i.y

theorem card (i : Task) : Nat.card i.G = 2^i.n := BinaryInput.card i.M

theorem valid (i : Task) :
    BinaryInput.WellFormed i.raw.n i.raw.cs i.raw.xs i.raw.ys :=
  BinaryInput.wellFormed_iff.mpr ⟨i.M,i.x,i.y,rfl,rfl,i.hx,rfl,i.hy⟩

theorem width (i : Task) : i.n ≤ i.word.width ∧ i.word.width ≤ 10*(i.n+1) :=
  input_width_valid i.valid.length i.valid.xlength i.valid.ylength

theorem run (i : Task) : BinarySecant.run i.raw.n i.raw.cs i.raw.xs i.raw.ys = i.answer :=
  BinaryInput.run_bits _ i.M i.x i.y i.hx i.hy

theorem answer_iff (i : Task) (r : Report) : i.answer = some r ↔ Report.Valid i.x i.y r := by
  exact (BinarySecant.solve_iff (SmallField.present i.M) i.card i.x i.y i.hx i.hy r).trans (and_iff_right (BinaryCM.ready i.n))

theorem answer_eq (i : Task) (r : Report) (h : Report.Valid i.x i.y r) : i.answer = some r :=
  (i.answer_iff r).mpr h

theorem exists_report (i : Task) : ∃ r, i.answer = some r ∧ Report.Valid i.x i.y r :=
  BinarySecant.complete (SmallField.present i.M) i.card i.x i.y i.hx i.hy (BinaryCM.ready i.n)

/-- Parameters of the large branch. -/
def L (i : Task) : ℕ := remaining i.n (q (2*i.n))

def smooth (i : Task) : ℕ := Square.smooth i.n (q (2*i.n))

abbrev Tiny := {i : Task // i.n < 4}
abbrev Standard := {i : Task // 4 ≤ i.n}
abbrev Large := {i : Task // 4 ≤ i.n ∧ 1 < i.L}
abbrev Smooth := {i : Task // 4 ≤ i.n ∧ i.L = 1}

def largeWord (i : Large) : Tree := i.val.word
def smoothWord (i : Smooth) : Tree := i.val.word
def tinyWord (i : Tiny) : Tree := i.val.word

theorem Large.size (i : Large) : BinaryTwo.Size (2*i.val.n) (BinaryTwo.Parameters.s (2*i.val.n)) := size_input i.property.1
theorem Large.square (i : Large) : Square i.val.n (BinaryTwo.Parameters.k (2*i.val.n)) (q (2*i.val.n)) (2*i.val.n) := BinaryTwo.Parameters.square
  (le_trans (by decide : 2 ≤ 4) i.property.1)

end Task

namespace Request

def Valid (i : Request) : Prop := BinaryInput.WellFormed i.n i.cs i.xs i.ys

def answer (i : Request) : Option Report := BinarySecant.run i.n i.cs i.xs i.ys

theorem raw_exists (i : Request) (hi : i.Valid) : ∃ t : Task, t.raw = i := by
  obtain ⟨n,cs,xs,ys⟩ := i
  change BinaryInput.WellFormed n cs xs ys at hi
  obtain ⟨M,x,y,rfl,rfl,hx,rfl,hy⟩ := BinaryInput.wellFormed_iff.mp hi
  exact ⟨⟨n,M,x,y,hx,hy⟩,rfl⟩

theorem reject (i : Request) (hi : ¬i.Valid) : i.answer = none :=
  BinaryInput.reject hi (BinarySecant.handle i.n)

theorem answer_of_task (t : Task) : t.raw.answer = t.answer := t.run

end Request

end BinaryPT
