import BinaryPT.SemanticsEq
import BinaryPT.SemanticsLoop

/-!
# From bounded programs to bounded binary-stack executions

The compiler consumes implementations of the arithmetic primitives.
Its conclusion counts single local steps. It does not rely on the
fourth-power charging convention of the high-level interpreter.
-/

namespace BinaryPT

namespace StackVM

theorem Arithmetic.prim (h : Arithmetic) (p : Prim) : Implements p := by
  cases p with
  | copy => exact .copy
  | lit t => exact .lit t
  | left => exact .left
  | right => exact .right
  | isPair => exact .isPair
  | width => exact h.1
  | eq => exact .eq
  | op o => exact h.2 o

/-- Every program has a fixed finite controller once arithmetic has been
implemented on binary stacks. -/
theorem Compiled.all (h : Arithmetic) (p : Prog) : Compiled p := by
  induction p with
  | prim p => exact .prim (h.prim p)
  | pair _ _ ha hb => exact .pair ha hb
  | seq _ _ ha hb => exact .seq ha hb
  | branch _ _ _ hc ha hb => exact .branch hc ha hb
  | loop _ _ _ hc ha hb => exact .loop hc ha hb (h.2 .add) (h.2 .lt)

/-- The compiled controller agrees with the deterministic tree evaluator
on every certified input. The cap is used only to specify a time bound. -/
theorem Compiled.agrees {p : Prog} (h : Compiled p) :
    ∃ m : Machine, ∃ k : ℕ, ∀ {B : ℕ} {x y : Tree}, Run B p x y → ∀ s a : Word,
      m.step^[((B+2)^k)] (some m.start, io (x.bits ++ s) a) =
        (none, io ((p.eval x).out.bits ++ s) a) := by
  obtain ⟨m, k, hm⟩ := h
  refine ⟨m, k, fun hrun s a => ?_⟩
  rw [hrun.eval_out]
  exact (hm hrun s a).iterate

end StackVM

namespace P

open StackVM

variable {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)] {v : ∀ i, A i}

/-- Uniform compilation with preserved caller suffixes. -/
theorem stackMachineSuffix (h : P X v) (har : Arithmetic) :
    ∃ m : Machine, ∃ k : ℕ, ∀ i, ∀ s a : Word,
      m.Runs (io ((X i).bits ++ s) a) (io ((encode (v i)).bits ++ s) a)
        (((X i).width + 2)^k) := by
  obtain ⟨p, k, hp⟩ := h
  obtain ⟨m, d, hm⟩ := Compiled.all har p
  obtain ⟨e, he⟩ := ((PolyBound.cap k).add (.const 2)).pow d
  exact ⟨m, e, fun i s a => (hm (hp i) s a).mono (he _)⟩

/-- Uniform compilation with initially and finally empty auxiliary stacks. -/
theorem stackMachine (h : P X v) (har : Arithmetic) :
    ∃ m : Machine, ∃ k : ℕ, ∀ i,
      m.Runs (io (X i).bits []) (io (encode (v i)).bits []) (((X i).width + 2)^k) := by
  obtain ⟨m, k, hm⟩ := h.stackMachineSuffix har
  refine ⟨m, k, fun i => ?_⟩
  simpa only [List.append_nil] using hm i [] []

/-- A literal iterate of the deterministic local transition function
reaches the halted output within a polynomial of the input bit length.
Halting is absorbing, so excess steps leave the output unchanged. -/
theorem stackSteps (h : P X v) (har : Arithmetic) :
    ∃ m : Machine, ∃ k : ℕ, ∀ i,
      m.step^[(((X i).bits.length + 2)^k)] (some m.start, io (X i).bits []) =
        (none, io (encode (v i)).bits []) := by
  obtain ⟨m, k, hm⟩ := h.stackMachine har
  refine ⟨m, k, fun i => ?_⟩
  have hlen : (X i).width + 2 ≤ (X i).bits.length + 2 := by rw [Tree.bits_length]; omega
  exact ((hm i).mono (Nat.pow_le_pow_left hlen k)).iterate

end P
end BinaryPT
