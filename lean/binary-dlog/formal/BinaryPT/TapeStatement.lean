import BinaryPT.Stack
import BinaryPT.TapeControl

/-!
# The time bound on Mathlib's deterministic one-tape machine

Input and output are ordinary words over two distinct nonblank symbols.
The runtime measures literal applications of Turing.TM0.step. The head
starts at the initial symbol and returns to the beginning of the output.
Both infinite blank tails are part of the required final configuration.
-/

namespace BinaryPT

open Turing SingleTape StackVM
open BinaryCircle.BinaryInput (WellFormed check)
open BinaryTwo.Synthetic (poly)
open BinaryHermite (Report)

/-- The tape alphabet is a fixed finite set. Only two symbols are used
in the external representation. -/
theorem alphabet :
    Finite Column ∧ Function.Injective embed ∧ ∀ b, embed b ≠ default :=
  ⟨inferInstance,embed_injective,embed_ne_default⟩

/-- The machine must execute exactly j consecutive transitions for some
j within budget. Its next transition must be undefined. -/
def ComputesWithin {Λ : Type} [Inhabited Λ] (M : TM0.Machine Column Λ)
    (w v : Word) (time : ℕ) : Prop :=
  ∃ j ≤ time, ∃ q : Λ,
    (fun z : Option (TM0.Cfg Column Λ) => z.bind (TM0.step M))^[j]
      (some (TM0.init (w.map embed))) = some ⟨q,Tape.mk₁ (v.map embed)⟩ ∧
    TM0.step M ⟨q,Tape.mk₁ (v.map embed)⟩ = none

theorem ComputesWithin.mono {Λ : Type} [Inhabited Λ] {M : TM0.Machine Column Λ}
    {w v : Word} {b c : ℕ} (h : ComputesWithin M w v b) (hbc : b ≤ c) :
    ComputesWithin M w v c := by
  obtain ⟨j,hj,hq⟩ := h
  exact ⟨j,hj.trans hbc,hq⟩

/-- A fixed transition table on a finite state space computes the
entire binary function within a polynomial in the raw input length. -/
def OneTape : Prop :=
  ∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine Column Λ) (k : ℕ),
    Finite Λ ∧ ∀ w : Word, ComputesWithin M w (Raw.result w) ((w.length + 2)^k)

theorem OneTape.answer (h : OneTape) :
    ∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine Column Λ) (k : ℕ),
      Finite Λ ∧ ∀ (n : ℕ) (cs xs ys : Bits),
      WellFormed n cs xs ys →
      let g := AdjoinRoot.mk (poly cs) (poly xs)
      let t := AdjoinRoot.mk (poly cs) (poly ys)
      ∃ r : Report,
        ComputesWithin M (Raw.message cs xs ys) (output (some r)).bits ((n+2)^k) ∧
        BinarySecant.run n cs xs ys = some r ∧
        check n cs xs ys r = true ∧ r.period = orderOf g ∧
        (match r.answer with
         | some j => g^j = t ∧ ∀ l : ℕ, g^l = t → j ≤ l
         | none => (¬∃ j : ℕ, g^j = t) ∧ g^r.period=1 ∧ t^r.period ≠ 1) := by
  obtain ⟨Λ,hi,M,k,hf,hm⟩ := h
  refine ⟨Λ,hi,M,3*k,hf,fun _ cs xs ys hw => ?_⟩
  obtain ⟨r,hr,hh⟩ := Raw.correct hw
  have hs := (hm (Raw.message cs xs ys)).mono (Raw.degree_bound hw k)
  rw [hr] at hs
  exact ⟨r,hs,hh⟩

namespace Raw

/-- Invalid words have a separate output. A valid report contains the
period followed by an optional exponent. Numbers are self-delimiting
little-endian digit strings. -/
@[simp] theorem invalid_code : (output none).bits = [false,false] := rfl

theorem negative_code (p : ℕ) :
    (output (some ⟨p,none⟩)).bits =
    [false,true,false,true] ++ Tree.digits p.bits ++ [false,false,false,false] := by
  simp [Tree.bits,Tree.digits,List.append_assoc]

theorem positive_code (p j : ℕ) :
    (output (some ⟨p,some j⟩)).bits =
    [false,true,false,true] ++ Tree.digits p.bits ++ [false,true] ++
      Tree.digits j.bits ++ [false,false,false,false] := by
  simp [Tree.bits,Tree.digits,List.append_assoc]

end Raw
end BinaryPT

