import BinaryPT.Raw
import BinaryPT.PackWord

/-!
# The deterministic binary stack machine on raw coefficient bits

The same machine works on every input word. It either rejects the word
or returns the exact period and the canonical answer. A run bounds the
number of local transitions, not the number of operations on integers.
-/

namespace BinaryPT

open StackVM
open BinaryCircle.BinaryInput (WellFormed check)
open BinaryTwo.Synthetic (poly)
open BinaryHermite (Report)

namespace Raw

theorem width (w : Word) : (encode w).width ≤ 3*w.length + 1 := by
  rw [encode_pack]
  have h := (bits_width (pack w)).2
  simpa only [pack,List.length_map] using h

/-- A total function on all binary words, with a uniform polynomial time
bound and a fixed input and output convention. -/
theorem stack :
    ∃ m : Machine, ∃ k : ℕ, ∀ w : Word,
      m.Runs (io w []) (io (result w) []) ((w.length+2)^k) := by
  obtain ⟨m,k,hm⟩ := stackEncoded
  have hd := ((PolyBound.const 6).mul .id).add (.const 3)
  have ht := (((PolyBound.const 3).mul .id).add (.const 3)).pow k
  obtain ⟨d,h⟩ := hd.add ht
  refine ⟨PackWord.machine.seq m,d,fun w => ?_⟩
  apply ((PackWord.runs w).seq (hm w)).mono
  apply le_trans _ (h w.length)
  exact Nat.add_le_add le_rfl (Nat.pow_le_pow_left (by have := width w; omega) k)

theorem reject (w : Word) : result w = [false,false] ↔
    ¬∃ n cs xs ys, WellFormed n cs xs ys ∧ w = message cs xs ys := by
  rw [← domain]
  change (output (solve w)).bits = (output none).bits ↔ _
  rw [Tree.bits_injective.eq_iff,output_injective.eq_iff]
  cases solve w <;> simp

theorem unique : Function.Injective (fun o => (output o).bits) :=
  Tree.bits_injective.comp output_injective

/-- Correctness directly over the polynomial quotient. -/
theorem correct {n : ℕ} {cs xs ys : Bits} (h : WellFormed n cs xs ys) :
    let g := AdjoinRoot.mk (poly cs) (poly xs)
    let t := AdjoinRoot.mk (poly cs) (poly ys)
    ∃ r : Report, result (message cs xs ys) = (output (some r)).bits ∧
      BinarySecant.run n cs xs ys = some r ∧
      check n cs xs ys r = true ∧ r.period = orderOf g ∧
      (match r.answer with
       | some j => g^j = t ∧ ∀ l : ℕ, g^l = t → j ≤ l
       | none => (¬∃ j : ℕ, g^j = t) ∧ g^r.period=1 ∧ t^r.period ≠ 1) := by
  obtain ⟨r,hr,hs⟩ := BinaryCM.discrete_logarithm h.length h.monic h.degree
    h.irreducible h.xlength h.xnonzero h.ylength h.ynonzero
  exact ⟨r,by rw [result,solve_message h.length h.xlength h.ylength,hr],hr,hs⟩

theorem degree_bound {n : ℕ} {cs xs ys : Bits} (h : WellFormed n cs xs ys) (k : ℕ) :
    ((message cs xs ys).length + 2)^k ≤ (n+2)^(3*k) := by
  rw [pow_mul, length_valid h]
  apply Nat.pow_le_pow_left
  rw [show 3 = 1+2 from rfl, pow_add, pow_one]
  have hl : 2^2 ≤ (n+2)^2 := Nat.pow_le_pow_left (by omega) _
  exact le_trans (by omega) (Nat.mul_le_mul_left _ hl)

end Raw

/-- An explicit local-transition formulation. The exponent, the
controller and its transition table are independent of the instance. -/
theorem stack_discrete_logarithm :
    ∃ m : Machine, ∃ k : ℕ, ∀ (n : ℕ) (cs xs ys : Bits),
      WellFormed n cs xs ys →
      let g := AdjoinRoot.mk (poly cs) (poly xs)
      let t := AdjoinRoot.mk (poly cs) (poly ys)
      ∃ r : Report,
        m.step^[((n+2)^k)] (some m.start, io (Raw.message cs xs ys) []) =
          (none, io (output (some r)).bits []) ∧
        r.period = orderOf g ∧
        (match r.answer with
         | some j => g^j = t ∧ ∀ l : ℕ, g^l = t → j ≤ l
         | none => (¬∃ j : ℕ, g^j = t) ∧ g^r.period=1 ∧ t^r.period ≠ 1) := by
  obtain ⟨m,k,hm⟩ := Raw.stack
  refine ⟨m,3*k,fun _ cs xs ys h => ?_⟩
  obtain ⟨r,hr,_,_,hh⟩ := Raw.correct h
  have hs := ((hm (Raw.message cs xs ys)).mono (Raw.degree_bound h k)).iterate
  rw [hr] at hs
  exact ⟨r,hs,hh⟩

end BinaryPT

