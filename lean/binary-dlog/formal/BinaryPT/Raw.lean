import BinaryPT.Algorithm
import BinaryPT.Arithmetic
import BinaryPT.SemanticsMachine

/-!
# Raw bit strings

Concatenate the coefficient vectors of the modulus, base and target,
least significant coefficient first in each block. There are no headers,
separators, lengths, witnesses or fields supplied with this input. The
degree is recovered from the total length. A bad total length is detected
by the vector length checks of the existing validation code.
-/

namespace BinaryPT

open StackVM
open BinaryCircle.BinaryInput (WellFormed)

namespace Raw

def unpack (v : Bits) : Word := v.map fun b => decide (b = 1)

def pack (w : Word) : Bits := w.map fun b => if b then 1 else 0

def message (cs xs ys : Bits) : Word := unpack (cs ++ (xs ++ ys))

def request (w : Word) : Request :=
  let v := pack w
  let n := (v.length - 1) / 3
  let rem := v.drop (n+1)
  ⟨n, v.take (n+1), rem.take n, rem.drop n⟩

def solve (w : Word) := (request w).answer

def result (w : Word) : Word := (output (solve w)).bits

theorem pack_unpack (v : Bits) : pack (unpack v) = v := by
  induction v with
  | nil => rfl
  | cons b bs ih =>
    have : b = 0 ∨ b = 1 := by
      have h := ZMod.val_lt b
      rcases (show b.val = 0 ∨ b.val = 1 by omega) with hb|hb
      · left
        exact ZMod.val_injective _ (hb.trans (by decide))
      · right
        exact ZMod.val_injective _ (hb.trans (by decide))
    change (if decide (b = 1) then (1 : ZMod 2) else 0) :: pack (unpack bs) = _
    rw [ih]
    rcases this with rfl|rfl <;> simp

theorem unpack_pack (w : Word) : unpack (pack w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> exact congrArg (List.cons _) ih

theorem encode_pack (w : Word) : encode w = encode (pack w) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> exact congrArg (Tree.pair _) ih

theorem length (cs xs ys : Bits) :
    (message cs xs ys).length = cs.length + (xs.length + ys.length) := by
  simp [message, unpack]

theorem length_valid {n : ℕ} {cs xs ys : Bits} (h : WellFormed n cs xs ys) :
    (message cs xs ys).length = 3*n + 1 := by
  rw [length, h.length, h.xlength, h.ylength]
  omega

theorem request_message {n : ℕ} {cs xs ys : Bits}
    (hc : cs.length = n+1) (hx : xs.length = n) (hy : ys.length = n) :
    request (message cs xs ys) = ⟨n,cs,xs,ys⟩ := by
  have hn : ((cs ++ (xs ++ ys)).length - 1) / 3 = n := by
    rw [List.length_append, List.length_append, hc, hx, hy]
    omega
  simp only [message, request, pack_unpack, hn]
  have h₁ : (cs ++ (xs ++ ys)).take (n+1) = cs := by
    rw [← hc, List.take_left]
  have h₂ : (cs ++ (xs ++ ys)).drop (n+1) = xs ++ ys := by
    rw [← hc, List.drop_left]
  rw [h₁, h₂, ← hx, List.take_left, List.drop_left]

theorem solve_message {n : ℕ} {cs xs ys : Bits}
    (hc : cs.length = n+1) (hx : xs.length = n) (hy : ys.length = n) :
    solve (message cs xs ys) = BinarySecant.run n cs xs ys := by
  rw [solve, request_message hc hx hy]
  rfl

theorem reconstruct (w : Word) :
    message (request w).cs (request w).xs (request w).ys = w := by
  simp only [message, request, List.take_append_drop, unpack_pack]

theorem domain (w : Word) :
    (solve w).isSome = true ↔
      ∃ n cs xs ys, WellFormed n cs xs ys ∧ w = message cs xs ys := by
  constructor
  · intro h
    exact ⟨_,_,_,_,BinaryCM.run_domain.mp
      (show (BinarySecant.run (request w).n (request w).cs (request w).xs
        (request w).ys).isSome = true from h), (reconstruct w).symm⟩
  · rintro ⟨_,_,_,_,h,rfl⟩
    rw [solve_message h.length h.xlength h.ylength]
    exact BinaryCM.run_domain.mpr h

theorem computed : P (fun w : Word => encode w) solve := by
  let X := fun w : Word => encode w
  have hv : P X pack := (P.input X).of_encode encode_pack
  have one := P.const X (1 : ℕ)
  have hn := (hv.length.nsub one).ndiv (P.const X 3)
  have rem := hv.drop (hn.nadd one)
  have hs : Sub Request.word X request :=
    (hn.pair ((hv.take (hn.nadd one)).pair ((rem.take hn).pair (rem.drop hn)))).raw
  have hu : P Request.word Request.answer := Algorithm.uniform
  have hv' := hu.pull hs
  exact hv'

theorem stackEncoded :
    ∃ m : Machine, ∃ k : ℕ, ∀ w : Word,
      m.Runs (io (encode w).bits []) (io (result w) []) (((encode w).width+2)^k) :=
  computed.stackMachine arithmetic

end Raw
end BinaryPT

