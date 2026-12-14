import BinaryLog

/-!
# Executable checks for the final integer step and the group interface

The first test compares the least-solution routine with direct search.
The second tests only the generic group code. It substitutes a finite
test list for the reconstruction stage. The characteristic-two decoder
itself is specified in theorems and uses mathematical choice to select a
solution of an explicit linear system.
-/

open BinaryLog

private def congruences (limit : ℕ) : Bool := Id.run do
  for m in [1:limit + 1] do
    for a in [0:m] do
      for b in [0:m] do
        let expected := (List.range m).find? fun x => a * x % m == b
        if solveLinear m a b != expected then return false
  return true

-- To exercise the projection step in a small ordinary group, use the
-- subgroups of orders 15 and 5 modulo 31. Here 9 has order 15, and
-- 9^3 = 16 has order 5.
private def bases (i : Fin 2) : ZMod 31 := if i = 0 then 9 else 9 ^ 7
private def logs (i : Fin 2) : ℕ := if i = 0 then 1 else 2

-- Test fixture only. Three of four masks include the correct answer
-- together with a deliberately incorrect second candidate.
private def lists (t : Fin 2 → ZMod 31) (i : Fin 4) : Finset (ZMod 15) :=
  if i = 0 then {0}
  else
    match (List.range 15).find? (fun j => 9 ^ j == t 0) with
    | none => ∅
    | some j => {(j : ZMod 15), (j : ZMod 15) + i.val}

private def groupCheck : Bool := Id.run do
  for a in [0:5] do
    for b in [0:5] do
      let g := (16 : ZMod 31) ^ a
      let h := (16 : ZMod 31) ^ b
      let expected := (List.range 5).find? fun x => g ^ x == h
      if solveWithAdvice bases lists 5 3 logs g h != expected then return false
  return true

#guard solveLinear 15 3 12 == some 4
#guard solveLinear 15 3 8 == none
#guard solveLinear 255 0 1 == none
#guard solveLinear 255 0 0 == some 0
#guard solveLinear 1 0 0 == some 0
#guard congruences 128
#guard groupCheck
