import DLog.SmallField

/-!
Run all inputs, a single row, or one pair with, respectively,

    lake env lean --run RunSmall.lean
    lake env lean --run RunSmall.lean 2
    lake env lean --run RunSmall.lean 2 4

This optional numerical test is intentionally slower than Examples.lean.
The reference powers are used only after computing the solver output.
-/

open DLog.SmallField
open DLog.ShortTheta (keys visits)

private def units5 : List U :=
  [1, ZMod.unitOfCoprime 2 (by decide), ZMod.unitOfCoprime 3 (by decide),
    ZMod.unitOfCoprime 4 (by decide)]

private def matches5 (g h : U) (i : ℕ) : Bool := decide (g ^ i = h)

private def checkInput (g h : U) : IO Unit := do
  let (z, ans) := DLog.SmallField.run g h
  let refCount := ((List.range 3).filter (matches5 g h)).length
  let refAns := (List.range 4).find? (matches5 g h)
  unless z == refCount && ans == refAns do
    throw (IO.userError "count or discrete logarithm mismatch")
  let Q := query g h
  let ns := primes.map (fun r => (keys Q r).card)
  let used := (primes.map (visits Q)).sum
  let result := match ans with
    | none => "none"
    | some e => toString e
  IO.println s!"{g.val.val} {h.val.val} {z} {result} {used} {ns.sum} {ns}"

def main (args : List String) : IO Unit := do
  let filterInput := fun a x => a == toString (x : U).val.val
  let gs := match args with
    | a :: _ => units5.filter (filterInput a)
    | [] => units5
  let hs := match args with
    | [_,b] => units5.filter (filterInput b)
    | _ => units5
  if gs.isEmpty || hs.isEmpty || args.length > 2 then
    throw (IO.userError "expected at most two arguments, each in 1..4")
  IO.println "g h C(3) least visits theta per-prime"
  for g in gs do
    for h in hs do
      checkInput g h
