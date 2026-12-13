import PairedPrimeField

/-! Timing is outside the proof. The version 1 paired solver uses the certified
finite prefix branch here. The last test uses the separate rank-one
lattice calculation on a single pair. -/

namespace Timing

structure Job where
  p : Nat
  g : Nat
  h : Nat
  expected : Option Nat

def jobs : List Job := [
  ⟨5, 2, 4, some 2⟩, ⟨7, 2, 4, some 2⟩, ⟨7, 2, 3, none⟩,
  ⟨11, 2, 7, some 7⟩, ⟨11, 3, 5, some 3⟩, ⟨13, 2, 7, some 11⟩,
  ⟨13, 3, 2, none⟩, ⟨23, 2, 12, some 10⟩, ⟨23, 2, 9, some 5⟩]

def label : Option Nat → String
  | none => "none"
  | some i => toString i

@[noinline] def once (j : Job) : Option Nat := PairedPrimeFieldAnswer.solve j.p j.g j.h

def generic (j : Job) (rounds reps : Nat) : IO Unit := do
  let radix := DLog.BallSearch.ballBase (Nat.clog 2 j.p)
  unless radix == 1 do throw (IO.userError "unexpected generic branch")
  let live ← IO.mkRef j
  unless once (← live.get) == j.expected do throw (IO.userError "warm-up failed")
  for r in [:rounds] do
    let mut validCount := 0
    let start ← IO.monoNanosNow
    for _ in [:reps] do
      let job ← live.get
      let value := once job
      if value == job.expected then validCount := validCount+1
    let stop ← IO.monoNanosNow
    unless validCount == reps do throw (IO.userError "direct-prefix mismatch")
    IO.println s!"prefix,{j.p},{j.g},{j.h},{label j.expected},{r+1},{reps},{stop-start}"

@[noinline] def rankOne (g h : (ZMod 5)ˣ) := DLog.SmallField.run g h

def small : IO Unit := do
  let g := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)
  let h := ZMod.unitOfCoprime 4 (by decide : Nat.Coprime 4 5)
  let live ← IO.mkRef (g, h)
  let start ← IO.monoNanosNow
  let pair ← live.get
  let (z, ans) := rankOne pair.1 pair.2
  let stop ← IO.monoNanosNow
  unless z == 1 && ans == some 2 do throw (IO.userError "lattice mismatch")
  IO.println s!"rank1,5,2,4,{label ans},1,1,{stop-start}"

end Timing

def main (args : List String) : IO Unit := do
  IO.println "branch,p,g,h,answer,batch,reps,wall_ns"
  match args with
  | ["prefix"] => for j in Timing.jobs do Timing.generic j 9 256
  | ["rank1"] => Timing.small
  | _ => throw (IO.userError "specify prefix or rank1")
