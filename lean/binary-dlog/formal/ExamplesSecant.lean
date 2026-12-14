import BinarySecant.Universal
import BinarySecant.ProjectedLookup
import BinarySecant.Active

/-!
# Executable checks for the single-chart projection

This finite incidence table is synthetic. On the chosen chart, the
fiber equations force p = 2v(-2t) and the plane equations are then
redundant. Odd scalar coordinates are free subject to symmetry.
The omitted chart would force 4v(0) = 0. Over Z/35 it would kill
the entire requested projection while leaving primitive solutions
on the auxiliary columns. This distinguishes both implementation
choices even if the underlying elimination returns a different basis.
-/

namespace ExamplesSecant

open BinarySecant BinarySecant.Projected

abbrev T := ZMod 6
abbrev R := ZMod 35

def data : BinaryCircle.Data T T Unit Unit R where
  ι := AddMonoidHom.id _
  σ := AddMonoidHom.id _
  tr := AddMonoidHom.id _ + AddMonoidHom.id _
  inj := fun _ _ h => h
  invol := fun _ => rfl
  fixed := fun t => ⟨fun _ => ⟨t,rfl⟩, fun _ => rfl⟩
  tr_spec := fun _ => rfl
  A := 0
  b := fun _ => 0
  χ := fun _ => 1
  label := fun _ _ => ()
  pair := fun a _ => (a,0)
  mult := fun j _ _ _ _ => if j then 2 else 0

def ts : List T := [0,1,2,3,4,5]

def js := activeList ts

/-- Report the projected labels, computed values, and matrix dimensions. -/
def probe : List T × List R × ℕ × ℕ :=
  let y := solve data index ts ts [()] [()] js
  (js.map index, js.map y, (rows ts ts [()] js).length,
    (BinaryCircle.Stream.keys (auxiliary ts [()]) js).length)

#eval probe

#guard (let (labels,values,r,c) := probe
        labels.length == 2 && labels.contains 2 && labels.contains 4 &&
          values.length == 2 && values.all (fun x => x.val.gcd 35 == 1) &&
          values.all (fun x => some x == values.head?) && r == 20 && c == 9)

/- Repeated output positions may refer to the very same scalar. -/
#guard (let y := solve data (fun _ : Bool => 4) ts ts [()] [()] [false,true,false]
        y true == y false && (y true).val.gcd 35 == 1)

/-- A solution supported on the odd coordinates is primitive on
the full scalar list, yet contributes nothing to the projection. -/
def oddOnly (x : T) : R := if x.val % 2 = 0 then 0 else 1

#guard (let y := vector index oddOnly (fun _ => 0)
        (rows ts ts [()] js).all (fun r => matrix data index r ⬝ᵥ y == 0) &&
        (oddOnly 1).val.gcd 35 == 1 && js.all (fun i => y (.inr i) == 0))

/- Retaining both charts yields a primitive full scalar solution
with zero active projection. -/
#guard (let y := data.cachedSolve ts ts [()] [()]
        js.all (fun i => y (index i) == 0) && ts.any (fun t => y t != 0))

/- The two copied coordinates occupy the last two positions. -/
def lookupLengths := js.map (lookupCost data index ts ts [()] [()] js)

#eval lookupLengths
#guard lookupLengths == [8,9]

/- The stored-row arithmetic schedule for this particular ordering. -/
#eval work data index ts ts [()] [()] js

end ExamplesSecant

namespace ExamplesSecant.Input

open BinaryCircle.BinaryInput (Bits)

/-- Execute the actual public entry on the coefficient vectors. -/
def inspect (n : ℕ) (f x y : Bits) :=
  (BinarySecant.run n f x y).map fun r =>
    (r.period,r.answer,BinaryCircle.BinaryInput.check n f x y r)

#eval inspect 1 [1,1] [1] [1]
#eval inspect 4 [1,1,0,0,1] [0,1,0,0] [1,1,0,1]
#eval inspect 4 [1,1,0,0,1] [0,0,0,1] [0,1,0,0]

#guard inspect 1 [1,1] [1] [1] == some (1,some 0,true)
#guard inspect 4 [1,1,0,0,1] [0,1,0,0] [1,1,0,1] == some (15,some 7,true)
#guard inspect 4 [1,1,0,0,1] [0,0,0,1] [0,1,0,0] == some (5,none,true)
#guard inspect 4 [1,0,0,0,1] [0,1,0,0] [1,1,0,1] == none
#guard inspect 4 [1,1,0,0,1] [0,0,0,0] [1,1,0,1] == none
#guard inspect 4 [1,1,0,0,1] [0,1,0] [1,1,0,1] == none

end ExamplesSecant.Input
