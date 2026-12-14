import BinaryCircle.Sparsity
import BinaryCircle.Cached

/-!
# Executable checks for fixed-width circle elimination

These small fixtures test repeated indices, prime-power cuts, the
trivial modulus, and failure when no primitive projection exists.
The last fixture is a synthetic incidence table. It checks coincident
fiber points and a circle concentrated at a single label.
-/

namespace ExamplesCircle

open BinaryCircle BinaryLog.Linear

/-- Constrain the auxiliary coordinate to zero, and impose one more
equation a·x + b·y = 0. Both equations occur twice. -/
def probe (m a b : ℕ) :
    List (ZMod m) × List (ZMod m) × Bool × ℕ × ℕ × ℕ :=
  let R : Bool → Vec m (Unit ⊕ Bool) := fun t j =>
    match t,j with
    | false,.inl _ => 1
    | false,_ => 0
    | true,.inl _ => 0
    | true,.inr false => a
    | true,.inr true => b
  let rows := [false,true,true,false]
  let cols := [(),()]
  let ops := [true,false,true]
  let ks := Stream.keys cols ops
  let result := Stream.run R rows cols ops
  let selected := Stream.selected R rows cols ops
  (ks.map result.1, [false,true].map result.2,
    BinaryHecke.OddSolve.accepts R rows result, selected.1,
    Stream.changes R (standard m ks) rows,
    (Stream.basisColumns R rows cols ops).length)

/-- The projection is certified although none of its coordinates is
a unit. Repeated labels do not enlarge the matrix. -/
def checkComposite (m a b : ℕ) : Bool :=
  let (z,_,ok,k,u,c) := probe m a b
  ok && k == 1 && u == 2 && c == 3 && z.all (fun x => x.val.gcd m != 1)

#eval probe 6 3 2
#eval probe 12 4 3
#eval probe 35 7 5
#guard checkComposite 6 3 2
#guard checkComposite 12 4 3
#guard checkComposite 35 7 5
#guard (let (_,_,ok,k,u,c) := probe 1 2 3; ok && k == 1 && u == 0 && c == 3)
#guard (let (_,_,ok,k,u,c) := probe 24 0 0; ok && k == 1 && u == 1 && c == 3)

/-- A nonzero function column alone cannot certify the scalar block. -/
def rejectsZeroProjection : Bool :=
  let R : Unit → Vec 12 (Unit ⊕ Unit) := fun _ => Sum.elim (fun _ => 0) (fun _ => 1)
  let y := Stream.run R [()] [()] [()]
  let t := Stream.selected R [()] [()] [()]
  !BinaryHecke.OddSolve.accepts R [()] y && t.1 == 12

#guard rejectsZeroProjection

/-- With one twist label the repeated fiber forces p = 2d on each
copy. The plane equation is 5p = 4d modulo 6. The other projective
labels are unconstrained and need not have a unique solution. -/
def artificial : Data (ZMod 1) (ZMod 1) (Fin 17) (Fin 5) (ZMod 6) where
  ι := AddMonoidHom.id _
  σ := AddMonoidHom.id _
  tr := 0
  inj := fun _ _ h => h
  invol := fun _ => rfl
  fixed := fun t => ⟨fun _ => ⟨t,rfl⟩, fun _ => rfl⟩
  tr_spec := fun _ => Subsingleton.elim _ _
  A := 0
  b := fun _ => 0
  χ := fun _ => 1
  label := fun _ _ => 0
  pair := fun _ _ => (0,0)
  mult := fun _ _ _ _ x => if x = 0 then 5 else 0

def circle : ZMod 6 × ZMod 6 × ZMod 6 × Bool × ℕ × ℕ × ℕ :=
  let ts : List (ZMod 1) := [0]
  let xs := List.finRange 17
  let is := List.finRange 5
  let rs := BinaryCircle.Matrix.rows ts ts is
  let a := artificial.fastRun ts ts xs is
  (a.1 (.inr 0), a.1 (.inl (false,0)), a.1 (.inl (true,0)),
   BinaryHecke.OddSolve.accepts artificial.matrix rs a, artificial.updateCount ts ts xs is,
   rs.length, (BinaryCircle.Matrix.columns ts xs).length)

#eval circle
#guard (let (d,x,y,ok,u,r,c) := circle
        ok && d.val.gcd 6 == 1 && x == 2*d && y == 2*d && u == 2 && r == 53 && c == 35)

/- The stored-row backend must reproduce the same projected entry. -/
#guard (let ts : List (ZMod 1) := [0]
        artificial.cachedSolve ts ts (List.finRange 17) (List.finRange 5) 0 == circle.1)

end ExamplesCircle
