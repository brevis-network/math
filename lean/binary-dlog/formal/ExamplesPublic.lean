import BinarySecant.Universal

/-!
# Raw binary inputs through degree forty

The i-th bit of each integer is the coefficient of X^i. Each row is
evaluated by the public entry point and checked against a known order
and either an exponent or nonmembership. These inputs exercise the
smooth branch. They do not require the large secant matrix.
-/

namespace ExamplesPublic

open BinaryCircle.BinaryInput (Bits check)

def coeff (d x : ℕ) : Bits :=
  (List.range d).map (fun i => if x.testBit i then 1 else 0)

def trial (n f x y : ℕ) :=
  let m := coeff (n+1) f
  let g := coeff n x
  let h := coeff n y
  (BinarySecant.run n m g h).map fun r => (r.period,r.answer,check n m g h r)

def confirm (n f x y p : ℕ) (k : Option ℕ) : IO Unit := do
  let result := trial n f x y
  if result == some (p,k,true) then
    IO.println (repr (n,f,x,y,p,k))
  else
    throw (IO.userError s!"unexpected result {repr (n,f,x,y,result)}")

#eval confirm 8 285 2 65 255 (some 191)
#eval confirm 8 285 8 2 85 none
#eval confirm 16 65581 2 59544 65535 (some 41353)
#eval confirm 16 65581 8 2 21845 none
#eval confirm 20 1048585 2 524292 1048575 (some 1048574)
#eval confirm 40 1099511627833 2 309594906617 1099511627775 (some 507)

end ExamplesPublic
