import QuantPT.PriceShape

/-! # Proof terms for projections, equality transports and finite alternatives -/

namespace Pricer
open Lean Meta BinaryPT.Price.Guard

structure Packet where
  x : Expr
  s : Shape
  ds : Array Expr
  pf : Expr
  deriving Inhabited

abbrev Frame := FVarIdMap Packet

def enter (f : Frame) (xs : Array Expr) (ss : Array Shape) (ds hs : Array Expr) :
    M Frame := do
  let mut r := f
  let mut i := 0
  for x in xs, s in ss, d in ← splitGrades xs ss ds do
    if !s.active then continue
    r := r.insert x.fvarId! ⟨x,s,d,hs[i]!⟩
    i := i+1
  if i != hs.size then throwError "Unexpected number of bound arguments"
  return r

def fetch (f : Frame) (x : Expr) : M Packet := do
  let some p := f.get? x.fvarId! | throwError "Unpriced variable {x} : {← inferType x}"
  return p

def Packet.swap (p : Packet) (x h : Expr) : M Packet := do
  let ty ← inferType x
  let g ← withLocalDeclD `x ty fun x' => do
    mkLambdaFVars #[x'] (← rel x' p.s p.ds)
  let v ← getLevel ty
  let h' := mkAppN (mkConst ``congrArg [v,.succ .zero]) #[ty,mkSort .zero,x,p.x,g,h]
  let result := mkAppN (mkConst ``Eq.mpr [.zero]) #[mkApp g x,mkApp g p.x,h',p.pf]
  return {p with x, pf := result}

def Packet.proj (p : Packet) (x : Expr) (i : Nat) : M Packet := do
  let .obj n fs := p.s | throwError "Projection {i} on a non-structure in {x}"
  unless fs[i]!.active do throwError "Unexpected use of ignored field {i} of {p.x}"
  let ps ← parts fs p.pf
  let gs ← splitGrades (fields p.x n fs) fs p.ds
  return ⟨x,fs[i]!,gs[i]!,ps[i]!⟩

def join (x y : Expr) := app ``peak #[x,y]

def join4 (a b c d : Expr) := join (join a b) (join c d)

def below4 (a b c d : Expr) (i : Nat) : Expr :=
  let u := if i < 2 then #[a,b] else #[c,d]
  let z := u[i%2]!
  let l := if i%2 == 0 then ``le_peak_left else ``le_peak_right
  let r := if i < 2 then ``le_peak_left else ``le_peak_right
  app ``Nat.le_trans #[z,join u[0]! u[1]!,join4 a b c d,
                      app l u,app r #[join a b,join c d]]

partial def widen (p : Packet) (out hs : Array Expr) : M Expr := do
  match p.s with
  | .ignore => return mkConst ``True.intro
  | .num | .prog =>
    let rule := if p.s == .num then ``n_weaken else ``c_weaken
    return app rule #[p.x,p.ds[0]!,out[0]!,hs[0]!,p.pf]
  | .obj n fs =>
    let xs := fields p.x n fs
    let gs ← splitGrades xs fs out
    let qs ← splitGrades xs fs hs
    let mut pf := #[]
    for i in [:fs.size] do
      if fs[i]!.active then
        pf := pf.push (← widen (← p.proj xs[i]! i) gs[i]! qs[i]!)
    introAnd pf.toList
  | .fn => throwError "Unexpected function in a four-way result"

end Pricer
