import QuantPT.PriceMove
import QuantPT.PriceSpecial

/-!
# Bounds for elaborated program constructors

Each definition gets one grade function per active field and a theorem
quantifying over grades for its input fields. At applications we reuse
these theorems by ordinary function application. The Lean kernel checks
every definition and theorem. No evaluation of the input machine is used.
-/

namespace Pricer
open Lean Meta BinaryPT BinaryPT.Price.Guard

structure Rule where
  name : Name
  arity : Nat
  inputs : Array Shape
  output : Shape
  functions : Array Expr
  deriving Inhabited

structure State where
  rules : NameMap Rule := {}
  stack : List Name := []
  deriving Inhabited

abbrev Cell := IO.Ref State
abbrev Pay := Frame → Expr → M Packet
abbrev Derive := Name → M Rule

def ruleName (n : Name) := (`Pricer.Rules).append n

def operation (pay : Pay) (f : Frame) (x : Expr) (op cost : Name) (ys : Array Expr)
    (prog : Bool) : M Packet := do
  let ps ← ys.mapM (pay f)
  let ds := ps.flatMap (·.ds)
  let d := if cost == Name.anonymous then ds[0]! else app cost ds
  return ⟨x,if prog then .prog else .num,#[d],app op (ys ++ ds ++ ps.map (·.pf))⟩

def numeral (x : Expr) : M Packet := do
  let mut r := 0
  while r < 6 do
    let bound := mkNatLit (2^r)
    if ← isDefEq x bound then break
    if ← isDefEq x nilFee then break
    if ← isDefEq (app ``Nat.ble #[x,bound]) (mkConst ``Bool.true) then break
    r := r+1
  let h ← mkDecideProof (← mkAppM ``LE.le #[x,mkNatLit (2^r)])
  return ⟨x,.num,#[mkNatLit r],app ``literal #[x,mkNatLit r,h]⟩

def arguments (pay : Pay) (f : Frame) (ys : Array Expr) (ss : Array Shape) :
    M (Array Expr × Array Expr) := do
  let mut ds := #[]
  let mut hs := #[]
  for y in ys, s in ss do
    if !s.active then continue
    let p ← pay f y
    unless p.s == s do throwError "Shape mismatch at {y}, got {repr p.s}, expected {repr s}"
    ds := ds ++ p.ds
    hs := hs.push p.pf
  return (ds,hs)

def invoke (pay : Pay) (f : Frame) (p : Packet) (ys : Array Expr) : M Packet := do
  if ys.isEmpty then return p
  unless p.s == .fn do throwError "Extra arguments at non-callable {p.x}"
  let argShapes ← withApplications p.x fun xs ts _ _ => do
    unless xs.size == ys.size do throwError "Arity {xs.size} vs {ys.size} at {p.x}"
    return ts
  let (ds,hs) ← arguments pay f ys argShapes
  let z := mkAppN p.x ys
  return ⟨z,← shape z,p.ds.map (mkAppN · ds),mkAppN p.pf (ys ++ ds ++ hs)⟩

def makeFn (pay : Pay) (f : Frame) (x : Expr) : M Packet :=
  withApplications x fun ys yt z zs => do
    withVars (← gradeTypes ys yt) fun ds => do
      withVars (← assumptions ys yt ds) fun hy => do
        let sub ← enter f ys yt ds hy
        if ys.size == 1 && ds.isEmpty then
          let pr ← inferType ys[0]!
          if pr.isAppOfArity ``Eq 3 && pr.getAppArgs[0]!.isConstOf ``Op &&
              pr.getAppArgs[1]!.isConst && pr.getAppArgs[2]!.isConst &&
              pr.getAppArgs[1]! != pr.getAppArgs[2]! then
            let neg := app ``noPow #[pr.getAppArgs[1]!,← mkEqRefl (mkConst ``Bool.false)]
            let costs := (← grades z zs).map fun _ => nilFee
            let goal ← rel z zs costs
            let h ← mkLambdaFVars ys (← mkFalseElim goal (mkApp neg ys[0]!))
            return ⟨x,.fn,costs,h⟩
          if z.headBeta.getAppFn.isConstOf ``Fin.casesOn then
            let mut terms := #[]
            for j in [``j0,``j1,``j2,``j3] do
              let row ← withTransparency .default (whnf (mkApp x (mkConst j)))
              terms := terms.push (← pay sub row)
            let a := terms[0]!.ds
            let b := terms[1]!.ds
            let c := terms[2]!.ds
            let d := terms[3]!.ds
            let idx := Array.range a.size
            let out := idx.map fun j => join4 a[j]! b[j]! c[j]! d[j]!
            let cases ← mkLambdaFVars ys (← rel z zs out)
            let mut children := #[]
            for i in [:4] do
              let hs := idx.map fun j => below4 a[j]! b[j]! c[j]! d[j]! i
              children := children.push (← widen terms[i]! out hs)
            return ⟨x,.fn,out,app ``four (#[cases] ++ children)⟩
        let p ← pay sub z
        let h ← mkLambdaFVars (ys ++ ds ++ hy) p.pf
        return ⟨x,.fn,← p.ds.mapM (mkLambdaFVars ds ·),h⟩

def fromRule (pay : Pay) (f : Frame) (r : Rule) (x : Expr) (xs : Array Expr) :
    M Packet := do
  if xs.size < r.arity then return ← makeFn pay f x
  let ys := xs.extract 0 r.arity
  let (ds,hs) ← arguments pay f ys r.inputs
  let target := mkAppN x.getAppFn ys
  let p := ⟨target,r.output,r.functions.map (fun fn => (mkAppN fn ds).headBeta),app r.name (ys ++ ds ++ hs)⟩
  invoke pay f p (xs.extract r.arity xs.size)

def casesPacket (pay : Pay) (f : Frame) (x : Expr) (n : Name) (xs : Array Expr) :
    M Packet := do
  unless xs.size == 5 do throwError "Case arity in {x}"
  let typ := if n == ``PSigma.casesOn then ``PSigma else ``Prod
  let eqn := if n == ``PSigma.casesOn then ``psigmaCases else ``prodCases
  let y := mkApp2 xs[4]! (mkProj typ 0 xs[3]!) (mkProj typ 1 xs[3]!)
  let p ← pay f y
  let h := mkAppN (mkConst eqn x.getAppFn.constLevels!) xs
  p.swap x h

def constructorPacket (pay : Pay) (f : Frame) (x : Expr) (c : ConstructorVal)
    (xs : Array Expr) : M Packet := do
  let s ← shape x
  let .obj _ fs := s | throwError "Not a graded constructor {c.name} at {x}"
  let (ds,hs) ← arguments pay f (xs.extract c.numParams xs.size) fs
  return ⟨x,s,ds,← introAnd hs.toList⟩

def primitive? (pay : Pay) (f : Frame) (x : Expr) (n : Name) (xs : Array Expr) :
    M (Option Packet) := do
  if n == ``OfNat.ofNat then return some (← numeral x)
  if n == ``P.congr then
    let p ← pay f xs[xs.size-2]!
    return some ⟨x,cert,p.ds,app ``congrRule (xs ++ p.ds ++ #[p.pf])⟩
  if n == ``PSigma.casesOn || n == ``Prod.casesOn then
    return some (← casesPacket pay f x n xs)
  if n == ``Prog.prim then return some ⟨x,.prog,#[nilFee],app ``prim #[xs[0]!]⟩
  if n == ``Prog.seq then return some (← operation pay f x ``seq ``bump xs true)
  if n == ``Prog.pair then return some (← operation pay f x ``pair ``bump xs true)
  if n == ``Prog.branch then return some (← operation pay f x ``branch ``fork xs true)
  if n == ``Prog.loop then return some (← operation pay f x ``loop ``fork xs true)
  if n == ``Nat.size then return some (← operation pay f x ``size .anonymous xs false)
  if n == ``HAdd.hAdd then return some (← operation pay f x ``add ``bump (xs.extract 4 6) false)
  if n == ``HMul.hMul then return some (← operation pay f x ``mul ``BinaryPT.Price.Guard.total (xs.extract 4 6) false)
  if n == ``Max.max then return some (← operation pay f x ``maximum ``peak (xs.extract 2 4) false)
  return none

def calculate (pay : Pay) (derive : Derive) (f : Frame) (x : Expr) : M Packet := do
  let x := x.consumeMData.headBeta
  if x.isFVar then return ← fetch f x
  if x.isLambda then return ← makeFn pay f x
  if x.isLet then
    let v := x.letValue!
    return ← pay f (x.letBody!.instantiate1 v)
  if x.isLit then return ← numeral x
  let head := x.getAppFn
  let xs := x.getAppArgs
  if head.isLambda then
    let y := head.beta xs
    if y == x then throwError "Stuck reduction at {x}"
    return ← pay f y
  if head.isFVar then return ← invoke pay f (← fetch f head) xs
  if head.isLet || head.isMData then
    let y := if head.isLet then head.letBody!.instantiate1 head.letValue! else head.consumeMData
    return ← pay f (mkAppN y xs)
  if let .proj _ i parent := head then
    let p ← pay f parent
    return ← invoke pay f (← p.proj head i) xs
  let some n := head.constName? | throwError "Unsupported head {head}, full term {x}"
  if let some p ← primitive? pay f x n xs then return p
  if let some pr := (← getEnv).getProjectionFnInfo? n then
    let arg := xs[pr.numParams]!
    let p ← pay f arg
    let fst := mkAppN head (xs.extract 0 (pr.numParams+1))
    return ← invoke pay f (← p.proj fst pr.i) (xs.extract (pr.numParams+1) xs.size)
  if let .ctorInfo c ← getConstInfo n then return ← constructorPacket pay f x c xs
  if n == ``id then return ← invoke pay f (← pay f xs[1]!) (xs.extract 2 xs.size)
  unless n.toString.contains "BinaryPT" do throwError "Unsupported application {n} in {x}"
  let r ← derive n
  fromRule pay f r x xs


def proveRule (pay : Pay) (n : Name) : M Rule := do
  let c ← getConstInfo n
  let some body := c.value? | throwError "Missing body for {n}"
  unless c.levelParams.isEmpty do throwError "Universe parameter in {n}"
  let name := ruleName n
  forallTelescope c.type fun xs _ => do
    let shapes ← xs.mapM fun x => shape x
    let x := mkAppN (mkConst n) xs
    let s ← shape x
    if n == ``Op.small_size then return ⟨``opCost,xs.size,shapes,s,#[mkConst ``arithmeticCost]⟩
    unless s.active do throwError "Inactive result for {n} : {← inferType x}"
    withVars (← gradeTypes xs shapes) fun ds => do
      withVars (← assumptions xs shapes ds) fun hs => do
        let f ← enter {} xs shapes ds hs
        let p ← pay f (mkAppN body xs)
        unless p.s == s do throwError "Mismatched result in {n}: {repr p.s} ≠ {repr s}"
        let mut funcs := #[]
        -- Give later definitions greater unfolding priority. This keeps
        -- equality checking local even for records with many projections.
        let counter := (← getEnv).constants.map₂.toList.length
        for cost in p.ds, i in [:p.ds.size] do
          let fn := Name.str ((`Grade).append n) ("out" ++ toString i)
          -- Each component may ignore most of a record. Erase precisely
          -- those formal arguments that are absent from the cost expression.
          let used := ds.filter (cost.containsFVar ·.fvarId!)
          let val ← mkLambdaFVars used cost
          if val.hasFVar then throwError "Input-dependent cost at {n}.{i}: {val}"
          let ty ← inferType val
          addDecl (.defnDecl {name:=fn, type:=ty, value:=val, hints:=.regular (counter+1000).toUInt32,
                              safety:=.safe, levelParams:=[]})
          funcs := funcs.push (← mkLambdaFVars ds (mkAppN (mkConst fn) used))
        let tgt ← rel x s (funcs.map fun fn => (mkAppN fn ds).headBeta)
        let params := xs ++ ds ++ hs
        let value ← mkLambdaFVars params p.pf
        let type ← mkForallFVars params tgt
        addDecl (.thmDecl {name, value, type, levelParams:=[]})
        logInfo m!"Proved {n} with {p.ds.size} output fields"
        return ⟨name,xs.size,shapes,s,funcs⟩

mutual
partial def evaluate (cell : Cell) (f : Frame) (x : Expr) : M Packet :=
  calculate (evaluate cell) (prove cell) f x

partial def prove (cell : Cell) (n : Name) : M Rule := do
  let st ← cell.get
  if let some r := st.rules.get? n then return r
  if st.stack.contains n then throwError "Recursive call to {n}"
  cell.modify fun st => {st with stack:=n::st.stack}
  let r ← try proveRule (evaluate cell) n
    catch ex => throwError "While deriving {n}:\n{ex.toMessageData}"
  cell.modify fun st => {st with stack:=st.stack.tail,rules:=st.rules.insert n r}
  return r
end

def prices (ns : List Name) : M Unit := do
  let c ← IO.mkRef ({} : State)
  for n in ns do
    let _ ← prove c n
  logInfo m!"Rules used, including the finite arithmetic case analysis: {(← c.get).rules.size}"

end Pricer
