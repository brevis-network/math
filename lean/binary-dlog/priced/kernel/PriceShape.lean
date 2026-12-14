import QuantPT.PriceRules
import Lean

/-!
# Types of the obligations synthesized by the proof generator

We associate a separate natural number with each numerical or program
field. For a function each output bound is a function of all the input
bounds. These functions and their correctness proofs are ordinary Lean
declarations. None of the bounds depend on a particular input word.
-/

namespace Pricer
open Lean Meta BinaryPT
open BinaryPT.Price.Guard

abbrev M := MetaM

inductive Shape where
  | ignore
  | num
  | prog
  | obj (name : Name) (fields : Array Shape)
  | fn
  deriving BEq, Inhabited, Repr

def Shape.active : Shape → Bool
  | .ignore => false
  | _ => true

def ps (a b : Shape) := Shape.obj ``PSigma #[a,b]
def small := ps .num .ignore
def cert := ps .prog small

def object (n : Name) : Bool :=
  [``PField,``PGeoInput,``PChoices,``PGeometry,``PPlan,``Params,``Plane.JetData].contains n

def funAlias (n : Name) : Bool :=
  [``PF,``PF₂,``PFOnList].contains n || n.toString.endsWith ".RowData"

partial def active (t : Expr) : Bool := Id.run do
  let t := t.consumeMData
  if t.isForall then return active t.bindingBody!
  let some n := t.getAppFn.constName? | return false
  if funAlias n || object n then return true
  if n == ``autoParam then return active (t.getAppArgs[0]!)
  if n == ``Prod then return t.getAppArgs.any active
  return [``P,``BinaryPT.Small,``Bounded,``BinaryPT.Sub,``Uniform,``CurveBranch.tables,``PSigma].contains n

partial def recognize (e t : Expr) (atomic : Bool := true) : M Shape := do
  let t := t.consumeMData
  if t.isForall then return if active t then .fn else .ignore
  let some n := t.getAppFn.constName? | return .ignore
  if atomic && n == ``Nat then return .num
  if atomic && n == ``Prog then return .prog
  if n == ``autoParam then return ← recognize e t.getAppArgs[0]! atomic
  if n == ``P || n == ``BinaryPT.Sub || n == ``Uniform then return cert
  if n == ``BinaryPT.Small || n == ``Bounded then return small
  if funAlias n then return .fn
  if n == ``CurveBranch.tables then
    let some a ← unfoldDefinition? t true | throwError "Cannot reduce {n}"
    return ← recognize e a
  if n == ``PSigma || n == ``Prod || object n then
    let env ← getEnv
    let size := if object n then (getStructureFields env n).size else 2
    let mut fields := #[]
    for i in [:size] do
      let x := mkProj n i e
      fields := fields.push (← recognize x (← inferType x) (n == ``PSigma))
    return if fields.any Shape.active then .obj n fields else .ignore
  return .ignore

def shape (x : Expr) (atomic : Bool := true) : M Shape := do recognize x (← inferType x) atomic

def app (n : Name) (xs : Array Expr) : Expr := mkAppN (mkConst n) xs
def nat := mkConst ``Nat
def nilFee := mkNatLit 0

def conjunction (xs : List Expr) : Expr :=
  match xs with
  | [] => mkConst ``True
  | [x] => x
  | x::ys => app ``And #[x,conjunction ys]

def introAnd (xs : List Expr) : M Expr :=
  match xs with
  | [] => pure (mkConst ``True.intro)
  | [x] => pure x
  | x::ys => do mkAppM ``And.intro #[x,← introAnd ys]

def parts (xs : Array Shape) (p : Expr) : M (Array Expr) := do
  let mut count := (xs.filter Shape.active).size
  let mut ys := #[]
  let mut q := p
  for s in xs do
    if s == .ignore then ys := ys.push (mkConst ``True.intro)
    else
      count := count - 1
      if count == 0 then ys := ys.push q
      else
        ys := ys.push (← mkAppM ``And.left #[q])
        q ← mkAppM ``And.right #[q]
  return ys

def withVars {α} [Inhabited α] (tys : Array Expr) (f : Array Expr → M α) : M α :=
  withLocalDecls (tys.map fun ty => (`h, .default,fun _ => pure ty)) f

def withApplications {α} (x : Expr)
    (k : Array Expr → Array Shape → Expr → Shape → M α) : M α := do
  forallTelescopeReducing (← inferType x) fun ys _ => do
    if ys.isEmpty then throwError "Function has no arguments: {x}"
    let yt ← ys.mapM (fun y => shape y false)
    let z := mkAppN x ys
    k ys yt z (← shape z)


/-- A function has one grade function for each active result field. -/
partial def grades (x : Expr) (s : Shape) : M (Array Expr) := do
  match s with
  | .ignore => return #[]
  | .num | .prog => return #[nat]
  | .obj n fs =>
    let mut ys := #[]
    for i in [:fs.size] do
      if fs[i]!.active then ys := ys ++ (← grades (mkProj n i x) fs[i]!)
    return ys
  | .fn =>
    withApplications x fun ys yt z zs => do
      let mut args := #[]
      for y in ys, t in yt do
        if t.active then args := args ++ (← grades y t)
      let out ← grades z zs
      return out.map fun r => args.foldr (fun a b => Lean.mkForall `r .default a b) r

def gradeTypes (xs : Array Expr) (ss : Array Shape) : M (Array Expr) := do
  let mut ds := #[]
  for x in xs, s in ss do
    if s.active then ds := ds ++ (← grades x s)
  return ds

def splitGrades (xs : Array Expr) (ss : Array Shape) (ds : Array Expr) :
    M (Array (Array Expr)) := do
  let mut r := #[]
  let mut j := 0
  for x in xs, s in ss do
    let next := j+(← grades x s).size
    r := r.push (ds.extract j next)
    j := next
  unless j == ds.size do throwError "Expected {j} grades, obtained {ds.size}"
  return r

def fields (x : Expr) (n : Name) (fs : Array Shape) : Array Expr := Id.run do
  let mut xs := #[]
  for i in [:fs.size] do xs := xs.push (mkProj n i x)
  return xs

mutual

partial def rel (x : Expr) (s : Shape) (ds : Array Expr) : M Expr := do
  match s with
  | .ignore => return mkConst ``True
  | .num => return app ``number #[x,ds[0]!]
  | .prog => return app ``code #[x,ds[0]!]
  | .obj n fs => return conjunction (← assumptions (fields x n fs) fs ds).toList
  | .fn =>
    withApplications x fun ys yt z zs => do
      withVars (← gradeTypes ys yt) fun args => do
        let hy ← assumptions ys yt args
        let goal ← rel z zs (ds.map (mkAppN · args))
        let out := hy.foldr (fun a r => Lean.mkForall `a .default a (r.liftLooseBVars 0 1)) goal
        mkForallFVars (ys ++ args) out

partial def assumptions (xs : Array Expr) (ss : Array Shape) (ds : Array Expr) :
    M (Array Expr) := do
  let mut ls := #[]
  for x in xs, s in ss, d in ← splitGrades xs ss ds do
    if s.active then ls := ls.push (← rel x s d)
  return ls

end

end Pricer
