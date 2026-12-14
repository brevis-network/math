import QuantPT.Explicit
open Lean

abbrev Cache := Std.HashMap Expr Nat
abbrev M := StateT Cache IO

partial def dump (h : IO.FS.Handle) (e : Expr) : M Nat := do
  if let some k := (← get)[e]? then return k
  let s ← match e with
    | .const n _ => pure s!"C {n}"
    | .bvar i => pure s!"V {i}"
    | .app .. => do
      let f ← dump h e.getAppFn
      let xs ← e.getAppArgs.mapM (dump h)
      pure <| s!"A {f} " ++ String.intercalate " " (xs.toList.map toString)
    | .lam _ _ b _ => do pure s!"L {← dump h b}"
    | .letE _ _ v b _ => do pure s!"Z {← dump h v} {← dump h b}"
    | .proj _ i b => do pure s!"P {i} {← dump h b}"
    | .mdata _ b => do return ← dump h b
    | .lit (.natVal n) => pure s!"N {n}"
    | _ => pure "T"
  let k := (← get).size
  modify fun m => m.insert e k
  h.putStrLn s
  return k

partial def shape (e : Expr) : String :=
  if e.isForall then "@" ++ (shape e.bindingBody!).dropPrefix "@"
  else match e.getAppFn with
    | .const n _ => toString n
    | _ => "?"

partial def signature (e : Expr) : String :=
  match e with
  | .forallE _ a b _ => shape a ++ " " ++ signature b
  | _ => shape e

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
run_cmd do
  let env ← getEnv
  let dest ← IO.FS.Handle.mk "ast.txt" .write
  let go : M Unit := do
    for m in env.header.moduleNames, d in env.header.moduleData do
      if !(`QuantPT).isPrefixOf m then continue
      for dec in d.constants do
        match dec with
        | .defnInfo val =>
          if dec.isPartial || dec.isUnsafe then continue
          let e ← dump dest val.value
          dest.putStrLn s!"D {dec.name} {e} {m} {signature val.type}"
        | .ctorInfo v => dest.putStrLn s!"I {v.name} {v.numParams} {v.numFields}"
        | _ => pure ()
  let (_,cache) ← go.run {}
  logInfo m!"Exported {cache.size} expressions"
