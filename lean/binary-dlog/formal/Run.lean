import BinarySecant.Universal

/-!
# Binary coefficient-list command line

The arguments are a degree and three strings in increasing coefficient
order. This file only translates the user input and prints the result.
The algorithm and its independent checker are imported unchanged.
-/

namespace BinaryCLI

open BinaryCircle.BinaryInput (Bits check)
open BinaryHermite (Report)

def decode (s : String) : Option Bits :=
  s.toList.mapM fun c => match c with
    | '0' => some 0
    | '1' => some 1
    | _ => none

def usage : IO UInt32 := do
  IO.eprintln "求解用 lake env lean --run Run.lean n f g h"
  IO.eprintln "验算用 lake env lean --run Run.lean n f g h period j"
  IO.eprintln "各位串从常数项起写。验证无解证书时将 j 写为 none。"
  return 2

def verify (n : ℕ) (f g h : Bits) (p : ℕ) (j : Option ℕ) : IO UInt32 := do
  if check n f g h ⟨p,j⟩ then
    match j with
    | some _ => IO.println "幂和范围检查通过。单独验算不证明周期或指数最小。"
    | none => IO.println "无解证书通过。"
    return 0
  IO.eprintln "检查未通过。"
  return 1

def run (n : ℕ) (f g h : Bits) : IO UInt32 := do
  if 31 ≤ n && n != 40 then
    IO.eprintln "如本次计算需要割线矩阵，它的规模可能远超本机资源。"
  match BinarySecant.run n f g h with
  | none =>
    IO.eprintln "没有返回报告。请核对次数、不可约多项式和两个非零输入的长度与取值。"
    return 1
  | some report =>
    unless check n f g h report do
      IO.eprintln "内部结果未通过独立验算。"
      return 1
    IO.println s!"period = {report.period}"
    match report.answer with
    | some j => IO.println s!"answer = {j}"
    | none => IO.println "answer = none"
    return 0

end BinaryCLI

open BinaryCLI in
def main (args : List String) : IO UInt32 := do
  let d :: fs :: gs :: hs :: rest := args | usage
  let some n := d.toNat? | usage
  if fs.length != n+1 || gs.length != n || hs.length != n then
    IO.eprintln "定义多项式应有 n+1 位，两个域元素各 n 位。"
    return 2
  let some f := decode fs | usage
  let some g := decode gs | usage
  let some h := decode hs | usage
  match rest with
  | [] => run n f g h
  | [period,j] =>
    let some p := period.toNat? | usage
    if j = "none" then return ← verify n f g h p none
    let some a := j.toNat? | usage
    verify n f g h p (some a)
  | _ => usage
