import DLog.Polyspace.MomentError
import DLog.Polyspace.MomentTransform

/-!
Run with check_moments.py to compare exact coefficients across implementations.
Each line contains N and the seven rational parameters a b c d e f s of
DLog.MomentError.Mixed. Only this test driver parses external data.
-/

open DLog.MomentTable DLog.MomentError

#guard DLog.MomentTransform.prime (1 : (ZMod 2)ˣ) 1 == some 0

private def rat (s : String) : Option ℚ := do
  let [num, den] := s.splitOn "/" | none
  let a ← num.toInt?
  let b ← den.toNat?
  guard (0 < b)
  return (a : ℚ) / b

private def readCase (s : String) : Option (ℕ × Mixed) := do
  let n :: args := s.splitOn " " | none
  let N ← n.toNat?
  let [a, b, c, d, e, f, t] ← args.mapM rat | none
  if h : 0 ≤ a ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f then
    return (N, ⟨a, b, c, d, e, f, t, h.1, h.2⟩)
  else none

private def showQ (r : ℚ) := s!"{r.num}/{r.den}"

private def report (n : ℕ) (w : Mixed) : IO Unit := do
  let rows := compute (w.leaf n)
  let value := DLog.MomentSplit.evaluate (w.leaf n) (-5/24)
  let parts := [w.argmin, w.low, w.high, w.center, w.radiusSq] ++
    rows.toList.flatMap (fun z => [z.re, z.im]) ++ [value.re, value.im]
  IO.println (String.intercalate " " (parts.map showQ))

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (n, w) := readCase line.trimAscii.toString |
      throw (IO.userError "expected degree and seven valid rational parameters")
    report n w
