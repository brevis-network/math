import PairedPrimeField

/-!
Tiny fixed-input controls for the same Lean interpreter as the direct
branch. Each BSGS call creates a new table. Rho first checks membership
using the known order, then uses a random three-way partition with Floyd
detection. It restarts if the collision coefficient is not invertible.
Every returned value is checked against these small field examples.
-/

namespace TinyControls

structure Job where
  p : Nat
  g : Nat
  h : Nat
  q : Nat
  answer : Option Nat

private def jobs : List Job := [
  ⟨5, 2, 4, 4, some 2⟩, ⟨7, 2, 4, 3, some 2⟩, ⟨7, 2, 3, 3, none⟩,
  ⟨11, 2, 7, 10, some 7⟩, ⟨11, 3, 5, 5, some 3⟩, ⟨13, 2, 7, 12, some 11⟩,
  ⟨13, 3, 2, 3, none⟩, ⟨23, 2, 12, 11, some 10⟩, ⟨23, 2, 9, 11, some 5⟩]

private def inverse (u p : Nat) : Nat := (Nat.gcdA u p % (p : Int)).toNat

private def bsgs (j : Job) : Option Nat := Id.run do
  let m := Nat.sqrt (j.p - 2) + 1
  let mut baby : Std.HashMap Nat Nat := .emptyWithCapacity m
  let mut u := 1
  for i in [:m] do
    baby := baby.insertIfNew u i
    u := u*j.g % j.p
  let f := inverse u j.p
  let mut y := j.h
  for block in [:m] do
    let k := block*m
    if let some i := baby.get? y then
      if k+i < j.p-1 then return some (k+i)
    y := y*f % j.p
  return none

private def scan (j : Job) : Nat := Id.run do
  let mut x := j.g
  for k in [1:j.p] do
    if x == 1 then return k
    x := x*j.g % j.p
  return 0

private structure State where
  x : Nat
  a : Nat
  b : Nat

private def step (j : Job) (q u v : Nat) (s : State) : State :=
  match (u*s.x+v) % j.p % 3 with
  | 0 => ⟨s.x*j.g % j.p, (s.a+1) % q, s.b⟩
  | 1 => ⟨s.x*j.h % j.p, s.a, (s.b+1) % q⟩
  | _ => ⟨s.x*s.x % j.p, 2*s.a % q, 2*s.b % q⟩

private def collision (j : Job) (q u v a b : Nat) : Option Nat := Id.run do
  let advance := step j q u v
  let s : State := ⟨(j.g^a*j.h^b) % j.p, a, b⟩
  let mut slow := advance s
  let mut fast := advance slow
  for _ in [:q+1] do
    if fast.x == slow.x then
      let c := (slow.b + q - fast.b) % q
      if Nat.gcd c q != 1 then return none
      let x := (fast.a + q - slow.a)*inverse c q % q
      if j.g^x % j.p == j.h then return some x
      return none
    slow := advance slow
    fast := advance (advance fast)
  return none

private def rho (j : Job) (q : Nat) (s : StdGen) : Option Nat × StdGen × Nat := Id.run do
  if j.h == 1 then return (some 0, s, 0)
  if j.h^q % j.p != 1 then return (none, s, 0)
  let mut seed := s
  for k in [:512] do
    let (u, s₁) := randNat seed 1 (j.p-1)
    let (v, s₂) := randNat s₁ 0 (j.p-1)
    let (a, s₃) := randNat s₂ 0 (q-1)
    let (b, s₄) := randNat s₃ 0 (q-1)
    seed := s₄
    if let some x := collision j q u v a b then return (some x, seed, k+1)
  -- This sentinel cannot be a valid least exponent and fails validation.
  return (some j.p, seed, 512)

inductive Method
  | direct | table | known | compute
deriving BEq

private def label : Method → String
  | .direct => "prefix"
  | .table => "bsgs"
  | .known => "rho-known"
  | .compute => "rho-scan"

@[noinline] private def once (m : Method) (j : Job) (s : StdGen) :
    Option Nat × StdGen × Nat :=
  match m with
  | .direct => (PairedPrimeFieldAnswer.solve j.p j.g j.h, s, 0)
  | .table => (bsgs j, s, 0)
  | .known => rho j j.q s
  | .compute => rho j (scan j) s

private def batch (m : Method) (j : Job) (r reps : Nat) : IO Unit := do
  let live ← IO.mkRef j
  let mut seed := mkStdGen (20261213 + 1009*r)
  let mut valid := 0
  let mut walks := 0
  let start ← IO.monoNanosNow
  for _ in [:reps] do
    let t ← live.get
    let (x,s,k) := once m t seed
    if x == t.answer then valid := valid+1
    walks := walks+k
    seed := s
  let stop ← IO.monoNanosNow
  unless valid == reps do throw (IO.userError s!"failure in {label m}, {j.p} {j.g} {j.h}")
  let ans := (j.answer.map toString).getD "none"
  IO.println s!"{label m},{j.p},{j.g},{j.h},{ans},{r+1},{reps},{walks},{stop-start}"

def run : IO Unit := do
  IO.println "branch,p,g,h,answer,batch,reps,walks,wall_ns"
  let methods : List Method := [.direct, .table, .known, .compute]
  for j in jobs do
    unless scan j == j.q && DLog.BallSearch.ballBase (Nat.clog 2 j.p) == 1 do
      throw (IO.userError "unexpected order or branch")
    for m in methods do
      let (answer,_,_) := once m j (mkStdGen 401)
      unless answer == j.answer do throw (IO.userError "warm-up mismatch")
    for r in [:12] do
      let cut := r % 4
      for m in (methods.drop cut ++ methods.take cut) do
        batch m j r 256

end TinyControls

def main : IO Unit := TinyControls.run
