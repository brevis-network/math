import BinaryTwo.Recover

/-!
# Explicit binary powering for the two large exponents

The conjugates and the shifted sample table are evaluated by binary
powering. The conjugates are stored once. The exponents internal to the
individual interpolation rows are at most the degree cap.
-/

namespace BinaryTwo.Fast

open BinaryLog.Eliminate BinaryHermite.Power

variable {K : Type*} [Field K] {d s w : ℕ}

/-- The recursive result is computed once, then squared. -/
def power (x : K) : ℕ → K
  | 0 => 1
  | n+1 =>
    let y := power x ((n+1)/2)
    let z := y*y
    if (n+1)%2 = 0 then z else z*x
termination_by n => n
decreasing_by omega

theorem power_eq (x : K) (n : ℕ) : power x n = x^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [power,pow_zero]
    | succ n =>
      rw [power,ih _ (by omega : (n+1)/2<n+1),← pow_add]
      split
      · exact congrArg (x^·) (by omega)
      · rw [← pow_succ]
        exact congrArg (x^·) (by omega)

/-- The exact number of multiplications in the large-exponent loop. -/
def multiplications : ℕ → ℕ
  | 0 => 0
  | n+1 => multiplications ((n+1)/2) + if (n+1)%2 = 0 then 1 else 2
termination_by n => n
decreasing_by omega

theorem multiplications_le {n : ℕ} (hn : n < 2^w) : multiplications n ≤ 2*w := by
  induction w generalizing n with
  | zero =>
    have : n = 0 := by rw [pow_zero] at hn; omega
    rw [this,multiplications]
  | succ w ih =>
    cases n with
    | zero => rw [multiplications]; omega
    | succ n =>
      rw [pow_succ] at hn
      have h := ih (n:=(n+1)/2) (by omega)
      rw [multiplications]
      split <;> omega

theorem width (_p : Size d s) : (s*s)^d ≤ 2^(2*d*s) := by
  calc
    _ ≤ (2^s * 2^s)^d :=
      Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.lt_two_pow_self.le)) _
    _ = _ := by rw [← pow_add,← pow_mul]; congr 1; ring

theorem movement_cost (p : Size d s) (ν μ : Fin d → ℕ) :
    multiplications (movement s ν μ) ≤ 4*d*s := by
  have h := multiplications_le ((Carry.movement_lt p ν μ).trans_le (width p))
  rwa [show 4*d*s=2*(2*d*s) by ring]

theorem conjugate_cost (p : Size d s) (i : Fin d) :
    multiplications ((s*s)^i.val) ≤ 4*d*s := by
  have hs : 1 < s*s := Power.q_large p
  have h := multiplications_le (((Nat.pow_lt_pow_iff_right hs).mpr i.isLt).trans_le (width p))
  rwa [show 4*d*s=2*(2*d*s) by ring]

/-- A small table, independent of both linear solves. -/
def conjugates (s d : ℕ) (β : K) : Column (Fin d) K :=
  save (List.finRange d) (fun i => power β ((s*s)^i.val))

theorem conjugates_eq (s d : ℕ) (β : K) :
    (conjugates s d β).read = orbit (s*s) d β := by
  rw [conjugates,read_save List.mem_finRange]
  exact funext fun i => power_eq _ _

variable [DecidableEq K]

/-- Entry point with the two cached eliminations and explicit powering. -/
def recover (d s : ℕ) (zs : List K) (β : K) (R : K → K) : ℕ :=
  let b := (conjugates s d β).read
  let first := probe b s zs R
  let t := movement s first.1 first.2
  let shifted := fun z => R z * power (1+β*z) t
  let v := Orders.readSpan (Cached.family d s zs shifted) b
  let N := (s*s)^d-1
  (reassemble s v + N - t) % N

theorem recover_eq (d s : ℕ) (zs : List K) (β : K) (R : K → K) :
    recover d s zs β R = BinaryTwo.recover d s zs β R := by
  simp only [recover,conjugates_eq,power_eq,BinaryTwo.recover]

theorem recover_correct [CharP K 2] {μ : Finset K} {η c β : K} {zs : List K}
    (p : Size d s) (M : BinaryHermite.UnitsAt (s*s) μ)
    (hη : η = 0 ∨ η = 1) (hc : c^(s*s)=c)
    (hβ : β^((s*s)^d)=β) (hi : Function.Injective (orbit (s*s) d β))
    (hzs : ∀ z, z ∈ zs ↔ z ∈ BinaryHermite.Mask.omega (s*s) μ η c) :
    BinaryHermite.Normalize.RecoverSpec (BinaryHermite.Mask.omega (s*s) μ η c)
      β ((s*s)^d-1) (recover d s zs β) := by
  intro x hx u hu R hR
  rw [recover_eq]
  exact BinaryTwo.recover_correct p M hη hc hβ hi hzs x hx u hu R hR

end BinaryTwo.Fast
