import BinaryCircle.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The elementary spherical function on degree-zero bundles

The recurrence defines its coefficient over any commutative ring,
including rings with zero divisors. No division by `q+1` is used.
-/

namespace BinaryCircle

variable {R Γ : Type*} [CommRing R]

/-- The coefficient of a geometric Hom space of dimension `n`. -/
def f (q : R) : ℕ → R
  | 0 => 0
  | n+1 => 1 - q * f q n

@[simp] theorem f_zero (q : R) : f q 0 = 0 := rfl

theorem f_succ (q : R) (n : ℕ) : f q (n+1) = 1 - q * f q n := rfl

@[simp] theorem f_one (q : R) : f q 1 = 1 := by rw [f_succ,f_zero,mul_zero,sub_zero]

@[simp] theorem f_two (q : R) : f q 2 = 1-q := by rw [f_succ,f_one,mul_one]

theorem f_recurrence (q : R) (n : ℕ) : q * f q n + f q (n+1) = 1 := by
  rw [f_succ]
  ring

theorem f_add (q : R) (c i : ℕ) : f q (c+i) = f q c + (-q)^c * f q i := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_add,f_succ,ih,f_succ,pow_succ]
    ring

theorem f_scale (q : R) (n : ℕ) : (q+1) * f q n = 1 - (-q)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [f_succ,pow_succ]
    rw [mul_sub, mul_one, mul_left_comm _ q, ih]
    ring

variable [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- The determinant fiber, represented by the rational determinant
viewed inside the full quadratic point group. -/
def normFiber (σ : Γ →+ Γ) (δ : Γ) : Finset Γ :=
  Finset.univ.filter (fun t => t + σ t = δ)

@[simp] theorem mem_normFiber {σ : Γ →+ Γ} {δ t : Γ} :
    t ∈ normFiber σ δ ↔ t + σ t = δ := by simp [normFiber]

/-- The degree-zero value. Odd-degree values are extended by zero. -/
def phi (q : R) (χ : Γ → Rˣ) (σ : Γ →+ Γ) (δ : Γ) (m : Γ → ℕ) : R :=
  -∑ t ∈ normFiber σ δ, (χ t).val * f q (m t)

end BinaryCircle
