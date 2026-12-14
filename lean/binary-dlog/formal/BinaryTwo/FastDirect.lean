import BinaryTwo.Direct
import BinaryTwo.Fast

/-!
# Two particular solves with explicit binary powering

The conjugate list is computed once and reused by both calls. The
adjusted table is computed using binary powering at each sample before
the second elimination. Neither call reads a family of solutions.
-/

namespace BinaryTwo.Fast

open BinaryHermite.Power (orbit)
open BinaryHermite.Mask (omega)

variable {K : Type*} [Field K] [DecidableEq K] {d s : ℕ}
  {μ Ω : Finset K} {η c β : K} {zs : List K}

/-- Executable recovery with two cached interpolations. -/
def direct (d s : ℕ) (zs : List K) (β : K) (R : K → K) : ℕ :=
  let b := (conjugates s d β).read
  let first := probe b s zs R
  let t := movement s first.1 first.2
  let adjusted := fun z => R z * power (1+β*z) t
  let second := probe b s zs adjusted
  let N := (s*s)^d-1
  (reassemble s second + N - t) % N

theorem direct_eq (d s : ℕ) (zs : List K) (β : K) (R : K → K) :
    direct d s zs β R = BinaryTwo.direct d s zs β R := by
  simp only [direct,conjugates_eq,power_eq,BinaryTwo.direct]

variable [CharP K 2]

theorem direct_of_bound (p : Size d s) (hl : Divide.Bound d s Ω)
    (hΩ : ∀ z ∈ Ω, z^(s*s)=z)
    (hβ : β^((s*s)^d)=β) (hi : Function.Injective (orbit (s*s) d β))
    (hzs : ∀ z, z ∈ zs ↔ z ∈ Ω) :
    BinaryHermite.Normalize.RecoverSpec Ω β ((s*s)^d-1) (direct d s zs β) := by
  intro x hx u hu R hR
  rw [direct_eq]
  exact BinaryTwo.direct_of_bound p hl hΩ hβ hi hzs x hx u hu R hR

theorem direct_correct (p : Size d s) (M : BinaryHermite.UnitsAt (s*s) μ)
    (hη : η = 0 ∨ η = 1) (hc : c^(s*s)=c)
    (hβ : β^((s*s)^d)=β) (hi : Function.Injective (orbit (s*s) d β))
    (hzs : ∀ z, z ∈ zs ↔ z ∈ omega (s*s) μ η c) :
    BinaryHermite.Normalize.RecoverSpec (omega (s*s) μ η c) β ((s*s)^d-1)
      (direct d s zs β) := by
  intro x hx u hu R hR
  rw [direct_eq]
  exact BinaryTwo.direct_correct p M hη hc hβ hi hzs x hx u hu R hR

end BinaryTwo.Fast
