import BinaryHermite.Solve
import BinaryHermite.Recovery

/-!
# Executable one-variable recovery on the trace-selected set

The input list may contain duplicate points. The unknown multiplier
never enters the calculation. All interpolation coefficients are computed
by field elimination on explicit finite matrices.
-/

namespace BinaryHermite

open BinaryLog.Radix

variable {K : Type*} [Field K] [DecidableEq K] {d r Q h : ℕ} {β η c : K}
  {μ : Finset K} {zs : List K}

/-- The bisection probes, the combined shift and the final multiplicities. -/
def run (d r Q : ℕ) (zs : List K) (β : K) (R : K → K) : ℕ :=
  let q := r*Q
  let b := Power.orbit q d β
  let v := select r Q b zs R (d*q)
  let t := Carry.t q r Q v
  let a := lowest r b zs (adjust β R t) (d*q)
  (pack q (readCoeffs b a) + (q^d-1-t)) % (q^d-1)

theorem run_correct [CharP K 2] (p : Size d r Q h) (M : UnitsAt (r*Q) μ)
    (hη : η=0 ∨ η=1) (hc : c^(r*Q)=c) (hβ : β^((r*Q)^d)=β)
    (hi : Function.Injective (Power.orbit (r*Q) d β))
    (hz : ∀ z, z ∈ zs ↔ z ∈ Mask.omega (r*Q) μ η c) :
    Normalize.RecoverSpec (Mask.omega (r*Q) μ η c) β ((r*Q)^d-1)
      (run d r Q zs β) := by
  intro x hx u hu R hR
  let Ω := Mask.omega (r*Q) μ η c
  let b := Power.orbit (r*Q) d β
  let t := Carry.t (r*Q) r Q (pick r Q b Ω R)
  have hΩ : Ω ⊆ μ := (Mask.omega_spec p M hη hc).1
  have hev : ∀ z ∈ Ω, R z = Power.table β u x z := hR
  have hv : select r Q b zs R (d*(r*Q)) = pick r Q b Ω R :=
    funext fun i => select_eq hz i fun v _ =>
      Recovery.probe_feasible p M hΩ hβ hi hev i v
  have hm := lowest_spec hz (Recovery.final_feasible p M hΩ hβ hi hev t)
  dsimp only [run]
  rw [hv]
  exact Recovery.finish_coeffs p M hη hc hβ hi hx hu hev hm.1 hm.2.le _
    (fun j => (polynomial_coeff _ j).symm)

end BinaryHermite
