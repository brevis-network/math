import BinaryTwo.FitMinimum
import BinaryTwo.CachedFit
import BinaryTwo.Recover

/-!
# Two calls to the same interpolation routine

The first solution estimates the half-digits. After shifting, a single
particular solution of the second system has the correct multiplicities
because the column order minimizes the degree of the right polynomial.
Both calls therefore use the same deterministic solver and root reader.
-/

namespace BinaryTwo

open Polynomial BinaryLog.Radix
open BinaryHermite (UnitsAt actual read)
open BinaryHermite.Power (orbit)
open BinaryHermite.Mask (omega)

variable {K : Type*} [Field K] [DecidableEq K] {d s : ℕ}
  {μ Ω : Finset K} {η c β : K} {R : K → K} {zs : List K}

/-- One affine solution of each of two systems determines the exponent. -/
def direct (d s : ℕ) (zs : List K) (β : K) (R : K → K) : ℕ :=
  let b := orbit (s*s) d β
  let first := probe b s zs R
  let t := movement s first.1 first.2
  let second := probe b s zs (fun z => R z * (1+β*z)^t)
  let N := (s*s)^d-1
  (reassemble s second + N - t) % N

variable [CharP K 2]

/-- For centered digits the same probe already returns the exact
orders of the two true polynomials. -/
theorem probe_exact (p : Size d s) (b : Fin d → K) (hb : ∀ i, b i ≠ 0)
    (hi : Function.Injective b) (x : ℕ) (u : K) (hu : u ≠ 0)
    (hz : ∀ z ∈ Ω, z^(s*s)=z)
    (hF : ∀ z ∈ Ω, (BinaryHermite.F b).eval z ^ (s*s) = (BinaryHermite.F b).eval z)
    (hR : ∀ z ∈ Ω, R z = (actual b (unpack (s*s) d x) u).eval z)
    (hl : Divide.Bound d s Ω) (hn : ∀ z ∈ Ω, (BinaryHermite.F b).eval z ≠ 0)
    (hzs : ∀ z, z ∈ zs ↔ z ∈ Ω) (hc : Central s d x) :
    probe b s zs R = (fun i => high s d x i + 1, fun i => s - low s d x i) := by
  have ha := fit_spec hzs ⟨_,_,fits_true p b x u hu hR⟩
  have he := fit_eq_true p b hb hi x u hu hz hF hR hl hn hzs hc
  have hr : probe b s zs R =
      (read (fun j => b j ^ s) (toPoly (fit d s zs R)).1,read b (toPoly (fit d s zs R)).2) := by
    simp only [probe,Cached.fit_eq]
    exact Prod.ext (funext fun _ => Synthetic.read_eq _ _ ha.left_ne)
      (funext fun _ => Synthetic.read_eq _ _ (ha.right_ne (hl.card p) hz))
  rw [hr,he]
  exact Prod.ext (funext (Multiplicity.read_trueD p b hb hi x))
    (funext (Multiplicity.read_trueA b hb hi s x hu))

theorem reassemble_exact (p : Size d s) {x : ℕ} (hx : x < (s*s)^d) :
    reassemble s (fun i => high s d x i + 1, fun i => s - low s d x i) = x := by
  have hs : 0 < s := by have := p.hd; have := p.hs; omega
  unfold reassemble
  refine Eq.trans (congrArg (pack (s*s)) ?_) (pack_unpacked hx)
  funext i
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (show low s d x i ≤ s from (Nat.mod_lt _ hs).le)]
  exact Nat.div_add_mod _ _

/-- Abstract form for any Frobenius-fixed sample set admitting the
two-sided multiplicity bound. -/
theorem direct_of_bound (p : Size d s) (hl : Divide.Bound d s Ω)
    (hΩ : ∀ z ∈ Ω, z^(s*s)=z)
    (hβ : β^((s*s)^d)=β) (hi : Function.Injective (orbit (s*s) d β))
    (hzs : ∀ z, z ∈ zs ↔ z ∈ Ω) :
    BinaryHermite.Normalize.RecoverSpec Ω β ((s*s)^d-1) (direct d s zs β) := by
  intro x hx u hu R hR
  let b := orbit (s*s) d β
  let first := probe b s zs R
  let t := movement s first.1 first.2
  let x' := (x+t)%((s*s)^d-1)
  let R' := fun z => R z*(1+β*z)^t
  have hx' : x' < (s*s)^d := (Nat.mod_lt _ (Power.period_pos p)).trans (by omega)
  have hz (z : K) (h : z ∈ Ω) := Power.F_fixed p hβ (hΩ z h)
  have hn (z : K) (h : z ∈ Ω) := Power.F_ne p hi (hΩ z h)
  have hb := Power.orbit_nz p hi
  have ha := probe_spec p b hb hi x u hu (hl.card p) hΩ hz (Power.actual_value p hx hΩ hR) hl hzs
  have hc : Central s d x' := Carry.bounds p hx first.1 first.2 ha
  have hR' : ∀ z ∈ Ω, R' z = (actual b (unpack (s*s) d x') u).eval z :=
    Power.shifted_value p hβ hi hΩ hR t
  have hread := probe_exact p b hb hi x' u hu hΩ hz hR' hl hn hzs hc
  change (reassemble s (probe b s zs R') + ((s*s)^d-1) - t) % ((s*s)^d-1) = x
  rw [hread,reassemble_exact p hx']
  exact Carry.undo p hx first.1 first.2

/-- Full recovery on the binary trace set with arbitrary unknown
nonzero scaling, including exponent zero and cyclic wraparound. -/
theorem direct_correct (p : Size d s) (M : UnitsAt (s*s) μ)
    (hη : η = 0 ∨ η = 1) (hc : c^(s*s)=c)
    (hβ : β^((s*s)^d)=β) (hi : Function.Injective (orbit (s*s) d β))
    (hzs : ∀ z, z ∈ zs ↔ z ∈ omega (s*s) μ η c) :
    BinaryHermite.Normalize.RecoverSpec (omega (s*s) μ η c) β ((s*s)^d-1)
      (direct d s zs β) :=
  direct_of_bound p (Mask.bound p M hη hc)
    (fun z hz => M.fixed z (Mask.mem_base hz)) hβ hi hzs

end BinaryTwo
