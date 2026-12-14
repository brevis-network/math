import BinaryTwo.Bound
import BinaryTwo.Carry
import BinaryTwo.CachedFit
import BinaryTwo.Multiplicity
import BinaryTwo.Orders
import BinaryTwo.Power
import BinaryHermite.NormalizeBasic

/-!
# Executable two-polynomial recovery

The first affine solution supplies two approximate orders per conjugate.
A simultaneous shift puts all digits in the central range. For the second
affine system it is enough to read minima on the computed spanning list.
The hidden common multiplier and the true coordinates never enter the code.
-/

namespace BinaryTwo

open Polynomial BinaryLog.Radix
open BinaryHermite (UnitsAt actual read)
open BinaryHermite.Power (orbit)
open BinaryHermite.Mask (omega)

variable {K : Type*} [Field K] [DecidableEq K] {d s x : ℕ}
  {μ Ω : Finset K} {η c β u : K} {R : K → K} {zs : List K}

/-- Read the two order vectors of the first solution. -/
def probe (b : Fin d → K) (s : ℕ) (zs : List K) (R : K → K) :
    (Fin d → ℕ) × (Fin d → ℕ) :=
  let p := Cached.fit d s zs R
  let D := List.ofFn p.1
  let A := List.ofFn p.2
  (fun i => Synthetic.count (-(b i ^ s)⁻¹) (d*s) D,
   fun i => Synthetic.count (-(b i)⁻¹) (d*s) A)

/-- Reassemble a digit from its two extremal orders. -/
def reassemble (s : ℕ) (v : (Fin d → ℕ) × (Fin d → ℕ)) : ℕ :=
  pack (s*s) (fun i => s*(v.1 i-1) + (s-v.2 i))

/-- The complete recovery, with a list enumerating the trace set. -/
def recover (d s : ℕ) (zs : List K) (β : K) (R : K → K) : ℕ :=
  let b := orbit (s*s) d β
  let first := probe b s zs R
  let t := movement s first.1 first.2
  let R' := fun z => R z * (1+β*z)^t
  let v := Orders.readSpan (Cached.family d s zs R') b
  let N := (s*s)^d-1
  (reassemble s v + N - t) % N

variable [CharP K 2]

/-- For the first solution, both orders have small, one-sided residue errors. -/
theorem probe_spec (p : Size d s) (b : Fin d → K) (hb : ∀ i, b i ≠ 0)
    (hi : Function.Injective b) (x : ℕ) (u : K) (hu : u ≠ 0)
    (hcard : d*s < Ω.card) (hz : ∀ z ∈ Ω, z^(s*s)=z)
    (hF : ∀ z ∈ Ω, (BinaryHermite.F b).eval z ^ (s*s) = (BinaryHermite.F b).eval z)
    (hR : ∀ z ∈ Ω, R z = (actual b (unpack (s*s) d x) u).eval z)
    (hl : Divide.Bound d s Ω) (hzs : ∀ z, z ∈ zs ↔ z ∈ Ω) :
    Approximate s d x (probe b s zs R).1 (probe b s zs R).2 := by
  let a := Cached.fit d s zs R
  have ha := Cached.fit_spec hzs ⟨_,_,fits_true p b x u hu hR⟩
  have h₁ : (probe b s zs R).1 = read (fun j => b j ^ s) (toPoly a).1 :=
    funext fun _ => Synthetic.read_eq _ _ ha.left_ne
  have h₂ : (probe b s zs R).2 = read b (toPoly a).2 :=
    funext fun _ => Synthetic.read_eq _ _ (ha.right_ne hcard hz)
  rw [h₁,h₂]
  exact Multiplicity.approximate_of_fits p b hb hi x u hu hcard hz hF hR hl ha

/-- After centering, each exact order is attained on the finite spanning
list. The two minima may be attained by different list entries. -/
theorem second_spec (p : Size d s) (b : Fin d → K) (hb : ∀ i, b i ≠ 0)
    (hi : Function.Injective b) (x : ℕ) (hx : x < (s*s)^d) (u : K) (hu : u ≠ 0)
    (hcard : d*s < Ω.card) (hz : ∀ z ∈ Ω, z^(s*s)=z)
    (hF : ∀ z ∈ Ω, (BinaryHermite.F b).eval z ^ (s*s) = (BinaryHermite.F b).eval z)
    (hn : ∀ z ∈ Ω, (BinaryHermite.F b).eval z ≠ 0)
    (hR : ∀ z ∈ Ω, R z = (actual b (unpack (s*s) d x) u).eval z)
    (hl : Divide.Bound d s Ω) (hzs : ∀ z, z ∈ zs ↔ z ∈ Ω) (hc : Central s d x) :
    reassemble s (Orders.readSpan (Cached.family d s zs R) b) = x := by
  have ht := fits_true p b x u hu hR
  obtain ⟨ha,hspan⟩ := Cached.family_spec hzs ⟨_,_,ht⟩
  have hmin (D A : K[X]) (h : Fits d s Ω R D A) :=
    Multiplicity.exact_of_fits p b hb hi x u hu hcard hz hF hR hl h hn hc
  have hs : 0 < s := by have := p.hd; have := p.hs; omega
  unfold reassemble
  refine Eq.trans (congrArg (pack (s*s)) ?_) (pack_unpacked hx)
  funext i
  have h₁ := Orders.readD_eq _ ha hspan (-(b i ^ s)⁻¹)
    (fun D A h => (hmin D A h i).1) ⟨_,_,ht,Multiplicity.read_trueD p b hb hi x i⟩
  have h₂ := Orders.readA_eq _ ha hspan (-(b i)⁻¹)
    (fun _ _ h => h.right_ne hcard hz) (fun D A h => (hmin D A h i).2)
    ⟨_,_,ht,Multiplicity.read_trueA b hb hi s x hu i⟩
  rw [Orders.readSpan_fst,Orders.readSpan_snd,h₁,h₂,Nat.add_sub_cancel,
    Nat.sub_sub_self (show low s d x i ≤ s from (Nat.mod_lt _ hs).le)]
  exact Nat.div_add_mod _ _

/-- Recovery with arbitrary unknown nonzero scaling, throughout the full
range of exponents modulo the ambient multiplicative order. -/
theorem recover_correct (p : Size d s) (M : UnitsAt (s*s) μ)
    (hη : η = 0 ∨ η = 1) (hc : c^(s*s)=c)
    (hβ : β^((s*s)^d)=β) (hi : Function.Injective (orbit (s*s) d β))
    (hzs : ∀ z, z ∈ zs ↔ z ∈ omega (s*s) μ η c) :
    BinaryHermite.Normalize.RecoverSpec (omega (s*s) μ η c) β ((s*s)^d-1)
      (recover d s zs β) := by
  intro x hx u hu R hR
  let b := orbit (s*s) d β
  let first := probe b s zs R
  let t := movement s first.1 first.2
  let x' := (x+t)%((s*s)^d-1)
  let R' := fun z => R z*(1+β*z)^t
  have hx' : x' < (s*s)^d := (Nat.mod_lt _ (show 0 < (s*s)^d-1 by omega)).trans
    (by omega)
  have hcard := Mask.omega_card p M hη hc
  have hΩ : ∀ z ∈ omega (s*s) μ η c, z^(s*s)=z :=
    fun z hz => M.fixed z (Mask.mem_base hz)
  have hz (z : K) (h : z ∈ omega (s*s) μ η c) := Power.F_fixed p hβ (hΩ z h)
  have hn (z : K) (h : z ∈ omega (s*s) μ η c) := Power.F_ne p hi (hΩ z h)
  have hb := Power.orbit_nz p hi
  have hl := Mask.bound p M hη hc
  have ha := probe_spec p b hb hi x u hu hcard hΩ hz (Power.actual_value p hx hΩ hR) hl hzs
  have hcentral : Central s d x' := Carry.bounds p hx first.1 first.2 ha
  have hR' : ∀ z ∈ omega (s*s) μ η c, R' z = (actual b (unpack (s*s) d x') u).eval z :=
    Power.shifted_value p hβ hi hΩ hR t
  have hread := second_spec p b hb hi x' hx' u hu hcard hΩ hz hn hR' hl hzs hcentral
  change (reassemble s (Orders.readSpan (Cached.family d s zs R') b) + ((s*s)^d-1) - t) %
    ((s*s)^d-1) = x
  rw [hread]
  exact Carry.undo p hx first.1 first.2

end BinaryTwo
