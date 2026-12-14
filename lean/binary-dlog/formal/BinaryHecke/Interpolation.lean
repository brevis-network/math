import BinaryHecke.HenselLift
import BinaryHecke.GaloisDerivations
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Continuous interpolation from integral traces on a local factor

The lifted matrices have entries which are polynomials in finitely many
translates of the trace, with constant coefficients. This supplies the
local constancy needed for the residual Galois argument.
-/

namespace BinaryHecke.TraceLift

open BinaryHecke.Cocycle BinaryHecke.GaloisBound

section Continuous

variable {G T : Type*} [Group G] [CommRing T] [TopologicalSpace G] [ContinuousMul G]
  [TopologicalSpace T] [IsTopologicalRing T]

theorem Data.continuous (d : Data G T) (ht : Continuous d.t) (i j : Fin 2) :
    Continuous (fun g => d.mat g i j) := by
  fin_cases i <;> fin_cases j <;> simp [Data.mat,Data.mixed,Data.first] <;> fun_prop

end Continuous

section Input

variable {G T S A : Type*} [Group G] [CommRing T] [CommRing S] [CommRing A]

/-- The normalized entries depend only on the specified traces and
the chosen roots. The target of specialization can have nilpotents. -/
theorem exists_normalization (σ : T →+* A) (href : ∀ x, IsUnit (σ x) → IsUnit x)
    (π₀ : G →* (M A)ˣ) (t : G → T) (ht₀ : ∀ g, σ (t g) = (π₀ g).val.trace)
    (h s : G) (α β : T) (u : Aˣ)
    (he : t h = α+β)
    (hh : (π₀ h).val = diag u) (hs : (π₀ s).val = swap A)
    (ha : σ α = u.val) (hb : σ β = (u⁻¹).val)
    (hu : IsUnit (u.val - (u⁻¹).val)) :
    ∃ z r : T, (Data.mk t h s α β z r).Valid := by
  have hu' := href (α-β) (by rw [map_sub,ha,hb]; exact hu)
  obtain ⟨z,hz⟩ := hu'.exists_right_inv
  let d : Data G T := ⟨t,h,s,α,β,z,0⟩
  have hm := Data.mixed_special (d := d) σ π₀ ht₀ hz hh ha hb s s
  rw [hs] at hm
  have hsm : σ (d.mixed s s) = 1 := by simpa [swap] using hm
  obtain ⟨r,hr⟩ := (href _ (hsm.symm ▸ isUnit_one)).exists_right_inv
  exact ⟨z,r,he,hz,hr⟩

variable [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace T] [IsTopologicalRing T]
   [HenselianLocalRing T] [Nontrivial A]

theorem continuous_realize (ι : T →+* S) (hi : Function.Injective ι)
    (σ : T →+* A) (hsurj : Function.Surjective σ)
    (π : G →* (M S)ˣ) (π₀ : G →* (M A)ˣ) (t : G → T) (hcont : Continuous t)
    (ht : ∀ g, ι (t g) = (π g).val.trace)
    (ht₀ : ∀ g, σ (t g) = (π₀ g).val.trace)
    (h s : G) (u : Aˣ) (hd : (π h).val.det = 1)
    (hh : (π₀ h).val = diag u) (hs : (π₀ s).val = swap A)
    (hu : IsUnit (u.val - (u⁻¹).val)) :
    ∃ ρ : G →* (M T)ˣ, (∀ g, (ρ g).val.trace = t g) ∧
      (∀ g, ι (ρ g).val.det = (π g).val.det) ∧
      (∀ g, (ρ g).val.map σ = (π₀ g).val) ∧
      (∀ i j, Continuous fun g => (ρ g).val i j) := by
  have := IsLocalHom.of_surjective σ hsurj
  have href : ∀ x, IsUnit (σ x) → IsUnit x := isUnit_of_map_unit σ
  have htr : σ (t h) = u.val + (u⁻¹).val := by rw [ht₀,hh,Matrix.trace_fin_two]; rfl
  have hd' : σ 1 = u.val*(u⁻¹).val := by rw [map_one,Units.mul_inv]
  obtain ⟨α,β,he,hprod,ha,hb⟩ := roots σ href hsurj (t h) 1 _ _ htr hd' hu
  obtain ⟨z,r,hv⟩ := exists_normalization σ href π₀ t ht₀ h s α β u he hh hs ha hb hu
  obtain ⟨ρ,hρ,htr',hdet⟩ := hv.realize ι hi π ht (by dsimp; rw [← hprod,map_one,hd])
  refine ⟨ρ,htr',hdet,fun g => by rw [hρ]; exact hv.special σ π₀ ht₀ hh hs ha hb g,?_⟩
  intro i j
  simp only [hρ]
  exact Data.continuous _ hcont i j

end Input

section Interpolation

variable {R T S K G I : Type*} [CommRing R] [CommRing T] [CommRing S] [Field K] [Group G]
  [Algebra R T] [Algebra R K] [TopologicalSpace G] [ContinuousMul G]
  [TopologicalSpace T] [IsTopologicalRing T] [HenselianLocalRing T]

/-- A continuous trace gives the residual `Interpolates` structure
including the local constancy of every derivative cocycle. -/
theorem interpolates (ι : T →+* S) (hi : Function.Injective ι)
    (χ : T →ₐ[R] K) (hsurj : Function.Surjective χ)
    (π : G →* (M S)ˣ) (π₀ : G →* (M K)ˣ) (t : G → T) (hcont : Continuous t)
    (ht : ∀ g, ι (t g) = (π g).val.trace)
    (ht₀ : ∀ g, χ (t g) = (π₀ g).val.trace)
    (h s : G) (u : Kˣ) (hd : (π h).val.det = 1)
    (hh : (π₀ h).val = diag u) (hs : (π₀ s).val = swap K)
    (hu : IsUnit (u.val - (u⁻¹).val))
    (hdet : ∀ g, ∃ r : R, (π g).val.det = ι (algebraMap R T r))
    (hopen : IsOpen ((RingHom.ker (algebraMap R K) • (⊤ : Submodule R T) : Submodule R T) : Set T))
    (v : I → T) (points : I → G) (w : I → R) (hv : ∀ i, v i = w i • t (points i)) :
    ∃ ρ : G →* (M T)ˣ, Interpolates χ v points w ρ π₀ := by
  obtain ⟨ρ,hr,hd',hsp,hc⟩ :=
    continuous_realize ι hi χ.toRingHom hsurj π π₀ t hcont ht ht₀ h s u hd hh hs hu
  refine ⟨ρ,Interpolates.of_continuous hopen hc hsp ?_ ?_⟩
  · intro g
    obtain ⟨r,he⟩ := hdet g
    exact ⟨r,hi ((hd' g).trans he)⟩
  · intro i
    rw [hr,hv]

end Interpolation

end BinaryHecke.TraceLift
