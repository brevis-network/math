import BinaryHecke.RootLift
import BinaryHecke.Cotangent
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Prime-power coefficient rings of the finite Hecke algebra

The scoped algebra structures come from reduction of p-adic integers.
We prove the local homomorphism, Jacobson radical, and openness properties
needed when applying the cotangent and interpolation arguments.
-/

namespace BinaryHecke.LocalParameters

open Topology Duality

noncomputable section

variable {p e : ℕ} [Fact p.Prime]

scoped instance residueAlgebra (p : ℕ) [Fact p.Prime] :
    Algebra ℤ_[p] (ZMod p) :=
  (PadicInt.toZMod : ℤ_[p] →+* ZMod p).toAlgebra

scoped instance powerAlgebra (p e : ℕ) [Fact p.Prime] :
    Algebra ℤ_[p] (ZMod (p^e)) :=
  (PadicInt.toZModPow e : ℤ_[p] →+* ZMod (p^e)).toAlgebra

theorem residue_eq (p : ℕ) [Fact p.Prime] :
    algebraMap ℤ_[p] (ZMod p) = PadicInt.toZMod := rfl

theorem power_eq (p e : ℕ) [Fact p.Prime] :
    algebraMap ℤ_[p] (ZMod (p^e)) = PadicInt.toZModPow e := rfl

theorem residue_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (algebraMap ℤ_[p] (ZMod p)) := by
  intro x
  exact ⟨x.val, by rw [map_natCast, ZMod.natCast_zmod_val]⟩

theorem power_surjective (p e : ℕ) [Fact p.Prime] :
    Function.Surjective (algebraMap ℤ_[p] (ZMod (p^e))) := by
  intro x
  exact ⟨x.val, by rw [map_natCast, ZMod.natCast_zmod_val]⟩

theorem residue_jacobson (p : ℕ) [Fact p.Prime] :
    RingHom.ker (algebraMap ℤ_[p] (ZMod p)) ≤ (⊥ : Ideal ℤ_[p]).jacobson :=
  (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)).trans
    (IsLocalRing.maximalIdeal_le_jacobson _)

theorem power_zero_iff (x : ℤ_[p]) :
    algebraMap ℤ_[p] (ZMod (p^e)) x = 0 ↔ (p:ℤ_[p])^e ∣ x := by
  rw [power_eq, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

/-- The residue field is an algebra quotient of each positive precision. -/
def red (p : ℕ) [Fact p.Prime] {e : ℕ} (he : 0 < e) :
    ZMod (p^e) →ₐ[ℤ_[p]] ZMod p where
  __ := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  commutes' x := by
    let t := (PadicInt.toZModPow e x).val
    have ht : (t : ZMod (p^e)) = PadicInt.toZModPow e x := ZMod.natCast_zmod_val _
    change ZMod.castHom _ (ZMod p) (PadicInt.toZModPow e x) = PadicInt.toZMod x
    rw [← ht, map_natCast, ← map_natCast (PadicInt.toZMod : ℤ_[p] →+* ZMod p),
      ← sub_eq_zero, ← map_sub]
    exact Parameters.toZMod_zero_of_pow he (by rw [map_sub, map_natCast, ht, sub_self])

instance red_local (p : ℕ) [Fact p.Prime] {e : ℕ} (he : 0 < e) :
    IsLocalHom (red p he).toRingHom where
  map_nonunit x hx := by
    have hn := hx.ne_zero
    rw [← ZMod.natCast_zmod_val x, map_natCast, Ne, ZMod.natCast_eq_zero_iff] at hn
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) he).mpr hn

theorem power_local (p : ℕ) [Fact p.Prime] {e : ℕ} (he : 0 < e) :
    IsLocalHom (algebraMap ℤ_[p] (ZMod (p^e))) := by
  constructor
  intro x hx
  apply isUnit_of_map_unit (algebraMap ℤ_[p] (ZMod p))
  rw [← (red p he).commutes]
  exact hx.map _

theorem residue_zero_iff (x : ℤ_[p]) :
    algebraMap ℤ_[p] (ZMod p) x = 0 ↔ (p:ℤ_[p]) ∣ x := by
  rw [residue_eq, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem power_jacobson (p : ℕ) [Fact p.Prime] {e : ℕ} (he : 0 < e) :
    RingHom.ker (algebraMap ℤ_[p] (ZMod (p^e))) ≤ (⊥ : Ideal ℤ_[p]).jacobson := by
  apply le_trans _ (residue_jacobson p)
  intro x hx
  rw [RingHom.mem_ker, power_zero_iff] at hx
  rw [RingHom.mem_ker, residue_zero_iff]
  exact (dvd_pow_self _ he.ne').trans hx

scoped instance powerLocalHom (p e : ℕ) [Fact p.Prime] [NeZero e] :
    IsLocalHom (algebraMap ℤ_[p] (ZMod (p^e))) :=
  power_local p (Nat.pos_of_ne_zero (NeZero.ne _))

/-- Products of an open ideal with a finite module are open in every
compatible Hausdorff topology on the module. Compactness of the source
makes a finite free presentation a quotient map. -/
theorem open_smul_top {R : Type*} [CommRing R] [TopologicalSpace R] [ContinuousAdd R]
    [CompactSpace R] (T : Type*) [AddCommGroup T] [Module R T] [Module.Finite R T]
    [TopologicalSpace T] [T2Space T] [ContinuousAdd T] [ContinuousSMul R T]
    (I : Ideal R) (hI : IsOpen (I : Set R)) :
    IsOpen {t : T | t ∈ I • (⊤ : Submodule R T)} := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R T
  have hq := IsQuotientMap.of_surjective_continuous hf f.continuous_on_pi
  have hop := (AddMonoidHom.isOpenQuotientMap_of_isQuotientMap hq).isOpenMap
  let U := ⋂ i : Fin n, {x : Fin n → R | x i ∈ I}
  have hu : IsOpen U := isOpen_iInter_of_finite fun i =>
    (continuous_apply i).isOpen_preimage _ hI
  have h0 : (0:T) ∈ f '' U := ⟨0, Set.mem_iInter.mpr fun _ => I.zero_mem, f.map_zero⟩
  apply (I • (⊤ : Submodule R T)).toAddSubgroup.isOpen_of_mem_nhds (g := 0)
  apply Filter.mem_of_superset ((hop _ hu).mem_nhds h0)
  rintro _ ⟨x, hx, rfl⟩
  change f x ∈ I • (⊤ : Submodule R T)
  rw [← (Pi.basisFun R (Fin n)).sum_repr x, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul, Pi.basisFun_repr]
  exact Submodule.smul_mem_smul (Set.mem_iInter.mp hx i) (Submodule.mem_top)

theorem open_power_ideal (p e : ℕ) [Fact p.Prime] :
    IsOpen (↑(Ideal.span {(p : ℤ_[p])^e}) : Set ℤ_[p]) := by
  have heq : (↑(Ideal.span {(p : ℤ_[p])^e}) : Set ℤ_[p]) =
      {x : ℤ_[p] | ‖x‖ < (p : ℝ)^(-(e:ℤ)+1)} := by
    ext x
    exact (PadicInt.norm_le_pow_iff_mem_span_pow x e).symm.trans
      (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one x _)
  rw [heq]
  exact isOpen_lt continuous_norm continuous_const

theorem residue_open (p : ℕ) [Fact p.Prime] (T : Type*) [AddCommGroup T] [Module ℤ_[p] T]
    [Module.Finite ℤ_[p] T] [TopologicalSpace T] [T2Space T] [ContinuousAdd T]
    [ContinuousSMul ℤ_[p] T] :
    IsOpen {t : T | t ∈ RingHom.ker (algebraMap ℤ_[p] (ZMod p)) •
      (⊤ : Submodule ℤ_[p] T)} := by
  apply open_smul_top
  rw [residue_eq, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
  simpa only [pow_one] using open_power_ideal p 1

theorem power_open (p e : ℕ) [Fact p.Prime] (T : Type*) [AddCommGroup T] [Module ℤ_[p] T]
    [Module.Finite ℤ_[p] T] [TopologicalSpace T] [T2Space T] [ContinuousAdd T]
    [ContinuousSMul ℤ_[p] T] :
    IsOpen {t : T | t ∈ RingHom.ker (algebraMap ℤ_[p] (ZMod (p^e))) •
      (⊤ : Submodule ℤ_[p] T)} := by
  apply open_smul_top
  rw [power_eq, PadicInt.ker_toZModPow]
  exact open_power_ideal p e

/-- The cotangent bound specialized to the p-adic coefficient ring.
The congruence hypothesis is an ordinary divisibility assertion. -/
theorem rank_one {T : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Finite ℤ_[p] T]
    (aug : T →ₐ[ℤ_[p]] ℤ_[p])
    (hdim : Module.finrank (ZMod p)
      (derivations ((Algebra.ofId ℤ_[p] (ZMod p)).comp aug)) ≤ 1)
    (hcong : ∀ t ∈ Module.annihilator T (Cotangent.I aug), (p:ℤ_[p])^e ∣ aug t) :
    Nonempty (derivations ((Algebra.ofId ℤ_[p] (ZMod (p^e))).comp aug)
      ≃ₗ[ZMod (p^e)] ZMod (p^e)) := by
  apply Cotangent.rank_one (ZMod p) _ aug (residue_surjective p) (residue_jacobson p) hdim
  exact fun t ht => (power_zero_iff _).mpr (hcong t ht)

end
end BinaryHecke.LocalParameters
