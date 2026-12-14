import BinaryHecke.InertiaPadic
import BinaryHecke.BridgePadic

/-!
# Exact integral cotangent module from a continuous trace

The full algebra contains the traces of a generic representation.
The two scalar precisions can use different choices of matrix lifts.
The residual inertia argument detects their first variations directly.
This avoids both a projection to a local algebra and a matrix-valued
representation over the integral Hecke algebra.
-/

noncomputable section

namespace BinaryHecke.InertiaBound

open Cocycle GaloisBound Duality

section Direct

variable {G Q R T A k I : Type*} [Group G] [TopologicalSpace G] [Group Q] [Fintype Q]
  [CommRing R] [CommRing T] [CommRing A] [Field k]
  [Algebra R T] [Algebra R A] [Algebra R k] [IsNoetherianRing R] [Module.Finite R T]
  {π : G →* Q} {ρ : G →* (M k)ˣ} {ρA : G →* (M A)ˣ} {f s z : G}
  {qbar : kˣ} {deg : G → k} {u : Aˣ} {q m e : ℕ} {p : R}
  {aug : T →ₐ[R] R} {v : I → T} {τ : G → T} {pt : I → G} {w : I → R}

/-- At the next precision the congruence ideal has a nonzero image.
The proof only realizes the derivatives separately. -/
theorem direct_witness
    (H : Hyp π ρ qbar f s z deg)
    (hgen : Algebra.adjoin R (Set.range v) = ⊤)
    (hτ : ∀ i, v i = w i • τ (pt i))
    (hk : Direct ((Algebra.ofId R k).comp aug) τ ρ)
    (hA : Direct ((Algebra.ofId R A).comp aug) τ ρA)
    (red : A →ₐ[R] k) [IsLocalHom red.toRingHom]
    (hred : ∀ g, (ρA g).val.map red = (ρ g).val)
    (hs : Function.Surjective (algebraMap R k))
    (hj : RingHom.ker (algebraMap R k) ≤ (⊥ : Ideal R).jacobson)
    (hm : Marked ρA f z u q m) (hgap : (q:A)^(2*m) ≠ 1)
    (hzero : algebraMap R A (p^(e+1)) = 0) :
    ∃ t ∈ Module.annihilator T (Cotangent.I aug), ¬p^(e+1) ∣ aug t := by
  by_contra! h
  have hcong : ∀ t ∈ Module.annihilator T (Cotangent.I aug), algebraMap R A (aug t) = 0 := by
    intro t ht
    obtain ⟨r,hr⟩ := h t ht
    rw [hr, map_mul, hzero, zero_mul]
  have hd := H.direct_dimension hgen hτ hk
  obtain ⟨E⟩ := Cotangent.rank_one k A aug hs hj hd hcong
  let δ := E.symm 1
  have hδ : ∀ ε : derivations ((Algebra.ofId R A).comp aug), ∃ a : A, a • δ = ε := by
    intro ε
    refine ⟨E ε, E.injective ?_⟩
    rw [map_smul, show E δ = 1 from E.apply_symm_apply _, smul_eq_mul, mul_one]
  obtain ⟨D,hD,hc,htr⟩ := hA δ
  have hn := H.direct_generator_inertia hgen hτ hd hs hj hcong red hred δ hδ hD hc htr
  have hunit : IsUnit (upper ρA D z) := isUnit_of_map_unit red.toRingHom _ hn.isUnit
  have h2 : IsUnit (2:A) := by
    apply isUnit_of_map_unit red.toRingHom
    rw [map_ofNat]
    exact H.two.isUnit
  exact hgap (hm.period_of_unit hD hc h2 hunit)

end Direct

section Padic

open Parameters Dihedral DihedralGroup LocalParameters
open scoped BinaryHecke.LocalParameters

variable {p e n a s q N C : ℕ} [Fact p.Prime] [NeZero N]
  {G : Type*} [Group G] [TopologicalSpace G]
  {π : G →* DihedralGroup N} {z f s₀ : G} {degree : G → ZMod p}

omit [TopologicalSpace G] in
theorem reduction_at (χ : PadicCharacter p e N s) (m : ℕ) (hm : 0 < m) (g : G) :
    (χ.over π (ZMod (p^m)) g).val.map (red p hm) = (χ.over π (ZMod p) g).val := by
  apply Dihedral.specialize (χ.scalar_period _) π (red p hm).toRingHom (χ.scalar_period _)
  exact (red p hm).commutes _

variable {T S I : Type*} [CommRing T] [Algebra ℤ_[p] T] [Module.Finite ℤ_[p] T]
  [TopologicalSpace T] [T2Space T] [IsTopologicalAddGroup T] [ContinuousSMul ℤ_[p] T]
  [ContinuousMul G] [CommRing S]
  {χ : PadicCharacter p e N s} {aug : T →ₐ[ℤ_[p]] ℤ_[p]} {v : I → T} {τ : G → T}

/-- The trace input and the congruence lower bound suffice for the
integral quotient. The residual group hypotheses can be obtained by
either `PadicCharacter.residual_hyp` or `PadicCharacter.split_hyp`. -/
theorem padic_direct_exact
    (P : Good n a s q N C)
    (hp : p ∣ remaining n q C) (he : e = (remaining n q C).factorization p)
    (hgen : Algebra.adjoin ℤ_[p] (Set.range v) = ⊤)
    (hcong : ∀ t ∈ Module.annihilator T (Cotangent.I aug),
      algebraMap ℤ_[p] (ZMod (p^e)) (aug t) = 0)
    (ι : T →+* S) (hi : Function.Injective ι) (σ : G →* (M S)ˣ)
    (hcont : Continuous τ) (ht : ∀ g, ι (τ g) = (σ g).val.trace)
    (hold : ∀ g, aug (τ g) = (χ.integral π g).val.trace)
    (hdet : ∀ g, ∃ x : ℤ_[p], (σ g).val.det = ι (algebraMap ℤ_[p] T x))
    (points : I → G) (weights : I → ℤ_[p]) (hτ : ∀ i, v i = weights i • τ (points i))
    (H : Hyp π (χ.over π (ZMod p)) ((χ.scalar (ZMod p))^2) f s₀ z degree)
    (hf : π f = r 2) (hs₀ : π s₀ = sr 0)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (deck : G) (hturn : π deck = r 1) (hdeck : (σ deck).val.det = 1) :
    Nonempty (Cotangent.C aug ≃ₗ[ℤ_[p]] ZMod (p^e)) := by
  have prime : p.Prime := Fact.out
  have hpos : 0 < e := by rw [he]; exact prime.factorization_pos_of_dvd P.remaining_pos.ne' hp
  have hpow : p^e ∣ remaining n q C := by rw [he]; exact Nat.ordProj_dvd _ _
  have hnext : ¬p^(e+1) ∣ q^N-1 := by
    rw [prime.pow_dvd_iff_le_factorization P.full_order_pos.ne', P.valuation prime hp, ← he]
    exact Nat.not_succ_le_self e
  have hbase := Bridge.direct_over P hpos hpow ι hi σ hcont ht hold deck s₀ hturn hs₀ hdeck hdet
  have hk := hbase (ZMod p) (residue_open p T)
  have hA := hbase (ZMod (p^(e+1))) (power_open p (e+1) T)
  have hm : Marked (χ.over π (ZMod (p^(e+1)))) f z
      ((χ.scalar (ZMod (p^(e+1))))^2) q n := by
    refine ⟨Dihedral.trivial _ H.inertia, Dihedral.frob _ hf, ?_, hwild⟩
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, ← P.N_eq, χ.scalar_period, Units.val_one]
  have hzero : algebraMap ℤ_[p] (ZMod (p^(e+1))) ((p:ℤ_[p])^(e+1)) = 0 :=
    (power_zero_iff _).mpr (dvd_refl _)
  have hgap : (q : ZMod (p^(e+1)))^(2*n) ≠ 1 :=
    extra_digit P.q_pos (by rw [← P.N_eq]; exact hnext)
  have hw := direct_witness H hgen hτ hk hA (red p (Nat.succ_pos e))
    (reduction_at χ _ _) (residue_surjective p) (residue_jacobson p) hm hgap hzero
  have hunit (x : ℤ_[p]) (hx : ¬(p:ℤ_[p]) ∣ x) : IsUnit x :=
    isUnit_of_map_unit (algebraMap ℤ_[p] (ZMod p)) x
      (show algebraMap ℤ_[p] (ZMod p) x ≠ 0 from mt (residue_zero_iff x).mp hx).isUnit
  obtain ⟨E⟩ := exact_of_bounds (ZMod p) (residue_surjective p) (residue_jacobson p)
    (H.direct_dimension hgen hτ hk) hunit hw (fun t ht => (power_zero_iff _).mp (hcong t ht))
  obtain ⟨F⟩ := power_equiv p e
  exact ⟨E.trans F⟩

end Padic
end BinaryHecke.InertiaBound
