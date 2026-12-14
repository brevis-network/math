import BinaryCM.Base
import BinaryCM.Path
import BinaryCM.ODE

/-!
# Projective actions on complex parameters

We work on a punctured neighbourhood of zero. This keeps the affine
coordinates finite at each intermediate step of a composite. The pole
of ℘ then supplies infinitely many distinct inputs for polynomial identities.
-/

noncomputable section

namespace BinaryCM.Analytic

open Filter
open scoped Topology

variable {L : PeriodPair} {l b μ ν z a : ℂ}
variable {f g : ℂ × ℂ → ℂ × ℂ} {F : Pair ℂ} {m n : ℕ}

/-- Near the origin and away from it, `f` gives multiplication by `μ`
on the projective horizontal coordinate transformed by `X ↦ l * X + b`. -/
def Acts (L : PeriodPair) (l b μ : ℂ) (f : ℂ × ℂ → ℂ × ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ c : ℂ,
    f (l * x L z + b, 1) = c • (l * x L (μ * z) + b, (1 : ℂ))

private lemma mul_tendsto (hμ : μ ≠ 0) :
    Tendsto (fun z ↦ μ * z) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have ht : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [mul_zero] using ht.const_mul μ
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact mul_ne_zero hμ hz

private lemma off_lattice (L : PeriodPair) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with w hw h
  exact fun hmem ↦ h ⟨hmem, hw⟩

lemma acts_of_affine (hμ : μ ≠ 0)
    (h : ∀ z : ℂ, z ∉ L.lattice → μ * z ∉ L.lattice →
      (f (l * x L z + b, 1)).1 =
        (l * x L (μ * z) + b) * (f (l * x L z + b, 1)).2) :
    Acts L l b μ f := by
  filter_upwards [off_lattice L, (mul_tendsto hμ).eventually (off_lattice L)] with z hz hw
  refine ⟨(f (l * x L z + b, 1)).2, ?_⟩
  rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, mul_comm _ (l * x L (μ * z) + b)]
  exact Prod.ext (h z hz hw) rfl

lemma Acts.comp (hf : Acts L l b μ f) (hg : Acts L l b ν g) (hν : ν ≠ 0)
    (hscale : ∀ (c : ℂ) (v : ℂ × ℂ), f (c • v) = c ^ n • f v) :
    Acts L l b (μ * ν) (f ∘ g) := by
  filter_upwards [hg, (mul_tendsto hν).eventually hf] with z hz hw
  obtain ⟨c, hc⟩ := hz
  obtain ⟨d, hd⟩ := hw
  exact ⟨c ^ n * d, by rw [Function.comp_apply, hc, hscale, hd, smul_smul, mul_assoc μ]⟩

lemma Acts.iterate (hf : Acts L l b μ f) (hμ : μ ≠ 0)
    (hscale : ∀ (c : ℂ) (v : ℂ × ℂ), f (c • v) = c ^ n • f v) (e : ℕ) :
    Acts L l b (μ ^ e) (f^[e]) := by
  induction e with
  | zero =>
    exact Eventually.of_forall fun z ↦ ⟨1, by simp⟩
  | succ e ih =>
    rw [pow_succ', Function.iterate_succ']
    exact hf.comp ih (pow_ne_zero e hμ) hscale

/-- Two representatives of the same complex multiplication agree projectively
at infinitely many finite inputs. -/
lemma Acts.infinite (hf : Acts L l b μ f) (hg : Acts L l b μ g) (hl : l ≠ 0) :
    Set.Infinite {u : ℂ |
      (f (u, 1)).1 * (g (u, 1)).2 = (g (u, 1)).1 * (f (u, 1)).2} := by
  have hinj : Function.Injective (fun u : ℂ ↦ l * u + b) := fun _ _ h ↦
    mul_left_cancel₀ hl (add_right_cancel h)
  refine Set.Infinite.mono ?_ (Set.Infinite.image hinj.injOn
    (infinite_image_x_of_mem_nhdsNE L (hf.and hg)))
  rintro _ ⟨_, ⟨z, ⟨⟨c, hc⟩, ⟨d, hd⟩⟩, rfl⟩, rfl⟩
  simp only [Set.mem_ofPred_eq, hc, hd, Prod.smul_mk, smul_eq_mul]
  ring

/-- Transport a fixed period along the group map. Its kernel identifies the
exact order, and every nonzero multiple is covered by the affine formula. -/
lemma fixedGroup (ψ : ℂ →+ (model a).toAffine.Point)
    (hker : ∀ z : ℂ, ψ z = 0 ↔ z ∈ L.lattice)
    (hcoord : ∀ z : ℂ, z ∉ L.lattice → xcoord (ψ z) = l * x L z + b)
    (hz : FixedPeriod L μ z m)
    (hF : ∀ w : ℂ, w ∉ L.lattice → μ * w ∉ L.lattice →
      F.p.eval (l * x L w + b) =
        (l * x L (μ * w) + b) * F.d.eval (l * x L w + b)) :
    FixedGroup a m F := by
  have hfix : ψ (μ * z) = ψ z := by
    rw [← sub_eq_zero, ← map_sub, hker]
    exact hz.1
  have horder (i : ℕ) : addOrderOf (ψ z) ∣ i ↔ m ∣ i := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, hker, nsmul_eq_mul, hz.2]
  refine ⟨ψ z, Nat.dvd_antisymm ((horder m).mpr dvd_rfl) ((horder _).mp dvd_rfl), ?_⟩
  intro i hi
  have hw : i • z ∉ L.lattice := by rwa [← hker, map_nsmul]
  have heq : ψ (μ * (i • z)) = i • ψ z := by
    rw [mul_smul_comm, map_nsmul, hfix]
  have hw' : μ * (i • z) ∉ L.lattice := by rwa [← hker, heq]
  have h := hF (i • z) hw hw'
  rwa [← hcoord _ hw, ← hcoord _ hw', heq, map_nsmul] at h

end BinaryCM.Analytic
