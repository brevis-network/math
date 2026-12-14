import BinaryTwo.DirectSeparation
import BinaryHermite.Primitive
import BinaryKummer.Projection

/-!
# Generation by sample ratios and primitive scalar readouts

Only the multiplicity bound is used to separate the exponents. Choosing
any one sample as origin and subtracting its logarithm removes an unknown
common additive offset. The sample ratios still have the full joint order.
The scalar columns producing such a table therefore admit a Bézout
certificate even before an exponent-recovery algorithm has been chosen.
-/

namespace BinaryTwo.DirectSeparation

open BinaryLog BinaryKummer
open BinaryHermite.Power (orbit)

variable {K : Type*} [Field K] [CharP K 2] {d s : ℕ} {Ω : Finset K} {β α : K}
  (sz : Size d s) (hbound : Divide.Bound d s Ω) (hΩ : ∀ z ∈ Ω, z^(s*s) = z)

section Ratios

variable (hβ : β^((s*s)^d) = β) (hinj : Function.Injective (orbit (s*s) d β))

include sz hbound hΩ hβ hinj

/-- Each choice of a single sample as denominator gives the full joint
order of all the ratios. -/
theorem ratio_faithful (o : Ω) :
    PrimePower.Faithful (fun i : Ω => (1+β*i.val)/(1+β*o.val)) ((s*s)^d-1) := by
  intro r hr
  have hp := Power.period_pos sz
  have hn := Power.base_nz sz hinj (hΩ o.val o.property)
  apply Nat.dvd_of_mod_eq_zero
  apply separates sz hbound hΩ hβ hinj _ (Nat.mod_lt _ hp) 0 hp 1 ((1+β*o.val)^r)
    one_ne_zero (pow_ne_zero _ hn)
  intro z hz
  have he : ((1+β*z)/(1+β*o.val))^r = 1 := hr ⟨z, hz⟩
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hn)] at he
  rw [one_mul, pow_zero, mul_one,
    pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (Power.period sz hβ hinj (hΩ z hz)), he]

end Ratios

section Shifted

variable (hβ : α⁻¹^((s*s)^d) = α⁻¹) (hinj : Function.Injective (orbit (s*s) d α⁻¹))

omit [CharP K 2] in
private theorem scaled (ha : α ≠ 0) (z : K) : α * (1+α⁻¹*z) = α+z := by
  rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

include sz hΩ hinj in
theorem shift_ne (i : Ω) : α+i.val ≠ 0 := by
  have ha : α ≠ 0 := by simpa using Power.beta_ne sz hinj
  rw [← scaled ha]
  exact mul_ne_zero ha (Power.base_nz sz hinj (hΩ i.val i.property))

include sz hbound hΩ hβ hinj

theorem shifted_ratio_faithful (o : Ω) :
    PrimePower.Faithful (fun i : Ω => (α+i.val)/(α+o.val)) ((s*s)^d-1) := by
  have ha : α ≠ 0 := by simpa using Power.beta_ne sz hinj
  have he (i : Ω) : (α+i.val)/(α+o.val) = (1+α⁻¹*i.val)/(1+α⁻¹*o.val) := by
    rw [← scaled ha, ← scaled ha, mul_div_mul_left _ _ ha]
  simp_rw [he]
  exact ratio_faithful sz hbound hΩ hβ hinj o

variable {L : ℕ} (hL : L ∣ (s*s)^d-1)
  (W : Projection K ((s*s)^d-1) L)

include hL

/-- The differences of sampled logarithms are primitive even when
every value has been shifted by an unknown additive constant. -/
theorem affine_primitive {t : Ω → ZMod L} (o : Ω)
    (ht : ∃ a b : ZMod L, IsUnit a ∧ ∀ i : Ω, t i = a * W.log (α+i.val) + b) :
    Presentation.Primitive (fun i => t i - t o) := by
  let N := (s*s)^d-1
  let r := fun i : Ω => (α+i.val)/(α+o.val)
  have hr (i : Ω) : r i ≠ 0 := div_ne_zero (shift_ne sz hΩ hinj i) (shift_ne sz hΩ hinj o)
  have hf : PrimePower.Faithful r (N/L * L) := by
    rw [Nat.div_mul_cancel hL]
    exact shifted_ratio_faithful sz hbound hΩ hβ hinj o
  have hp : 0 < N/L * L := by rw [Nat.div_mul_cancel hL]; exact Power.period_pos sz
  have he (i : Ω) : W.γ ^ (W.log (r i)).val = (r i)^(N/L) := W.value _ (hr i)
  apply BinaryHermite.Primitive.of_relative hp hf W.γ W.order he
  obtain ⟨a, b, ha, ht⟩ := ht
  refine ⟨a, ha, fun i => ?_⟩
  have h := W.add (r i) (α+o.val) (hr i) (shift_ne sz hΩ hinj o)
  have hm : r i * (α+o.val) = α+i.val := div_mul_cancel₀ _ (shift_ne sz hΩ hinj o)
  rw [hm] at h
  rw [ht i, ht o, h]
  ring

omit sz hbound hΩ hβ hinj hL in
/-- The common scalar table can be centered using any sample. -/
def center {ι : Type*} (o : ι) : (ι → ZMod L) →ₗ[ZMod L] (ι → ZMod L) where
  toFun t i := t i - t o
  map_add' := by
    intro a b
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro a b
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sub]

/-- Any scalar column block admitting such a linear readout is
primitive. The conclusion does not depend on the decoder. -/
theorem scalar_primitive {J : Type*} (P : (J → ZMod L) →ₗ[ZMod L] (Ω → ZMod L))
    {v : J → ZMod L}
    (ht : ∃ a b : ZMod L, IsUnit a ∧ ∀ i : Ω, P v i = a * W.log (α+i.val) + b) :
    Presentation.Primitive v := by
  obtain ⟨o, ho⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt (hbound.card sz))
  exact BinaryHermite.Primitive.input_of_primitive ((center (⟨o, ho⟩ : Ω)).comp P)
    (affine_primitive sz hbound hΩ hβ hinj hL W ⟨o, ho⟩ ht)

theorem scalar_certificate {J : Type*} [Fintype J]
    (P : (J → ZMod L) →ₗ[ZMod L] (Ω → ZMod L)) {v : J → ZMod L}
    (ht : ∃ a b : ZMod L, IsUnit a ∧ ∀ i : Ω, P v i = a * W.log (α+i.val) + b) :
    ∃ w : J → ZMod L, w ⬝ᵥ v = 1 := by
  let _ : NeZero L := ⟨(Nat.pos_of_dvd_of_pos hL (Power.period_pos sz)).ne'⟩
  exact (Presentation.primitive_iff_surjective v).mp
    (scalar_primitive sz hbound hΩ hβ hinj hL W P ht) 1

end Shifted

end BinaryTwo.DirectSeparation
