import BinaryHermite.ScalarSolve

/-!
# Generation by ratios of the sample factors

Recovery up to common nonzero scaling forces the ratios to generate.
One fixed denominator suffices. After projection, the differences of
logarithms are primitive even when all the supplied coordinates include
a common, unknown additive term.
-/

namespace BinaryHermite

open BinaryLog BinaryKummer BinaryHecke.Parameters

namespace Normalize

variable {K : Type*} [Field K] {Ω : Finset K} {β : K} {N : ℕ}

/-- Fix any one sample as denominator. -/
def ratio (β : K) (j i : Ω) : K := (1+β*i.val)/(1+β*j.val)

theorem ratio_faithful (hs : Separates Ω β N) (hN : 0 < N)
    (ha : ∀ z ∈ Ω, (1+β*z)^N = 1) (j : Ω) :
    PrimePower.Faithful (ratio β j) N := by
  have hj := PrimePower.period_nonzero hN (ha j.val j.property)
  intro t ht
  apply Nat.dvd_of_mod_eq_zero
  apply hs _ (Nat.mod_lt t hN) 0 hN 1 ((1+β*j.val)^t) one_ne_zero (pow_ne_zero t hj)
  intro z hz
  have he := ht ⟨z,hz⟩
  change ((1+β*z)/(1+β*j.val))^t = 1 at he
  rw [div_pow,div_eq_iff (pow_ne_zero t hj),one_mul] at he
  rw [one_mul,pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (ha z hz),he,pow_zero,mul_one]

theorem pairs_faithful (hs : Separates Ω β N) (hN : 0 < N)
    (ha : ∀ z ∈ Ω, (1+β*z)^N = 1) :
    PrimePower.Faithful (fun ij : Ω × Ω => ratio β ij.2 ij.1) N := by
  intro t ht
  by_cases h : Ω.Nonempty
  · obtain ⟨j,hj⟩ := h
    exact ratio_faithful hs hN ha ⟨j,hj⟩ t (fun i => ht (i,⟨j,hj⟩))
  · have hn : N=1 := by
      by_contra hn
      exact zero_ne_one (hs 0 hN 1 (by omega) 1 1 one_ne_zero one_ne_zero
        (fun z hz => (h ⟨z,hz⟩).elim))
    rw [hn]
    exact one_dvd _

variable [Fintype K]

/-- Joint order equal to the field group order forces generation. -/
theorem closure_of_faithful {I : Type*} (v : I → Kˣ)
    (hK : Fintype.card K-1=N)
    (hf : PrimePower.Faithful (fun i => (v i:K)) N) :
    Subgroup.closure (Set.range v) = ⊤ := by
  let H := Subgroup.closure (Set.range v)
  have hd : N ∣ Nat.card H := by
    apply hf
    intro i
    let u : H := ⟨v i,Subgroup.subset_closure (Set.mem_range_self _)⟩
    have hu : u ^ Nat.card H = 1 := pow_card_eq_one'
    have he : v i ^ Nat.card H = 1 := congrArg Subtype.val hu
    rw [← Units.val_pow_eq_pow_val,he,Units.val_one]
  have hle := Nat.le_of_dvd (Nat.card_pos (α := H)) hd
  have hcard : Nat.card Kˣ = N := by rw [Nat.card_units,Nat.card_eq_fintype_card,hK]
  exact H.eq_top_of_card_eq (Nat.le_antisymm H.card_le_card_group (hcard ▸ hle))

theorem ratios_generate (hs : Separates Ω β N) (hK : Fintype.card K-1=N)
    (hne : ∀ z ∈ Ω, 1+β*z ≠ 0) (j : Ω) :
    Subgroup.closure (Set.range fun i : Ω =>
      Units.mk0 (ratio β j i) (div_ne_zero (hne _ i.property) (hne _ j.property))) = ⊤ := by
  have hN : 0 < N := by rw [← hK]; exact Nat.sub_pos_of_lt Fintype.one_lt_card
  exact closure_of_faithful _ hK (ratio_faithful hs hN
    (fun z hz => by rw [← hK]; exact FiniteField.pow_card_sub_one_eq_one _ (hne z hz)) j)

/-- All pairwise quotients generate, with no condition on the size
of the sample set beyond the recovery hypothesis itself. -/
theorem pairs_generate (hs : Separates Ω β N) (hK : Fintype.card K-1=N)
    (hne : ∀ z ∈ Ω, 1+β*z ≠ 0) :
    Subgroup.closure (Set.range fun ij : Ω × Ω =>
      Units.mk0 (ratio β ij.2 ij.1) (div_ne_zero (hne _ ij.1.property)
        (hne _ ij.2.property))) = ⊤ := by
  have hN : 0 < N := by rw [← hK]; exact Nat.sub_pos_of_lt Fintype.one_lt_card
  exact closure_of_faithful _ hK (pairs_faithful hs hN
    (fun z hz => by rw [← hK]; exact FiniteField.pow_card_sub_one_eq_one _ (hne z hz)))

end Normalize

namespace Scalars

variable {n a q d C : ℕ} {K : Type*} [Field K] [Fintype K] {Ω : Finset K} {α : K}
  {recover : (K → K) → ℕ}

/-- A common additive term disappears on subtraction. The resulting
logarithms generate the whole coefficient ring at the retained order. -/
theorem differences_primitive (s : Scalars n a q d C)
    (hrec : Normalize.RecoverSpec Ω α⁻¹ (q^d-1) recover) (hα : α ≠ 0)
    (hn : ∀ z ∈ Ω, α+z ≠ 0) (hK : Fintype.card K = q^d)
    (W : Projection K (q^d-1) (remaining n q C)) (j : Ω)
    (v : Ω → ZMod (remaining n q C)) (t b : ZMod (remaining n q C)) (ht : IsUnit t)
    (hv : ∀ i, v i = b + t * W.log (α+i.val)) :
    Presentation.Primitive (fun i => v i - v j) := by
  let _ : NeZero (remaining n q C) := ⟨s.remaining_pos.ne'⟩
  let R := fun i : Ω => (α+i.val)/(α+j.val)
  have hratio : R = Normalize.ratio α⁻¹ j := by
    funext i
    unfold R Normalize.ratio
    rw [← Normalize.shift_eq hα i.val,← Normalize.shift_eq hα j.val,
      mul_div_mul_left _ _ hα]
  have hper (z : K) (hz : z ∈ Ω) : (1+α⁻¹*z)^(q^d-1)=1 := by
    rw [← hK]
    apply FiniteField.pow_card_sub_one_eq_one
    exact right_ne_zero_of_mul (show α*(1+α⁻¹*z) ≠ 0 by
      rw [Normalize.shift_eq hα]; exact hn z hz)
  have hf : PrimePower.Faithful R (q^d-1) := by
    rw [hratio]
    exact Normalize.ratio_faithful hrec.separates s.full_order_pos hper j
  have hpr := PrimePower.faithful_project R s.full_order_pos s.group_dvd hf
  rw [← s.smooth_mul] at hpr
  obtain ⟨g,hg,hval⟩ := Primitive.unit_rescale W.γ W.order t ht
  have hM : 0 < smooth n q C * remaining n q C := by rw [s.smooth_mul]; exact s.M_pos
  refine Primitive.power_primitive hM hpr (show g^remaining n q C=1 from hg ▸
    pow_orderOf_eq_one g) ?_
  intro i
  have hi : R i ≠ 0 := div_ne_zero (hn _ i.property) (hn _ j.property)
  have hl : W.log (α+i.val) - W.log (α+j.val) = W.log (R i) := by
    rw [sub_eq_iff_eq_add,← W.add _ _ hi (hn _ j.property)]
    unfold R
    rw [div_mul_cancel₀ _ (hn _ j.property)]
  rw [hv,hv,add_sub_add_left_eq_sub,← mul_sub,hl,hval,W.value _ hi,s.projection_power,
    pow_mul,s.smooth_mul]
  rfl

end Scalars
end BinaryHermite
