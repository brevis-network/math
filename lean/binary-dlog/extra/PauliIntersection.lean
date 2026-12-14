import PauliBasic

/-!
# Intersection bound for an irreducible projective action

Subtract a linear dimension penalty from the mean intersection dimension.
The resulting function is supermodular, so its maximizers are closed under
sums. A maximal one is invariant and hence either zero or the whole space.
The proof uses only finite dimensionality over the coefficient field.
-/

noncomputable section

namespace Pauli

open scoped BigOperators

section Helpers

variable {F E H : Type} [Field F] [AddCommGroup E] [Module F E]

theorem rdim_inf_supermodular [FiniteDimensional F E] (U V W : Submodule F E) :
    rdim (U ⊓ W) + rdim (V ⊓ W) ≤
      rdim ((U ⊔ V) ⊓ W) + rdim ((U ⊓ V) ⊓ W) := by
  have h : (U ⊓ W) ⊔ (V ⊓ W) ≤ (U ⊔ V) ⊓ W :=
    le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le inf_le_right inf_le_right)
  rw [← rdim_sup_inf, inf_inf_distrib_right U V W]
  exact add_le_add (rdim_mono h) le_rfl

variable [Fintype H]

private def excess (g : H → E ≃ₗ[F] E) (B : Submodule F E) (c : ℝ)
    (U : Submodule F E) : ℝ :=
  (𝔼 y, rdim (U ⊓ act g y B)) - rdim U * c

/-- All the relevant dimensions belong to a fixed finite interval, even
when there are infinitely many subspaces. -/
private theorem excess_finite [FiniteDimensional F E] (g : H → E ≃ₗ[F] E)
    (B : Submodule F E) (c : ℝ) : (Set.range (excess g B c)).Finite := by
  let D := Fin (Module.finrank F E + 1)
  let dim (U : Submodule F E) : D := ⟨_, Nat.lt_succ_of_le U.finrank_le⟩
  let value (p : (H → D) × D) : ℝ := (𝔼 y, ((p.1 y).val : ℝ)) - p.2.val * c
  refine (Set.finite_range value).subset (Set.range_subset_iff.mpr ?_)
  intro U
  exact ⟨(fun y => dim (U ⊓ act g y B), dim U), rfl⟩

private theorem excess_supermodular [FiniteDimensional F E] (g : H → E ≃ₗ[F] E)
    (B : Submodule F E) (c : ℝ) (U V : Submodule F E) :
    excess g B c U + excess g B c V ≤ excess g B c (U ⊔ V) + excess g B c (U ⊓ V) := by
  unfold excess
  rw [sub_add_sub_comm, sub_add_sub_comm, ← add_mul, ← add_mul, rdim_sup_inf,
    ← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  exact sub_le_sub (Finset.expect_le_expect fun _ _ => rdim_inf_supermodular _ _ _) le_rfl

variable [AddCommGroup H]

private theorem excess_act (g : H → E ≃ₗ[F] E) (hp : ProjectiveLaw g)
    (B : Submodule F E) (c : ℝ) (x : H) (U : Submodule F E) :
    excess g B c (act g x U) = excess g B c U := by
  unfold excess
  rw [rdim_act]
  congr 1
  symm
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ ?_
  intro y
  change rdim (U ⊓ act g y B) = rdim (act g x U ⊓ act g (x + y) B)
  rw [← hp.add, ← act_inf, rdim_act]

variable [FiniteDimensional F E]

private theorem excess_maximizer (g : H → E ≃ₗ[F] E) (hp : ProjectiveLaw g)
    (B : Submodule F E) (c : ℝ) :
    ∃ W, (∀ x, act g x W = W) ∧ ∀ U, excess g B c U ≤ excess g B c W := by
  let f := excess g B c
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ id (excess_finite g B c) (Set.range_nonempty _)
  have hle (U : Submodule F E) : f U ≤ m := hmax _ ⟨U, rfl⟩
  -- Subspaces satisfy the ascending chain condition, so a maximal
  -- maximizer exists without choosing an order on the subspaces.
  obtain ⟨W, hw, hW⟩ := wellFounded_gt.has_min {U | f U = m} hm
  change f W = m at hw
  refine ⟨W, ?_, fun U => (hle U).trans_eq hw.symm⟩
  intro x
  have hx : f (act g x W) = m := (excess_act g hp B c x W).trans hw
  have hsup : f (W ⊔ act g x W) = m := by
    have h : f W + f (act g x W) ≤ f (W ⊔ act g x W) + f (W ⊓ act g x W) :=
      excess_supermodular g B c W (act g x W)
    exact (hle _).antisymm (by linarith only [h, hw, hx, hle (W ⊓ act g x W)])
  have he : W = W ⊔ act g x W := eq_of_le_of_not_lt le_sup_left (hW _ hsup)
  exact Submodule.eq_of_le_of_finrank_le (le_sup_right.trans he.ge) ((g x).finrank_map_eq W).ge

end Helpers

/-- The mean dimension of the intersection with a uniform translate
is bounded by the product of the dimensions divided by the ambient rank. -/
theorem intersection_bound {F E H : Type} [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] [Nontrivial E] [AddCommGroup H] [Fintype H]
    (g : H → E ≃ₗ[F] E) (hp : ProjectiveLaw g)
    (hi : NoInvariant g) (A B : Submodule F E) :
    (𝔼 y, rdim (A ⊓ act g y B)) ≤ rdim A * rdim B / (Module.finrank F E : ℝ) := by
  let c := rdim B / (Module.finrank F E : ℝ)
  obtain ⟨W, hinv, hmax⟩ := excess_maximizer g hp B c
  have hz : excess g B c W = 0 := by
    rcases hi W hinv with rfl | rfl
    · simp only [excess, bot_inf_eq, Fintype.expect_const]
      simp [rdim]
    · have hn : (Module.finrank F E : ℝ) ≠ 0 := by
        exact_mod_cast (Module.finrank_pos (R := F) (M := E)).ne'
      simp only [excess, top_inf_eq, rdim_act, Fintype.expect_const, c]
      rw [show rdim (⊤ : Submodule F E) = (Module.finrank F E : ℝ) by simp [rdim],
        mul_div_cancel₀ _ hn, sub_self]
  simpa only [c, ← mul_div_assoc] using sub_nonpos.mp ((hmax A).trans_eq hz)

end Pauli
