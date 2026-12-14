import PauliBasic

/-!
# Joint supermodularity and a common auxiliary translation

The image of a componentwise join is the join of the two images.
The image of a meet lies in the meet of the images. The dimension
formula therefore proves joint supermodularity directly. A shift
fixing a prescribed label preserves the average over all directions.
-/

noncomputable section

namespace Pauli

open scoped BigOperators
open Finset

variable {K H F E : Type} [Field F] [AddCommGroup E] [Module F E]

theorem rdim_iSup_le [FiniteDimensional F E] {ι : Type} [Fintype ι]
    (V : ι → Submodule F E) : rdim (⨆ t, V t) ≤ ∑ t, rdim (V t) := by
  classical
  rw [← sup_univ_eq_iSup]
  suffices ∀ S : Finset ι, rdim (S.sup V) ≤ ∑ t ∈ S, rdim (V t) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [rdim]
  | @insert t S ht ih =>
    rw [sup_insert, sum_insert ht]
    exact (rdim_sup_le _ _).trans (add_le_add le_rfl ih)

variable [Field K] [AddCommGroup H] [Module K H] (g : H → E ≃ₗ[F] E)
  (U V : K → Submodule F E)

theorem spread_sup (x : H) :
    spread g (U ⊔ V) x = spread g U x ⊔ spread g V x := by
  simp only [spread, Pi.sup_apply, act_sup, iSup_sup_eq]

theorem spread_inf_le (x : H) :
    spread g (U ⊓ V) x ≤ spread g U x ⊓ spread g V x := by
  simp only [spread, Pi.inf_apply, act_inf]
  exact le_inf (iSup_mono fun _ => inf_le_left) (iSup_mono fun _ => inf_le_right)

/-- On component `j` the translation is zero. For any other component
the parameter is multiplied by a nonzero field element. -/
def shear (j : K) (y : H) (t : K) : Submodule F E :=
  act g ((t-j) • y) (U t)

theorem shear_fixed (hp : ProjectiveLaw g) (j : K) (y : H) :
    shear g U j y j = U j := by simp [shear, hp.zero]

theorem spread_shear (hp : ProjectiveLaw g) (j : K) (y x : H) :
    spread g (shear g U j y) x = act g ((-j) • y) (spread g U (x+y)) := by
  simp only [spread, shear, act_iSup, hp.add]
  apply iSup_congr
  intro t
  rw [sub_smul, neg_smul, smul_add, sub_eq_add_neg]
  congr 1
  abel

variable [Fintype K]

theorem gap_shear (hp : ProjectiveLaw g) (j : K) (y x : H) :
    gap g (shear g U j y) x = gap g U (x + y) := by
  rw [gap, gap, spread_shear g U hp, rdim_act]
  simp only [shear, rdim_act]

section Dimension

variable [FiniteDimensional F E]

theorem gap_nonneg (x : H) : 0 ≤ gap g U x := by
  apply sub_nonneg.mpr
  simpa only [spread, rdim_act] using rdim_iSup_le (fun t => act g (t • x) (U t))

theorem gap_supermodular (x : H) :
    gap g U x + gap g V x ≤ gap g (U ⊔ V) x + gap g (U ⊓ V) x := by
  have hsum : (∑ t, rdim (U t ⊔ V t)) + (∑ t, rdim (U t ⊓ V t)) =
      (∑ t, rdim (U t)) + (∑ t, rdim (V t)) := by
    simp only [← sum_add_distrib, rdim_sup_inf]
  have hm := rdim_mono (spread_inf_le g U V x)
  have hd := rdim_sup_inf (spread g U x) (spread g V x)
  simp only [gap, Pi.sup_apply, Pi.inf_apply, spread_sup]
  linarith

/-- The image contains the translate of the prescribed component. -/
theorem gap_le_erase [DecidableEq K] (j : K) (x : H) :
    gap g U x ≤ ∑ t ∈ univ.erase j, rdim (U t) := by
  have hle : act g (j • x) (U j) ≤ spread g U x := le_iSup (fun t => act g (t • x) (U t)) j
  have hd := rdim_mono hle
  rw [rdim_act] at hd
  rw [gap, ← sum_erase_add univ (fun t => rdim (U t)) (mem_univ j)]
  linarith

end Dimension

variable [Fintype H]

theorem defect_shear (hp : ProjectiveLaw g) (j : K) (y : H) :
    defect g (shear g U j y) = defect g U :=
  Fintype.expect_equiv (Equiv.addRight y) _ _ (gap_shear g U hp j y)

theorem defect_le (R : ℝ) (h : ∀ t, rdim (U t) ≤ R) :
    defect g U ≤ Fintype.card K * R := by
  apply expect_le univ_nonempty
  intro x _
  refine (sub_le_self _ (rdim_nonneg (spread g U x))).trans ?_
  simpa only [card_univ, nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun t => rdim (U t)) R (fun t _ => h t)

variable [FiniteDimensional F E]

theorem defect_supermodular :
    defect g U + defect g V ≤ defect g (U ⊔ V) + defect g (U ⊓ V) := by
  unfold defect
  rw [← expect_add_distrib, ← expect_add_distrib]
  exact expect_le_expect fun x _ => gap_supermodular g U V x

theorem defect_le_erase [DecidableEq K] (j : K) :
    defect g U ≤ ∑ t ∈ univ.erase j, rdim (U t) :=
  expect_le univ_nonempty fun x _ => gap_le_erase g U j x

/-- The expectation is over one common `y`. Linearity of expectation
suffices because each fixed nonzero multiplier gives a permutation. -/
theorem common_shift [DecidableEq K]
    (hint : ∀ A : Submodule F E, (𝔼 y, rdim (A ⊓ act g y A)) ≤
      rdim A * rdim A / (Module.finrank F E : ℝ)) (j : K) :
    ∃ y, defect g (U ⊓ shear g U j y) ≤
      ∑ t ∈ univ.erase j, rdim (U t) * rdim (U t) / (Module.finrank F E : ℝ) := by
  have havg : (𝔼 y, ∑ t ∈ univ.erase j, rdim (U t ⊓ shear g U j y t)) ≤
      ∑ t ∈ univ.erase j, rdim (U t) * rdim (U t) / (Module.finrank F E : ℝ) := by
    rw [expect_sum_comm]
    apply sum_le_sum
    intro t ht
    have hn := sub_ne_zero.mpr (mem_erase.mp ht).1
    refine le_trans ?_ (hint (U t))
    exact (Fintype.expect_equiv (Equiv.smulRight (β := H) hn)
      (fun y => rdim (U t ⊓ shear g U j y t)) (fun y => rdim (U t ⊓ act g y (U t)))
      (fun _ => rfl)).le
  obtain ⟨y, _, hy⟩ := exists_le_of_expect_le univ_nonempty havg
  exact ⟨y, (defect_le_erase g _ j).trans hy⟩

end Pauli
