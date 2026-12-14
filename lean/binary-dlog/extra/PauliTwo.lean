import PauliIntersection
import Mathlib.FieldTheory.Finite.Basic

/-!
# The two-label case

When the only two labels are zero and one, each direct-sum gap is
an ordinary intersection dimension. The unconditional estimate then
follows immediately from irreducibility, without a rotation.
-/

namespace Pauli

theorem binary_card (K : Type) [Field K] [CharP K 2] [Fintype K] :
    Fintype.card K = 2 ∨ 4 ≤ Fintype.card K := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  have hd : 0 < Module.finrank (ZMod 2) K := Module.finrank_pos
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  by_cases he : Module.finrank (ZMod 2) K = 1
  · exact Or.inl (by rw [he, pow_one])
  · exact Or.inr (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2 ≤ Module.finrank (ZMod 2) K by omega))

theorem defect_two {K H F E : Type} [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] [Nontrivial E] [Field K] [Fintype K]
    [AddCommGroup H] [Fintype H] [Module K H]
    (g : H → E ≃ₗ[F] E) (hp : ProjectiveLaw g) (hi : NoInvariant g)
    (ha : Fintype.card K = 2) (V : Submodule F E) :
    defect g (fun _ : K => V) ≤ rdim V * rdim V / (Module.finrank F E : ℝ) := by
  classical
  have hu : (Finset.univ : Finset K) = {0, 1} :=
    (Finset.eq_univ_of_card _ (by simp [ha])).symm
  have hx (x : H) : gap g (fun _ : K => V) x = rdim (V ⊓ act g x V) := by
    unfold gap spread
    rw [← Finset.sup_univ_eq_iSup, hu]
    simp only [Finset.sum_insert (by simp : (0 : K) ∉ ({1} : Finset K)),
      Finset.sum_singleton, Finset.sup_insert, Finset.sup_singleton, zero_smul, one_smul, hp.zero]
    linarith only [rdim_sup_inf V (act g x V), rdim_act g x V]
  unfold defect
  simp_rw [hx]
  exact intersection_bound g hp hi V V

end Pauli
