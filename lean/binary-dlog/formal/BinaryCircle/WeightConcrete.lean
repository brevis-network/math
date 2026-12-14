import BinaryCircle.WeightNuPull
import BinaryCircle.WeightLang
import BinaryCircle.WeightQuotient
import BinaryCircle.WeightExtension
import BinaryCircle.PlanSections

/-!
# The true-solution certificate for the computed geometric plan

The cyclic quotient, the Lang map and all of the coefficient actions
are the ones on the two concrete Weierstrass models. No field map
along ν, divisor criterion, line formula, norm evaluation or section
comparison is supplied by the caller.
-/

noncomputable section

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryHermite Weight Weight.Divisors Weierstrass
open scoped WeierstrassCurve.Affine

variable {k K J L : Type} [Field k] [Field K] [Field J] [Field L]
    [CharP k 2] [CharP L 2] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] [Fintype k] [DecidableEq k] [DecidableEq K] [DecidableEq L]
    [IsAlgClosed L] {A C : k} {q d a n : ℕ} {D : Elliptic.Data q d (Point K A C) K}
    (S : Extension L D n) (P : Square n a q d)
    (base : k ≃ Fin q) (hc : C ≠ 0) (hd : 4 < d)

omit [DecidableEq k] in
include P base in
theorem nu_pullback [Fintype S.Lifts] :
    Isogeny.Pullback S.σ (S.stable (curve A C)) (S.stable (curve A S.R.C₁))
      (S.normFibre hc) (S.normFibre_away hc hd) (S.source_away hd) (S.nu_onto hc) := by
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have hq : 1 < q := hk ▸ Fintype.one_lt_card
  let _ : ((curve A C)⁄L).IsElliptic := Translation.base_elliptic hc
  let _ : ((curve A S.R.C₁)⁄L).IsElliptic := Translation.base_elliptic S.R.ne
  obtain ⟨ρ,hρ,hX,hS⟩ := quotient_field hc P.N_eq S.R S.onto
  obtain ⟨ξ,hξ,hY,hT⟩ := lang_field (L := L) A hc hk
  have H : Pulls S.R.Z.φ ρ := ⟨hρ,hS⟩
  have G : Pulls (π L A C - AddMonoidHom.id (Point L A C)) ξ := ⟨hξ,hT⟩
  have hker : S.R.Z.φ S.R.D.Q = 0 :=
    (S.R.Z.kernel _).mpr ⟨1,(one_smul _ _).symm⟩
  have hf : π L A C S.R.D.Q = S.R.D.Q := by rw [← S.R.source_frob,S.R.D.fixed]
  have hl (U) : ν S.R.Z S.onto (S.R.Z.φ U) = (π L A C - AddMonoidHom.id (Point L A C)) U := by
    rw [ν_phi,S.R.source_frob]
    rfl
  have hcomm (U) : (π L A C - AddMonoidHom.id (Point L A C)) (S.R.D.π U) =
      S.R.D.π ((π L A C - AddMonoidHom.id (Point L A C)) U) := by
    rw [S.R.source_frob,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply,AddMonoidHom.id_apply,map_sub]
  exact Isogeny.pullback H G hc S.R.ne S.onto hl (S.nu_onto hc)
    S.σ (S.stable (curve A C)) (S.stable (curve A S.R.C₁)) (S.σ_apply hk)
    (S.source_point hk) (S.target_point base S.σ (S.σ_apply hk))
    S.source_injective S.target_injective (fun U => (S.R.Z.comm U).symm) hcomm
    (ν_comm S.R.Z S.onto) (kernel_fixed S.R.Z S.onto) hq
    (H.velu_orders hc S.R.ne S.R.D.Q S.R.D.order hd hker hX)
    (lang_orders G hc S.R.D.Q S.R.D.order hd hk hf hY)
    (S.source_away hd) (S.normFibre hc) (S.normFibre_away hc hd)
    ((S.normFibre_spec hc 0).trans S.P.symm)

omit [DecidableEq k] in
theorem norm_translates :
    Isogeny.Translates (ν := ν S.R.Z S.onto) S.σ (S.stable (curve A S.R.C₁))
      (S.normFibre hc) (S.normFibre_away hc hd) := by
  apply Translation.target S.R.ne S.σ _ S.σ_card S.R.target_frob _ _
    (kernel_fixed S.R.Z S.onto)
  intro i
  simp only [normFibre,lifts,AddSubgroup.coe_zero,add_zero]

variable [CharP J 2] [Algebra k J] [Algebra J L] [IsScalarTower k J L]
    [Fintype K] [Fintype J] [DecidableEq J]
    (enc : J ≃ Fin (q^2)) (ι : J →+* K)
    (hι : ∀ z, algebraMap K L (ι z) = algebraMap J L z)

include hd in
theorem weighted_sections (hK : Fintype.card K = q^d) :
    (S.geometricPlan P base enc ι hι hc).Sections P.residueUnit := by
  have hk := (Fintype.card_congr base).trans (Fintype.card_fin _)
  have hq : 1 < q := hk ▸ Fintype.one_lt_card
  let _ : Finite (G S.R.D.π) := S.finite_source
  let _ : Fintype (G S.R.D.π) := Fintype.ofFinite _
  let _ : Finite S.Lifts := S.finite_lifts
  let _ : Fintype S.Lifts := Fintype.ofFinite _
  have hP := S.source_away hd
  have hp := S.R.D.frob_ne _ (ne_zero_of_away hP)
  have ht := Translation.source hc S.σ (S.stable (curve A C)) S.σ_card S.R.source_frob
    S.R.D.fixed hP hp S.R.D.lang
  obtain ⟨V,hV⟩ := rational.input hP S.σ (S.stable (curve A C)) (S.σ_apply hk)
    (S.source_point hk) S.source_injective (algebraMap K L) S.source_period hK
  have F := rational.functions hP S.σ (S.stable (curve A C)) (S.σ_apply hk)
    (S.source_point hk) (algebraMap K L) hq S.R.D.fixed hp V hV ht
  let T := S.norm_translates hc hd
  let B := Isogeny.along S.σ (S.stable (curve A C)) (S.stable (curve A S.R.C₁))
    (S.normFibre hc) (S.normFibre_away hc hd) hP (S.nu_onto hc) (algebraMap K L) hV F
    (S.σ_apply hk) S.source_injective (ν_comm S.R.Z S.onto)
    (S.target_point base S.σ (S.σ_apply hk)) T (S.nu_pullback P base hc hd)
  refine S.finite_sections P base enc ι hι hc hd S.σ (S.stable (curve A S.R.C₁))
    (S.σ_apply hk) (F.source S.source_injective)
    (B.cover F S.source_injective (ν_comm S.R.Z S.onto)) ?_ (S.line hd V hV)
  intro g i
  change evaluated.value (reindex i (Isogeny.translateFamily S.σ (S.stable (curve A S.R.C₁))
    (S.normFibre hc) (S.normFibre_away hc hd) T g) 0) = _
  rw [reindex_zero]
  rfl

end BinaryCircle.Nu.Extension
