import BinaryCircle.NuExtended
import BinaryCircle.NuLifts

/-!
# Finite point groups and all ν lifts in the embedded model

This file transports the point-count and orbit identities to the
extension of a fixed finite-field search result. In particular a
quadratic point of the source already comes from the chosen finite
extension whenever its degree d is even.
-/

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model

variable {k J L : Type*} [Field k] [Field J] [Field L]
  [Algebra k J] [Algebra k L] [Algebra J L] [IsScalarTower k J L]
  [Fintype k] [DecidableEq J] [DecidableEq L] {A C : k} {q d n : ℕ}
  {D₀ : Elliptic.Data q d (Point J A C) J} (S : Extension L D₀ n)

theorem source_injective : Function.Injective S.R.D.π := by
  rw [S.R.source_frob]
  exact WeierstrassCurve.Affine.Point.map_injective (W' := curve A C)
    (FiniteField.frobeniusAlgHom k L)

theorem target_injective : Function.Injective S.R.Z.π' := by
  rw [S.R.target_frob]
  exact WeierstrassCurve.Affine.Point.map_injective (W' := curve A S.R.C₁)
    (FiniteField.frobeniusAlgHom k L)

theorem sourceT_injective : Function.Injective S.sourceT := by
  intro x y h
  exact extendSource_injective D₀ (L:=L) (congrArg Subtype.val h)

theorem sourceT_surjective [Fintype J] (hk : Fintype.card k=q)
    (hJ : Fintype.card J=q^d) (he : d=2*n) : Function.Surjective S.sourceT := by
  intro V
  have hm : π L A C V.val= -V.val := by rw [← S.R.source_frob]; exact anti _ V
  have h₂ : (⇑(π L A C))^[2] V.val=V.val := by
    change π L A C (π L A C V.val)=_
    rw [hm,map_neg,hm,neg_neg]
  have hd : (⇑(π L A C))^[d] V.val=V.val := by
    have hi : (⇑(π L A C))^[d] = (⇑(π L A C))^[2*n] := by rw [he]
    rw [hi,Function.iterate_mul]
    exact Function.iterate_fixed h₂ _
  have hcoord (f : Point L A C → L) (hf : ∀ Z, f (π L A C Z)=f Z^Fintype.card k) :
      f V.val ^ Fintype.card J=f V.val := by
    have hiter (i : ℕ) : f V.val ^ (q^i)=f ((⇑(π L A C))^[i] V.val) := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ,pow_mul,ih,Function.iterate_succ_apply',hf,hk]
    rw [hJ,hiter,hd]
  obtain ⟨U,hu⟩ := Model.descend (K:=J) V.val (hcoord x x_frob) (hcoord y y_frob)
  have ht : U ∈ D₀.twist := by
    rw [D₀.mem_twist,S.frob]
    apply Model.extend_injective (L:=L)
    rw [← extend_comm,hu,hm,map_neg,hu]
  exact ⟨⟨U,ht⟩,Subtype.ext hu⟩

variable [CharP L 2]

theorem finite_source : Finite (G S.R.D.π) := by
  rw [S.R.source_frob]
  exact finite_G A C

theorem finite_rational : Finite (G S.R.Z.π') := by
  rw [S.R.target_frob]
  exact finite_G A S.R.C₁

theorem finite_twist : Finite (T S.R.Z.π') := by
  rw [S.R.target_frob]
  exact finite_T A S.R.C₁

theorem finite_quadratic : Finite (Gamma S.R.Z.π') := by
  rw [S.R.target_frob]
  exact finite_gamma A S.R.C₁

theorem finite_lifts : Finite (ν S.R.Z S.onto).ker := by
  let : Finite (G S.R.Z.π') := S.finite_rational
  let f (i : (ν S.R.Z S.onto).ker) : G S.R.Z.π' :=
    ⟨i.val,(mem_G _ _).mpr (kernel_fixed S.R.Z S.onto i)⟩
  exact Finite.of_injective f (fun _ _ h =>
    Subtype.ext (congrArg (fun V : G S.R.Z.π' => V.val) h))

theorem source_size (hk : Fintype.card k=q) :
    0 < Nat.card (G S.R.D.π) ∧ Nat.card (G S.R.D.π) ≤ 2*q := by
  have : Finite (G S.R.D.π) := S.finite_source
  refine ⟨Nat.card_pos,?_⟩
  rw [S.R.source_frob,← hk]
  exact G_bound A C

theorem twist_bound (hk : Fintype.card k=q) : Nat.card (T S.R.Z.π') ≤ 2*q := by
  rw [S.R.target_frob]
  conv_rhs => rw [← hk]
  exact T_bound A S.R.C₁

theorem kernel_bound (hk : Fintype.card k=q) : Nat.card (tr S.R.Z.π').ker ≤ 2*q := by
  rw [ker_card,S.R.target_frob]
  conv_rhs => rw [← hk]
  exact G_bound A S.R.C₁

theorem quadratic_bound (hk : Fintype.card k=q) :
    Nat.card (Gamma S.R.Z.π') ≤ 2*q^2 := by
  rw [S.R.target_frob]
  conv_rhs => rw [← hk]
  exact gamma_bound A S.R.C₁

variable [CharP k 2] [IsAlgClosed L]

omit [CharP L 2] in
theorem count (hk : Fintype.card k=q) :
    Nat.card (T S.R.Z.π') + Nat.card (tr S.R.Z.π').ker=2*q+2 := by
  rw [S.R.target_frob]
  conv_rhs => rw [← hk]
  exact point_count A S.R.ne

theorem size :
    Nat.card (Gamma S.R.Z.π') = Nat.card (G S.R.Z.π') * Nat.card (T S.R.Z.π') := by
  rw [S.R.target_frob]
  exact gammasize _ (lang_surjective A S.R.ne)

theorem lang_onto (hc : C ≠ 0) :
    Function.Surjective (S.R.D.π-AddMonoidHom.id (Point L A C)) := by
  rw [S.R.source_frob]
  exact lang_surjective A hc

theorem nu_onto (hc : C ≠ 0) : Function.Surjective (ν S.R.Z S.onto) :=
  ν_surjective S.R.Z S.onto (S.lang_onto hc)

noncomputable def normFibre (hc : C ≠ 0) :
    (ν S.R.Z S.onto).ker → Point L A S.R.C₁ := lifts S.R.Z S.onto (S.lang_onto hc)

theorem normFibre_spec (hc : C ≠ 0) (i : (ν S.R.Z S.onto).ker) :
    ν S.R.Z S.onto (S.normFibre hc i)=Model.extend J L A C D₀.P := by
  rw [normFibre,lifts_spec,S.P]

theorem normFibre_shift (hc : C ≠ 0) (i : (ν S.R.Z S.onto).ker) :
    S.R.Z.π' (S.normFibre hc i)=S.normFibre hc i+S.R.Z.A :=
  lifts_shift S.R.Z S.onto (S.lang_onto hc) i

theorem normFibre_away (hc : C ≠ 0) (hd : 4 < d) (i : (ν S.R.Z S.onto).ker) :
    S.R.Z.π' (S.R.Z.π' (S.R.Z.π' (S.R.Z.π' (S.normFibre hc i)))) ≠ S.normFibre hc i :=
  lifts_away S.R.Z S.onto (S.lang_onto hc) hd i

end BinaryCircle.Nu.Extension
