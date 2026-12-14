import BinaryCircle.NuLabels

/-!
# Identifying the quadratic-field labels with their geometric images

The finite field J has size q². Its embedding into L over k is fixed
by the scalar tower. All equivalences below agree pointwise with
scalar extension, including at infinity.
-/

namespace BinaryCircle.NuLabels

open BinaryHecke BinaryHecke.Model BinaryCircle.Nu

variable {k J L : Type*} [Field k] [Field J] [Field L]
  [Algebra k J] [Algebra k L] [Algebra J L] [IsScalarTower k J L]
  [Fintype k] [Fintype J] [DecidableEq J] [DecidableEq L]
  {A C : k} {q : ℕ} {p : Point L A C →+ Point L A C}
  (hk : Fintype.card k=q) (hJ : Fintype.card J=q^2) (hp : p=π L A C)

include hk hJ hp in
theorem extend_quadratic (P : Point J A C) :
    Model.extend J L A C P ∈ Gamma p := by
  rw [mem_Gamma,hp,extend_comm,extend_comm,frob_square hk hJ]

include hk hJ hp in
theorem descend_quadratic (P : Point L A C) (hP : P ∈ Gamma p) :
    ∃ Z : Point J A C, Model.extend J L A C Z=P := by
  rw [mem_Gamma,hp] at hP
  apply Model.descend
  · rw [hJ,← hk,pow_two,pow_mul,← x_frob,← x_frob,hP]
  · rw [hJ,← hk,pow_two,pow_mul,← y_frob,← y_frob,hP]

noncomputable def quadHom : Point J A C →+ Gamma p where
  toFun P := ⟨Model.extend J L A C P,extend_quadratic hk hJ hp P⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

noncomputable def quadEquivOf : Point J A C ≃+ Gamma p :=
  AddEquiv.ofBijective (quadHom hk hJ hp) (by
    constructor
    · exact fun _ _ h => Model.extend_injective (L:=L)
        (congrArg (fun z : Gamma p => z.val) h)
    · intro P
      obtain ⟨Z,hZ⟩ := descend_quadratic hk hJ hp P.val P.property
      exact ⟨Z,Subtype.ext hZ⟩)

noncomputable def twistHom : T (π J A C) →+ T p where
  toFun P := ⟨Model.extend J L A C P.val,(mem_T _ _).mpr (by
    rw [hp,extend_comm,anti,map_neg])⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

noncomputable def twistEquivOf : T (π J A C) ≃+ T p :=
  AddEquiv.ofBijective (twistHom (J:=J) hp) (by
    constructor
    · exact fun _ _ h => Subtype.ext (Model.extend_injective (L:=L)
        (congrArg (fun z : T p => z.val) h))
    · intro P
      obtain ⟨Z,hZ⟩ := descend_quadratic hk hJ hp P.val (inclT p P).property
      have h : Z ∈ T (π J A C) := by
        rw [mem_T]
        apply Model.extend_injective (L:=L)
        rw [← extend_comm,hZ,← hp,anti,map_neg,hZ]
      exact ⟨⟨Z,h⟩,Subtype.ext hZ⟩)

noncomputable def quadEquiv : Point J A C ≃+ Gamma (π L A C) := quadEquivOf hk hJ rfl
noncomputable def twistEquiv : T (π J A C) ≃+ T (π L A C) := twistEquivOf hk hJ rfl

include hk hJ hp in
theorem quad_val (Z : Point J A C) :
    (quadEquivOf hk hJ hp Z : Point L A C)=Model.extend J L A C Z := rfl

include hk hJ hp in
theorem twist_val (Z : T (π J A C)) :
    (twistEquivOf hk hJ hp Z : Point L A C)=Model.extend J L A C Z.val := rfl

end BinaryCircle.NuLabels

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryCircle.NuLabels

variable {k J K L : Type*} [Field k] [Field J] [Field K] [Field L]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra J L] [Algebra K L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [Fintype J] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {A C : k} {q d n : ℕ} {D₀ : Elliptic.Data q d (Point K A C) K}
  (S : Extension L D₀ n) (hk : Fintype.card k=q) (hJ : Fintype.card J=q^2)

noncomputable def α : T (π J A S.R.C₁) ≃+ T S.R.Z.π' :=
  twistEquivOf hk hJ S.R.target_frob

noncomputable def β : Point J A S.R.C₁ ≃+ Gamma S.R.Z.π' :=
  quadEquivOf hk hJ S.R.target_frob

theorem β_val (Z : Point J A S.R.C₁) :
    (S.β hk hJ Z : Point L A S.R.C₁)=Model.extend J L A S.R.C₁ Z := rfl

theorem α_val (Z : T (π J A S.R.C₁)) :
    (S.α hk hJ Z : Point L A S.R.C₁)=Model.extend J L A S.R.C₁ Z.val := rfl

variable [CharP k 2] (hc : S.R.C₁ ≠ 0)

theorem β_incl (t : T (π J A S.R.C₁)) :
    S.β hk hJ ((NuLabels.geometry A hc hk hJ).ι t)=inclT S.R.Z.π' (S.α hk hJ t) := rfl

theorem β_sigma (z : Point J A S.R.C₁) :
    S.β hk hJ ((NuLabels.geometry A hc hk hJ).σ z)=sigma S.R.Z.π' (S.β hk hJ z) := by
  apply Subtype.ext
  rw [β_val,sigma_val,β_val]
  change Model.extend J L A S.R.C₁ (-power A hc q z)=_
  rw [power_eq hk,map_neg,← extend_comm,S.R.target_frob]

theorem β_trace (z : Point J A S.R.C₁) :
    S.α hk hJ ((NuLabels.geometry A hc hk hJ).tr z)=tr S.R.Z.π' (S.β hk hJ z) := by
  apply Subtype.ext
  rw [α_val,tr_val,β_val]
  change Model.extend J L A S.R.C₁ (z-power A hc q z)=_
  rw [power_eq hk,map_sub,← extend_comm,S.R.target_frob]

end BinaryCircle.Nu.Extension
