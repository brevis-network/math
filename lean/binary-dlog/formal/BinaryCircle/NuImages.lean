import BinaryCircle.NuRead

/-!
# Computing the image of the rational subgroup

The base-field list is obtained from q² affine tests and the origin.
Each image is read using the same trace routine as the marked point.
An input list of all elements of the ambient degree-d extension is never
required.
-/

namespace BinaryCircle.NuImages

open BinaryHecke BinaryHecke.Model BinaryCircle.Nu

variable {k K J : Type*} [Field k] [Field K] [Field J] [Algebra k K] [Algebra k J]
  [DecidableEq K] [DecidableEq J] [CharP k 2] {A C C₁ : k} {q d : ℕ}
  (enc : J ≃ Fin (q^2)) (ι : J →+* K) (D₀ : Elliptic.Data q d (Point K A C) K)

def rational (base : k ≃ Fin q) (A : k) (hc : C ≠ 0) : List (Point K A C) :=
  (0 :: (CurveSearch.pairs base).map
    (fun z => Model.mk A hc (algebraMap k K z.1) (algebraMap k K z.2))).dedup

def images (hc₁ : C₁ ≠ 0) (base : k ≃ Fin q) (hc : C ≠ 0) : List (Point J A C₁) :=
  ((rational base A hc).map (readPoint enc ι D₀ hc₁)).dedup

theorem images_length (hc₁ : C₁ ≠ 0) (base : k ≃ Fin q) (hc : C ≠ 0) :
    (images enc ι D₀ hc₁ base hc).length ≤ q^2+1 := by
  unfold images
  apply le_trans (List.dedup_sublist _).length_le
  rw [List.length_map,rational]
  apply le_trans (List.dedup_sublist _).length_le
  rw [List.length_cons,List.length_map,CurveSearch.pairs_length]

variable [Fintype k] [DecidableEq k]

omit [DecidableEq k] in
theorem rational_mem (base : k ≃ Fin q) (hc : C ≠ 0) (P : Point K A C) :
    P ∈ rational base A hc ↔ π K A C P=P := by
  rw [rational,List.mem_dedup,List.mem_cons]
  constructor
  · rintro (rfl|hm)
    · exact map_zero _
    obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp hm
    rw [Model.mk]
    split
    · rw [π,WeierstrassCurve.Affine.Point.map_some,WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨AlgHom.commutes _ x,AlgHom.commutes _ y⟩
    · exact map_zero _
  · intro hp
    by_cases h : P=0
    · exact Or.inl h
    obtain ⟨u,hu⟩ := Kloosterman.preimage (algebraMap k K) rfl
      (show (x P)^Fintype.card k=x P by rw [← x_frob,hp])
    obtain ⟨v,hv⟩ := Kloosterman.preimage (algebraMap k K) rfl
      (show (y P)^Fintype.card k=y P by rw [← y_frob,hp])
    right
    apply List.mem_map.mpr
    refine ⟨(u,v),CurveSearch.pairs_mem base u v,?_⟩
    simp only [hu,hv,LangSearch.mk_point hc P h]

end BinaryCircle.NuImages

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryCircle.NuLabels BinaryCircle.NuImages

variable {k K J L : Type*} [Field k] [Field K] [Field J] [Field L]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra J L] [Algebra K L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [Fintype J] [DecidableEq k] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  [CharP k 2] [CharP L 2] {A C : k} {q d n : ℕ} {D₀ : Elliptic.Data q d (Point K A C) K}
  (S : Extension L D₀ n) (hk : Fintype.card k=q) (hJ : Fintype.card J=q^2)
  (enc : J ≃ Fin (q^2)) (ι : J →+* K) (hι : ∀ z, algebraMap K L (ι z)=algebraMap J L z)
  (he : d=2*n)

omit [CharP k 2] [CharP L 2] [Fintype k] in
theorem extend_include (P : Point k A C) :
    Model.extend K L A C (includePoint K A C P)=includePoint L A C P := by
  cases P with
  | zero => rfl
  | some z w h =>
    unfold Model.extend Model.includePoint WeierstrassCurve.Affine.Point.baseChange
    rw [WeierstrassCurve.Affine.Point.map_some,WeierstrassCurve.Affine.Point.map_some,
      WeierstrassCurve.Affine.Point.map_some,WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨(IsScalarTower.algebraMap_apply k K L z).symm,
      (IsScalarTower.algebraMap_apply k K L w).symm⟩

include hι he in
theorem β_images (hc₁ : S.R.C₁ ≠ 0) (base : k ≃ Fin q) (hc : C ≠ 0)
    (V : Point J A S.R.C₁) :
    V ∈ images enc ι D₀ hc₁ base hc ↔ (S.β hk hJ V).val ∈ K₀ S.R.Z := by
  rw [images,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨P,hP,rfl⟩
    have hf : S.R.D.π (Model.extend K L A C P)=Model.extend K L A C P := by
      rw [S.R.source_frob,extend_comm,(rational_mem base hc P).mp hP]
    have hg : S.R.Z.φ (Model.extend K L A C P) ∈ Gamma S.R.Z.π' := by
      rw [mem_Gamma,S.R.Z.comm,hf,S.R.Z.comm,hf]
    exact ⟨_,(mem_G _ _).mpr hf,(S.readPoint_spec hk hJ enc ι hι he hc₁ P hg).symm⟩
  · rintro ⟨P,hP,hv⟩
    have hf := (mem_G _ _).mp hP
    rw [S.R.source_frob] at hf
    obtain ⟨R,rfl⟩ := (fixed_iff P).mp hf
    refine ⟨includePoint K A C R,(rational_mem base hc _).mpr (include_fixed R),?_⟩
    have h := show S.R.Z.φ (Model.extend K L A C (includePoint K A C R))=(S.β hk hJ V).val by
      rw [extend_include,hv]
    apply (S.β hk hJ).injective
    apply Subtype.ext
    exact (S.readPoint_spec hk hJ enc ι hι he hc₁ _ (by rw [h]; exact (S.β hk hJ V).property)).trans h

end BinaryCircle.Nu.Extension
