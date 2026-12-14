import BinaryCircle.NuTrace

/-!
# Reading the image of a finite point in the quadratic field

The input K holds the Lang point, J is the quadratic field. The
algorithm first checks if any translate is zero. Otherwise it computes
the two traces in K and looks for the matching point of E₁(J) using
the chosen embedding. The geometric scalar extensions enter only the
proof that this search succeeds for the points at which it is used.
-/

namespace BinaryCircle.NuImages

open BinaryHecke BinaryHecke.Model BinaryHecke.KernelOutside BinaryHecke.PairedSum
  BinaryCircle.Nu BinaryCircle.NuLabels

variable {k K J : Type*} [Field k] [Field K] [Field J] [Algebra k K] [Algebra k J]
  [DecidableEq K] [DecidableEq J] {A C C₁ : k} {q d : ℕ}
  (enc : J ≃ Fin (q^2)) (ι : J →+* K) (D₀ : Elliptic.Data q d (Point K A C) K)

def kernelTest (U : Point K A C) : Bool := decide (∃ i : Fin d, U=i.val • D₀.Q)

theorem kernelTest_iff (U : Point K A C) : kernelTest D₀ U=true ↔ ¬ Outside D₀.Q U := by
  have hd : 0 < d := lt_trans (by decide) D₀.large
  rw [kernelTest,decide_eq_true_eq,not_outside hd D₀.order]
  refine ⟨fun ⟨i,hi⟩ => ⟨_,hi⟩,?_⟩
  rintro ⟨i,hi⟩
  refine ⟨⟨i%d,Nat.mod_lt _ hd⟩,?_⟩
  rw [hi,nsmul_eq_nsmul_iff_modEq,D₀.order]
  exact (Nat.mod_mod i d).symm

def matchPoint (U : Point K A C) (V : Point J A C₁) : Bool :=
  decide (V ≠ 0 ∧ ι (x V)=cosetSum x d D₀.Q U ∧ ι (y V)=cosetSum y d D₀.Q U)

variable [CharP k 2]

def readPoint (hc₁ : C₁ ≠ 0) (U : Point K A C) : Point J A C₁ :=
  if kernelTest D₀ U then 0
  else ((quadratic enc A hc₁).find? (matchPoint ι D₀ U)).getD 0

def marked (hc₁ : C₁ ≠ 0) : Point J A C₁ := readPoint enc ι D₀ hc₁ D₀.P

variable [CharP J 2] [Fintype k]

def map (hc₁ : C₁ ≠ 0) (hk : Fintype.card k=q) (U : D₀.twist) : T (π J A C₁) :=
  (toTwist hk (readPoint enc ι D₀ hc₁ U.val)).getD ⟨0,by rw [mem_T,map_zero,neg_zero]⟩

end BinaryCircle.NuImages

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model BinaryHecke.KernelOutside BinaryHecke.PairedSum
  BinaryCircle.NuLabels BinaryCircle.NuImages

variable {k K J L : Type*} [Field k] [Field K] [Field J] [Field L]
  [Algebra k K] [Algebra k J] [Algebra k L] [Algebra J L] [Algebra K L]
  [IsScalarTower k K L] [IsScalarTower k J L]
  [Fintype k] [Fintype J] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  [CharP k 2] [CharP L 2] {A C : k} {q d n : ℕ} {D₀ : Elliptic.Data q d (Point K A C) K}
  (S : Extension L D₀ n) (hk : Fintype.card k=q) (hJ : Fintype.card J=q^2)
  (enc : J ≃ Fin (q^2)) (ι : J →+* K) (hι : ∀ z, algebraMap K L (ι z)=algebraMap J L z)
  (he : d=2*n)

include hι he in
omit [CharP k 2] [Fintype J] in
theorem matches_iff (U : Point K A C) (hu : Outside D₀.Q U) (V : Point J A S.R.C₁) :
    matchPoint ι D₀ U V=true ↔
      Model.extend J L A S.R.C₁ V=S.R.Z.φ (Model.extend K L A C U) := by
  obtain ⟨hx,hy⟩ := S.extended_coordinates he U hu
  have hn : S.R.Z.φ (Model.extend K L A C U) ≠ 0 :=
    fun h => (S.extended_kernel U).mp h hu
  rw [matchPoint,decide_eq_true_eq]
  constructor
  · rintro ⟨hv,hx',hy'⟩
    apply AffineQuotient.point_eq ((map_ne_zero_iff _ Model.extend_injective).mpr hv) hn
    · rw [extend_x,hx,← hι,hx']
    · rw [extend_y,hy,← hι,hy']
  · intro h
    refine ⟨fun hv => hn (by rw [← h,hv,map_zero]),?_,?_⟩
    · apply (algebraMap K L).injective
      rw [hι,← extend_x, h,hx]
    · apply (algebraMap K L).injective
      rw [hι,← extend_y,h,hy]

include hι he in
theorem readPoint_spec (hc₁ : S.R.C₁ ≠ 0) (U : Point K A C)
    (hq : S.R.Z.φ (Model.extend K L A C U) ∈ Gamma S.R.Z.π') :
    (S.β hk hJ (readPoint enc ι D₀ hc₁ U)).val=S.R.Z.φ (Model.extend K L A C U) := by
  rw [β_val,readPoint]
  by_cases hu : Outside D₀.Q U
  · rw [if_neg (fun h => (kernelTest_iff _ _).mp h hu)]
    cases hf : (quadratic enc A hc₁).find? (matchPoint ι D₀ U) with
    | none =>
      obtain ⟨V,hV⟩ := descend_quadratic hk hJ S.R.target_frob _ hq
      exact (List.find?_eq_none.mp hf V (quadratic_mem enc hc₁ _)
        ((S.matches_iff ι hι he U hu V).mpr hV)).elim
    | some V =>
      exact (S.matches_iff ι hι he U hu V).mp (List.find?_some hf)
  · rw [if_pos ((kernelTest_iff _ _).mpr hu),map_zero,(S.extended_kernel U).mpr hu]

include hι he in
theorem β_mark (hc₁ : S.R.C₁ ≠ 0) :
    S.β hk hJ (marked enc ι D₀ hc₁)=mark S.R.Z := by
  have h : S.R.Z.φ (Model.extend K L A C D₀.P)=S.R.Z.A := by rw [Elliptic.Quotient.A,S.P]
  apply Subtype.ext
  rw [marked,S.readPoint_spec hk hJ enc ι hι he hc₁ _ (by rw [h]; exact (mark S.R.Z).property),h]
  rfl

include hι he in
theorem α_map [CharP J 2] (hc₁ : S.R.C₁ ≠ 0) :
    ⇑S.ψ = S.α hk hJ ∘ NuImages.map enc ι D₀ hc₁ hk := by
  funext U
  let V := readPoint enc ι D₀ hc₁ U.val
  have hV : Model.extend J L A S.R.C₁ V=(S.ψ U).val :=
    S.readPoint_spec hk hJ enc ι hι he hc₁ U.val (inclT _ (S.ψ U)).property
  have ht : V ∈ T (π J A S.R.C₁) := by
    rw [mem_T]
    apply Model.extend_injective (L:=L)
    rw [← extend_comm,hV,← S.R.target_frob,anti,map_neg,hV]
  have heq : NuImages.map enc ι D₀ hc₁ hk U=⟨V,ht⟩ := by
    rw [NuImages.map,toTwist,dif_pos ((antiTest_iff hk _).mpr ht)]
    rfl
  apply Subtype.ext
  rw [Function.comp_apply,heq,α_val]
  exact hV.symm

end BinaryCircle.Nu.Extension
