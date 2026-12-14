import BinaryHecke.AffineQuotient
import BinaryHecke.LangTrace

/-!
# Constructing the cyclic quotient on the genuine elliptic point groups

Over a finite base field of characteristic two, start with an ordinary
model, a Frobenius-fixed point Q of order d = 2n ≥ 5, and a point P
solving πP = P + Q over an extension field. The target model and all
properties of Elliptic.Quotient are produced from these data. In
particular this module does not assume a quotient homomorphism or use
a classification theorem for elliptic curves. Scheme-theoretic
assertions concerning étale covers are separate from the point-group
construction proved here.
-/

namespace BinaryHecke.RationalQuotient

open BinaryHecke.Model BinaryHecke.KernelOutside BinaryHecke.ParityKernel
  BinaryHecke.QuotientCoordinates BinaryHecke.AffineQuotient BinaryHecke.PairedSum
  BinaryHecke.EvenCoordinates

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Fintype k] [DecidableEq K]
  {A C C₁ : k} {q d n : ℕ} {Q U : Point K A C}

private theorem fst (P : Point K A C) :
    FiniteField.frobeniusAlgHom k K (x P)=x (π K A C P) := (x_frob P).symm

private theorem snd (P : Point K A C) :
    FiniteField.frobeniusAlgHom k K (y P)=y (π K A C P) := (y_frob P).symm

private theorem injective : Function.Injective (π K A C) :=
  WeierstrassCurve.Affine.Point.map_injective (W' := curve A C)
    (FiniteField.frobeniusAlgHom k K)

variable (hfix : π K A C Q = Q)

include hfix in
theorem X_frob (U : Point K A C) (n : ℕ) :
    FiniteField.frobeniusAlgHom k K (X Q n U)=X Q n (π K A C U) := by
  rw [X,X,cosetSum,cosetSum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fst,map_add,map_nsmul,hfix]

include hfix in
theorem Y_frob (U : Point K A C) (n : ℕ) :
    FiniteField.frobeniusAlgHom k K (Y Q n U)=Y Q n (π K A C U) := by
  have ho : FiniteField.frobeniusAlgHom k K (X₁ Q n U)=X₁ Q n (π K A C U) := by
    rw [X₁,X₁,phase,phase,cosetSum,cosetSum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [weighted,Prod.snd_add,Prod.smul_snd,Prod.fst_add,Prod.smul_fst,
      nsmul_eq_mul,mul_one,zero_add,map_mul,map_natCast,fst,map_add,map_nsmul,hfix]
  rw [Y,Y,map_add,map_mul,ho,X_frob hfix]
  have hc : FiniteField.frobeniusAlgHom k K (correction (abscissa Q n) (x U)) =
      correction (abscissa Q n) (x (π K A C U)) := by
    rw [correction,correction,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [abscissa,map_div₀,map_add,fst,fst,map_nsmul,hfix]
  rw [slopeSum,slopeSum,map_add,hc,map_div₀,map_add,snd,fst,AlgHom.commutes]

include hfix in
theorem commutes (F : TraceMap Q n C₁) (U : Point K A C) :
    π K A C₁ (F.f U) = F.f (π K A C U) := by
  have he : Outside Q (π K A C U) ↔ Outside Q U := by
    have hh (i : ℕ) : π K A C U + i • Q = π K A C (U+i • Q) := by
      rw [map_add,map_nsmul,hfix]
    simp only [Outside,hh,ne_eq,map_eq_zero_iff _ injective]
  by_cases hu : Outside Q U
  · obtain ⟨hp,hx,hy⟩ := F.off _ hu
    obtain ⟨hp',hx',hy'⟩ := F.off _ (he.mpr hu)
    have hn : π K A C₁ (F.f U) ≠ 0 := (map_ne_zero_iff _ injective).mpr hp
    apply point_eq hn hp'
    · rw [← fst,hx,hx',X_frob hfix]
    · rw [← snd,hy,hy',Y_frob hfix]
  · rw [F.zero U hu,map_zero,F.zero _ (mt he.mp hu)]

variable [CharP k 2] [CharP K 2]

/-- The quotient of the point groups, including the precise target model,
its Frobenius endomorphism, the formula on every nonkernel point, and
the nonzero coefficient over the base field. -/
theorem exists_quotient (hk : Fintype.card k=q) (hd : 5 ≤ d) (he : d=2*n)
    (Q P : Point K A C) (hQ : addOrderOf Q=d) (hfix : π K A C Q=Q)
    (hlang : π K A C P=P+Q) :
    ∃ C₁ : k, C₁ ≠ 0 ∧ (Model.curve A C₁).IsElliptic ∧
      algebraMap k K C₁ ^ 2 = B₁ Q n ∧
      ∃ Z : Elliptic.Quotient (Model.data hk (by omega) Q P hQ hfix hlang) (Point K A C₁),
        Z.π'=π K A C₁ ∧
        ∀ U, Outside Q U → Z.φ U ≠ 0 ∧ x (Z.φ U)=X Q n U ∧ y (Z.φ U)=Y Q n U := by
  subst d
  obtain ⟨c₁,hc₁,hB,hE,h⟩ := target Q P hQ (by omega) hfix hlang
  obtain ⟨F⟩ := exists_map (n:=n) (Q:=Q) (C₁:=c₁) h
  have hn := coefficient_ne Q P hQ (by omega) hfix hlang
  let D := Model.data hk (by omega) Q P hQ hfix hlang
  let Z : Elliptic.Quotient D (Point K A c₁) :=
    { π' := π K A c₁
      φ := F.hom hQ hd hfix hlang hn
      comm := commutes hfix F
      kernel := F.kernel (by omega) hQ }
  exact ⟨c₁,hc₁,hE,hB,Z,rfl,F.off⟩

end BinaryHecke.RationalQuotient
