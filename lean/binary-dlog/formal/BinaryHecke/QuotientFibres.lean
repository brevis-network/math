import BinaryHecke.RationalQuotient
import BinaryHecke.LangClosed

/-!
# Surjectivity and sizes of all geometric fibres

Over an algebraically closed extension, the monic horizontal fibre
polynomial gives a lift of either sign of every nonzero image point.
The kernel computation then identifies every point fibre with Fin d.
This is a statement about geometric points, without a scheme-theoretic
definition of the covering or a fundamental group.
-/

namespace BinaryHecke.QuotientFibres

open BinaryHecke.Model BinaryHecke.KernelOutside BinaryHecke.ParityKernel
  BinaryHecke.QuotientCoordinates BinaryHecke.PairedSum BinaryHecke.FibrePolynomial

section Group

variable {E T : Type*} [AddCommGroup E] [AddCommGroup T] {Q : E} {d : ℕ}

theorem fibre_card (φ : E →+ T) (hd : 0 < d) (hQ : addOrderOf Q=d)
    (hk : ∀ U, φ U=0 ↔ ∃ i : ℕ, U=i • Q) {V : T} (hv : ∃ U, φ U=V) :
    Nat.card {U : E // φ U=V}=d := by
  obtain ⟨P,hp⟩ := hv
  let f : Fin d → {U : E // φ U=V} := fun i =>
    ⟨P+i.val • Q, by rw [map_add,hp,(hk _).mpr ⟨i.val,rfl⟩,add_zero]⟩
  have he : Function.Bijective f := by
    constructor
    · intro i j h
      have hh : P+i.val • Q=P+j.val • Q := congrArg Subtype.val h
      rw [add_right_inj,nsmul_eq_nsmul_iff_modEq,hQ] at hh
      exact Fin.ext (hh.eq_of_lt_of_lt i.isLt j.isLt)
    · rintro ⟨U,hu⟩
      obtain ⟨i,hi⟩ := (hk (U-P)).mp (by rw [map_sub,hu,hp,sub_self])
      have hm : (i%d) • Q=i • Q := by
        rw [nsmul_eq_nsmul_iff_modEq,hQ]
        exact Nat.mod_mod i d
      refine ⟨⟨i%d,Nat.mod_lt _ hd⟩,Subtype.ext ?_⟩
      change P+(i%d) • Q=U
      rw [hm,← hi]
      abel
  rw [← Nat.card_congr (Equiv.ofBijective f he),Nat.card_eq_fintype_card,Fintype.card_fin]

end Group

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
  {A C C₁ : k} {q d n : ℕ} {Q U : Point K A C}

theorem no_pole_outside (hn : 0 < n) (hQ : addOrderOf Q=2*n)
    (hx : x U ≠ 0) (ht : ∀ i, x U+abscissa Q n i ≠ 0) : Outside Q U := by
  intro i hi
  let r := i%(2*n)
  have hr : r < 2*n := Nat.mod_lt _ (by omega)
  have he : x U=x (r • Q) := by
    have hm : r • Q=i • Q := by
      rw [nsmul_eq_nsmul_iff_modEq,hQ]
      exact Nat.mod_mod i _
    rw [hm,add_eq_zero_iff_eq_neg.mp hi,x_neg]
  by_cases h0 : r=0
  · rw [h0,zero_smul] at he
    exact hx he
  by_cases hm : r=n
  · rw [hm,(midpoint Q hn hQ).2.1] at he
    exact hx he
  have hh (j : ℕ) (hj : 0 < j) (hj' : j < n) : x U ≠ x (j • Q) := by
    intro h
    apply ht ⟨j-1,by omega⟩
    apply CharTwo.add_eq_zero.mpr
    simpa only [abscissa,Nat.sub_add_cancel hj] using h
  by_cases hs : r<n
  · exact hh r (by omega) hs he
  have hneg : (2*n-r) • Q= -(r • Q) := by
    rw [← add_eq_zero_iff_eq_neg,← add_nsmul,Nat.sub_add_cancel hr.le,← hQ,
      addOrderOf_nsmul_eq_zero]
  exact hh (2*n-r) (by omega) (by omega) (by rw [hneg,x_neg,he])

variable [CharP k 2] [IsAlgClosed K]

theorem surjective (hn : 0 < n) (hQ : addOrderOf Q=2*n) (hc : C ≠ 0)
    (φ : Point K A C →+ Point K A C₁)
    (hφ : ∀ U, Outside Q U → φ U ≠ 0 ∧ x (φ U)=X Q n U ∧ y (φ U)=Y Q n U) :
    Function.Surjective φ := by
  intro V
  by_cases hv : V=0
  · exact ⟨0,by rw [map_zero,hv]⟩
  let t := abscissa Q n
  let c := algebraMap k K C
  let p := fibre t c (x V)
  have hd : p.degree ≠ 0 := by
    intro he
    have hh : p.natDegree=0 := by rw [Polynomial.natDegree,he]; rfl
    have hp : p.natDegree=Fintype.card (Fin (n-1))*2+2 :=
      (fibre_degree t c (x V)).natDegree_eq
    omega
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p hd
  have hc' : c ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).mpr hc
  obtain ⟨hz',ht,he⟩ := (fibre_root_iff t (abscissa_ne Q hQ)
    (abscissa_injective Q hQ) hc' z (x V)).mp hz
  obtain ⟨w,hw⟩ := Model.ordinate (algebraMap k K A) c z
  obtain ⟨U,_,hx,_⟩ := Model.realize hc z w hw
  have hu : Outside Q U := no_pole_outside hn hQ (hx.symm ▸ hz') (by rw [hx]; exact ht)
  obtain ⟨hfu,hfx,_⟩ := hφ U hu
  have hmatch : x (φ U)=x V := by
    rw [hfx,X,(outside Q U hn hQ hu).2.2,hx]
    exact he
  rcases Model.pair _ _ hfu hv hmatch with h|h
  · exact ⟨U,h⟩
  · exact ⟨-U,by rw [map_neg,h,neg_neg]⟩

variable [Fintype k]

theorem geometric (hk : Fintype.card k=q) (hd : 5 ≤ d) (he : d=2*n)
    (Q P : Point K A C) (hc : C ≠ 0) (hQ : addOrderOf Q=d)
    (hfix : π K A C Q=Q) (hlang : π K A C P=P+Q) :
    ∃ C₁ : k, C₁ ≠ 0 ∧ (Model.curve A C₁).IsElliptic ∧
      algebraMap k K C₁ ^ 2 = B₁ Q n ∧
      ∃ Z : Elliptic.Quotient (Model.data hk (by omega) Q P hQ hfix hlang) (Point K A C₁),
        Z.π'=π K A C₁ ∧ Function.Surjective Z.φ ∧
        (∀ V, Nat.card {U : Point K A C // Z.φ U=V}=d) ∧
        (∀ U, Outside Q U → Z.φ U ≠ 0 ∧ x (Z.φ U)=X Q n U ∧ y (Z.φ U)=Y Q n U) := by
  obtain ⟨c₁,hc₁,hE,hB,Z,hπ,hZ⟩ := RationalQuotient.exists_quotient hk hd he Q P hQ hfix hlang
  have hs := surjective (by omega) (hQ.trans he) hc Z.φ hZ
  exact ⟨c₁,hc₁,hE,hB,Z,hπ,hs,fun V => fibre_card Z.φ (by omega) hQ Z.kernel (hs V),hZ⟩

end BinaryHecke.QuotientFibres
