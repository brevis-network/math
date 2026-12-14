import BinaryHecke.CyclicModel

/-!
# Both coordinate traces on the even cyclic quotient

The explicit ordinate agrees with the trace of the original ordinate
under all translations, as in the finite computation in the paper. This
identity needs no interpolation of the target equation.
-/

namespace BinaryHecke.CoordinateTrace

open BinaryHecke.Model BinaryHecke.KernelOutside BinaryHecke.PairedSum
  BinaryHecke.EvenCoordinates BinaryHecke.OrbitFractions BinaryHecke.OrbitWeights
  BinaryHecke.ParityKernel BinaryHecke.QuotientCoordinates BinaryHecke.SlopeOrbit

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
  {A C : k} {n : ℕ} {Q U : Point K A C}

theorem ordinate (hn : 0 < n) (hQ : addOrderOf Q=2*n) (hu : Outside Q U) :
    Y Q n U = cosetSum y (2*n) Q U := by
  let f (i : ℕ) := x (U+i • Q)
  let t := abscissa Q n
  have hrow (i : ℕ) : y (U+i • Q) =
      slopeSum Q n U * f i + (i:K)*f i + algebraMap k K C +
        ∑ j, t j * frac (t j) (f i) := by
    have hcor : (∑ j, t j * frac (t j) (f i)) = correction t (f i)*f i := by
      rw [correction,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [frac]
      ring
    rw [hcor,← add_mul,← slope_shift hn hQ hu,slopeSum]
    have hx := (outside Q _ hn hQ (hu.shift i)).1
    unfold f t
    rw [add_mul,div_mul_cancel₀ _ hx]
    grind
  have hsum : (∑ i ∈ Finset.range (2*n), ∑ j, t j * frac (t j) (f i))=0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have hz := frac_zero hQ hu 1 0 (j.val+1) (by omega) (by omega) (zero_mul _)
    simp only [zero_mul,add_zero,one_mul] at hz
    rw [← Finset.mul_sum,show ∑ i ∈ Finset.range (2*n), frac (t j) (f i)=0 from hz,mul_zero]
  rw [cosetSum]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib,hsum,add_zero,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero (R:=K),
    zero_mul,zero_mul,add_zero,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [Y,X,X₁,phase,cosetSum,weighted,Prod.snd_add,Prod.fst_add,
    Prod.smul_snd,Prod.smul_fst,nsmul_eq_mul,mul_one,zero_add,f]

variable [Fintype k] {q d : ℕ}

theorem coordinates (hd : d=2*n) (R : CyclicModel.Realization K A C q d n)
    (U : Point K A C) (hu : Outside R.D.Q U) :
    x (R.Z.φ U)=cosetSum x d R.D.Q U ∧ y (R.Z.φ U)=cosetSum y d R.D.Q U := by
  subst d
  have hn := R.D.large
  obtain ⟨_,hx,hy⟩ := R.coords U hu
  rw [hx,hy,ordinate (by omega) R.D.order hu]
  exact ⟨rfl,rfl⟩

end BinaryHecke.CoordinateTrace
