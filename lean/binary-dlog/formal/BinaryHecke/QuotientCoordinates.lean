import BinaryHecke.ParityKernel
import Mathlib.Algebra.Polynomial.Derivative

/-!
# An explicit nonsingular target for the even cyclic quotient

For an affine point away from the cyclic kernel we construct the target
coordinates and prove the equation using only the group law on the
Mathlib model. For the nonvanishing of the target coefficient we use a
Lang point, the exact factorization of its fibre, and Frobenius. The
extension to a morphism of complete curves and the theorem on morphisms
preserving the origin are not invoked in these coordinate calculations.
-/

namespace BinaryHecke.QuotientCoordinates

open BinaryHecke.Model BinaryHecke.PairedSum BinaryHecke.EvenCoordinates
  BinaryHecke.FibrePolynomial Finset

section Derivative
open Polynomial
variable {K ι : Type*} [Field K] [CharP K 2] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem denom_derivative (t : ι → K) (s : Finset ι) : derivative (denom t s) = 0 := by
  rw [denom,Finset.prod_pow,derivative_pow]
  simp [CharTwo.two_eq_zero]

theorem zero_derivative (t : ι → K) (c : K) : derivative (fibre t c 0) = 0 := by
  simp only [fibre,map_zero,zero_mul,zero_add,derivative_add,derivative_mul,
    derivative_sum,derivative_C,derivative_pow,denom_derivative,Nat.cast_ofNat,
    CharTwo.two_eq_zero,mul_zero,sum_const_zero]

omit [CharP K 2] in
theorem simple (v : ι → K) (hv : Function.Injective v) (i : ι) :
    derivative (∏ j, (X-C (v j))) ≠ 0 := by
  intro h
  have hh := congrArg (eval (v i)) h
  rw [← mul_prod_erase _ (fun j => X-C (v j)) (mem_univ i),
    derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
    eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,
    eval_prod,eval_zero] at hh
  apply (prod_ne_zero_iff.mpr _) hh
  intro j hj
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (hv h).symm)

end Derivative

open BinaryHecke.ParityKernel

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
  {A C : k} {n : ℕ}

def slopeSum (Q : Point K A C) (n : ℕ) (P : Point K A C) : K :=
  (y P + algebraMap k K C)/x P + correction (abscissa Q n) (x P)

def Y (Q : Point K A C) (n : ℕ) (P : Point K A C) : K :=
  slopeSum Q n P * X Q n P + X₁ Q n P

variable (Q P : Point K A C) (hn : 0 < n) (hQ : addOrderOf Q = 2*n)

include hn hQ in
theorem slope_as (hp : ∀ i : ℕ, P+i • Q ≠ 0) :
    slopeSum Q n P ^ 2 + slopeSum Q n P = X Q n P + algebraMap k K A := by
  obtain ⟨hx,_,he⟩ := outside Q P hn hQ hp
  have hp' : P ≠ 0 := by simpa using hp 0
  have hc := complete_square (A:=algebraMap k K A) (C:=algebraMap k K C)
    (y:=y P) hx (affine P hp')
  rw [X,he,correction_spec,slopeSum,CharTwo.add_sq]
  grind

include hn hQ in
theorem equation (hp : ∀ i : ℕ, P+i • Q ≠ 0) :
    Y Q n P ^ 2 + X Q n P * Y Q n P =
      X Q n P ^ 3 + algebraMap k K A * X Q n P ^ 2 + B₁ Q n :=
  ParityProduct.curve (slope_as Q P hn hQ hp) rfl (parity_product Q P hn hQ hp)

variable [Fintype k] (hd : 2 < 2*n) (hfix : π K A C Q = Q) (hlang : π K A C P = P+Q)

include hQ hd hfix hlang in
theorem marked_ne : X Q n P ≠ 0 := by
  let D := Model.data rfl hd Q P hQ hfix hlang
  let v := fun i : Fin (2*n) => D.alpha ^ (Fintype.card k ^ i.val)
  have he : fibre (abscissa Q n) (algebraMap k K C) (X Q n P) =
      ∏ i : Fin (2*n), (Polynomial.X - Polynomial.C (v i)) :=
    marked_fibre Q P hQ hd hfix hlang
  intro hx
  rw [hx] at he
  apply simple v D.full ⟨0,by omega⟩
  rw [← he,zero_derivative]

include hQ hd hfix hlang in
theorem coefficient_ne : B₁ Q n ≠ 0 := by
  let D := Model.data rfl hd Q P hQ hfix hlang
  have hxy : FiniteField.frobeniusAlgHom k K (X₁ Q n P) = X Q n P + X₁ Q n P :=
    (odd_frob Q P hfix hlang).trans (odd_shift Q P hQ)
  have ho : X₁ Q n P ≠ 0 := by
    intro h
    rw [h,map_zero,add_zero] at hxy
    exact marked_ne Q P hQ hd hfix hlang hxy.symm
  rw [← parity_product Q P (by omega) hQ D.orbit_nonzero,← hxy]
  exact mul_ne_zero ho (map_ne_zero_iff _ (FiniteField.frobeniusAlgHom k K).injective |>.mpr ho)

include hfix in
omit [CharP K 2] in
theorem coefficient_fixed : FiniteField.frobeniusAlgHom k K (B₁ Q n) = B₁ Q n := by
  rw [B₁,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,parity,map_natCast]
  cases i with
  | none => rw [c,AlgHom.commutes]
  | some i =>
    change _ * x ((i.val+1) • Q) ^ Fintype.card k = _
    rw [← x_frob,map_nsmul,hfix]
    rfl

variable [CharP k 2]

include hQ hd hfix hlang in
/-- The explicit target is an ordinary Weierstrass curve over the base
field. Every point away from the kernel gives a genuine affine point of
that curve after scalar extension. -/
theorem target :
    ∃ c₁ : k, c₁ ≠ 0 ∧ (algebraMap k K c₁)^2 = B₁ Q n ∧
      (Model.curve A c₁).IsElliptic ∧
      ∀ U : Point K A C, (∀ i : ℕ, U+i • Q ≠ 0) →
       ∃ V : Point K A c₁, V ≠ 0 ∧ x V = X Q n U ∧ y V = Y Q n U := by
  obtain ⟨b,hb⟩ := Kloosterman.preimage (algebraMap k K) (s:=Fintype.card k) rfl
    (z:=B₁ Q n) (coefficient_fixed Q hfix)
  obtain ⟨c₁,hc₁⟩ := Finite.surjective_of_injective (frobenius_inj k 2) b
  change c₁^2=b at hc₁
  have he : (algebraMap k K c₁)^2=B₁ Q n := by rw [← map_pow,hc₁,hb]
  have hc : c₁ ≠ 0 := by
    intro h
    rw [h,map_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
    exact coefficient_ne Q P hQ hd hfix hlang he.symm
  refine ⟨c₁,hc,he,Model.elliptic A hc,?_⟩
  intro U hu
  refine Model.realize hc _ _ ?_
  rw [Kloosterman.eqn,he]
  exact equation Q U (by omega) hQ hu

end BinaryHecke.QuotientCoordinates
