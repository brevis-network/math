import BinaryHecke.PairedSum
import Mathlib.FieldTheory.Minpoly.Basic

/-!
# The marked horizontal fibre is irreducible over the base field

A monic polynomial over k of degree d with one root of Frobenius
period d equals that root's minimal polynomial. For the even cyclic
quotient, the required root and degree are provided by the point
group, the Lang equation and the explicit sum of translates.
-/

namespace BinaryHecke.MarkedIrreducible

open Polynomial BinaryHecke.Model BinaryHecke.PairedSum BinaryHecke.FibrePolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Fintype k]
  {A c : k} {n d : ℕ}

theorem orbit {z : K} (P : k[X]) (hP : IsMonicOfDegree P d)
    (hz : aeval z P=0) (hinj : Function.Injective
      (fun i : Fin d => z^(Fintype.card k ^ i.val))) :
    P=minpoly k z ∧ Irreducible P := by
  have he : P=minpoly k z := by
    apply minpoly.unique' k z hP.monic hz
    intro R hr
    by_cases hR : R=0
    · exact Or.inl hR
    right
    intro he
    have hf (i : ℕ) : aeval (z^(Fintype.card k ^ i)) R=0 := by
      induction i with
      | zero => simpa using he
      | succ i ih =>
        rw [pow_succ,pow_mul]
        change aeval (FiniteField.frobeniusAlgHom k K (z^(Fintype.card k ^ i))) R=0
        rw [aeval_algHom_apply,ih,map_zero]
    have hr' : R.natDegree < d := by
      rw [degree_eq_natDegree hR,degree_eq_natDegree hP.monic.ne_zero,hP.natDegree_eq] at hr
      exact WithBot.coe_lt_coe.mp hr
    have hzero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (R.map (algebraMap k K)) hinj
      (fun i => (eval_map_algebraMap _ _).trans (hf i.val))
      (by rw [Fintype.card_fin]; exact lt_of_le_of_lt natDegree_map_le hr')
    exact hR ((Polynomial.map_injective (algebraMap k K) (algebraMap k K).injective)
      (hzero.trans (Polynomial.map_zero _).symm))
  exact ⟨he,he.symm ▸ minpoly.irreducible (show IsIntegral k z from ⟨P,hP.monic,hz⟩)⟩

omit [Fintype k] in
theorem fibre_map {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → k) (c a : k) :
    (fibre t c a).map (algebraMap k K)=
      fibre (fun i => algebraMap k K (t i)) (algebraMap k K c) (algebraMap k K a) := by
  simp only [fibre,denom,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,Polynomial.map_prod,Polynomial.map_sum]

variable [CharP K 2] [DecidableEq K]

theorem marked (Q P : Point K A c) (hd : 2 < 2*n) (hQ : addOrderOf Q=2*n)
    (hfix : π K A c Q=Q) (hlang : π K A c P=P+Q) :
    ∃ (t : Fin (n-1) → k) (a : k), (∀ i, algebraMap k K (t i)=abscissa Q n i) ∧
      algebraMap k K a=cosetSum x (2*n) Q P ∧
      IsMonicOfDegree (fibre t c a) (2*n) ∧
      fibre t c a = minpoly k (x P) ∧ Irreducible (fibre t c a) := by
  have ht (i : Fin (n-1)) : ∃ t : k, algebraMap k K t=abscissa Q n i := by
    apply Kloosterman.preimage (algebraMap k K) rfl
    rw [abscissa,← x_frob,map_nsmul,hfix]
  choose t ht using ht
  have hs : (cosetSum x (2*n) Q P) ^ Fintype.card k=cosetSum x (2*n) Q P := by
    change FiniteField.frobeniusAlgHom k K (cosetSum x (2*n) Q P)=_
    conv_rhs => rw [← cosetSum_add x Q P hQ]
    have he (i : ℕ) : FiniteField.frobeniusAlgHom k K (x (P+i • Q))=
        x (P+Q+i • Q) := by
      change x (P+i • Q)^Fintype.card k=_
      rw [← x_frob,map_add,map_nsmul,hfix,hlang]
    simp only [cosetSum,map_sum,he]
  obtain ⟨a,ha⟩ := Kloosterman.preimage (algebraMap k K) rfl hs
  have hdeg := fibre_degree t c a
  rw [Fintype.card_fin,show (n-1)*2+2=2*n by omega] at hdeg
  refine ⟨t,a,ht,ha,hdeg,orbit _ hdeg ?_ (Model.data rfl hd Q P hQ hfix hlang).full⟩
  rw [← eval_map_algebraMap,fibre_map,show (fun i => algebraMap k K (t i))=abscissa Q n
    from funext ht,ha]
  simpa using root_shift Q P (by omega) hQ (Model.data rfl hd Q P hQ hfix hlang).orbit_nonzero 0

end BinaryHecke.MarkedIrreducible
