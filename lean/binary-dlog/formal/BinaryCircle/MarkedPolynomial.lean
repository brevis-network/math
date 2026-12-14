import BinaryCircle.MarkedIrreducible
import BinaryHecke.CurveSearch
import BinaryTwo.Dense

/-!
# Computing the marked horizontal fiber over the base field

The abscissae of the paired nonzero multiples of the selected point
give a common denominator and the correction to the quadratic factor.
A single pass builds both lists. The Lang point is used only to prove
that at least one base-field parameter gives an irreducible fiber.
-/

namespace BinaryCircle.MarkedPolynomial

open BinaryHecke Model PairedSum FibrePolynomial BinaryTwo Polynomial Finset
open BinaryTwo.Synthetic (poly)

variable {k : Type*} [Field k] {ι : Type*} {n d H : ℕ}

/-- Accumulate the denominator and the sum with one factor omitted.
The update for a new abscissa `a` multiplies both old polynomials by
`(X+a)²` and adds `a X²` times the old denominator to the second. -/
def accumulate (u : ι → k) : List ι → List k × List k
  | [] => ([1],[])
  | i :: is =>
    let p := accumulate u is
    let a := u i
    let f := [a^2,a+a,1]
    (Dense.mul f p.1,Dense.add (Dense.mul f p.2) (Dense.mul [0,0,a] p.1))

private theorem factor_spec (a : k) :
    poly [a^2,a+a,1] = (X + C a)^2 := by
  simp [poly]
  ring

private theorem correction_spec (a : k) :
    poly [0,0,a] = C a * X^2 := by
  simp [poly]
  ring

private theorem quadratic_spec (c t : k) :
    poly [c,t,1] = X^2 + (C t * X + C c) := by
  simp [poly]
  ring

private theorem correction_insert [DecidableEq ι] (u : ι → k) {s : Finset ι} {i : ι}
    (hi : i ∉ s) :
    (∑ j ∈ insert i s, C (u j) * X^2 * denom u ((insert i s).erase j)) =
      (X + C (u i))^2 * (∑ j ∈ s, C (u j) * X^2 * denom u (s.erase j)) +
      C (u i) * X^2 * denom u s := by
  rw [sum_insert hi,erase_insert hi,add_comm,Finset.mul_sum]
  rw [add_left_inj]
  apply sum_congr rfl
  intro j hj
  have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
  rw [erase_insert_of_ne hij,denom,prod_insert (notMem_mono (erase_subset _ _) hi),denom]
  ring

theorem accumulate_spec [DecidableEq ι] (u : ι → k) (is : List ι) (hn : is.Nodup) :
    poly (accumulate u is).1 = denom u is.toFinset ∧
    poly (accumulate u is).2 = ∑ j ∈ is.toFinset, C (u j) * X^2 * denom u (is.toFinset.erase j) := by
  induction is with
  | nil => simp [accumulate,poly,denom]
  | cons i is ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have h : i ∉ is.toFinset := fun hm => hi (List.mem_toFinset.mp hm)
    obtain ⟨ha,hb⟩ := ih hn
    simp only [accumulate,Dense.add_spec,Dense.mul_spec,factor_spec,correction_spec,ha,hb,
      List.toFinset_cons,correction_insert u h,and_true]
    rw [denom,denom,prod_insert h]

private theorem mul_quadratic_length (a b c : k) (l : List k) :
    (Dense.mul [a,b,c] l).length = max l.length 1 + 2 := by
  simp [Dense.mul,Dense.add_length,Dense.scale]
  omega

/-- All intermediate coefficient vectors have linear length. -/
theorem accumulate_length (u : ι → k) (is : List ι) :
    (accumulate u is).1.length = 2*is.length+1 ∧
    (accumulate u is).2.length ≤ 2*is.length+1 := by
  induction is with
  | nil => simp [accumulate]
  | cons i is ih =>
    simp only [accumulate,Dense.add_length,mul_quadratic_length,List.length_cons]
    omega

variable [DecidableEq k] [Fintype k] (b : CurveSearch.Rational k d H)

/-- Ascending coefficient list of the fiber at the trial parameter `t`. -/
def coefficients (n : ℕ) (t : k) : List k :=
  let p := accumulate (abscissa b.Q n) (List.finRange (n-1))
  Dense.add (Dense.mul [b.c,t,1] p.1) p.2

theorem spec (n : ℕ) (t : k) :
    poly (coefficients b n t) = fibre (abscissa b.Q n) b.c t := by
  obtain ⟨ha,hb⟩ := accumulate_spec (abscissa b.Q n) _ (List.nodup_finRange _)
  simp only [List.toFinset_finRange] at ha hb
  rw [coefficients,Dense.add_spec,Dense.mul_spec,quadratic_spec,ha,hb,mul_comm,fibre]

theorem monic (hd : 2 < d) (he : d = 2*n) (t : k) :
    IsMonicOfDegree (poly (coefficients b n t)) d := by
  rw [spec]
  have hm := fibre_degree (abscissa b.Q n) b.c t
  rw [Fintype.card_fin,show (n-1)*2+2=d by omega] at hm
  exact hm

theorem length (hd : 2 < d) (he : d = 2*n) (t : k) :
    (coefficients b n t).length = d+1 := by
  have hl := accumulate_length (abscissa b.Q n) (List.finRange (n-1))
  rw [List.length_finRange] at hl
  rw [coefficients,Dense.add_length,mul_quadratic_length]
  omega

section Geometric

variable {K : Type*} [Field K] [Algebra k K] [DecidableEq K]

omit [Fintype k] in
private theorem include_x {A c : k} (P : Point k A c) :
    x (includePoint K A c P) = algebraMap k K (x P) := by
  cases P with
  | zero => exact (map_zero _).symm
  | some _ _ _ => rfl

/-- The computed abscissae agree with the ones appearing in the
minimal polynomial supplied by any geometric Lang solution. -/
theorem of_lang [CharP K 2] (hd : 2 < d) (he : d = 2*n) (P : Point K b.A b.c)
    (hlang : π K b.A b.c P = P + includePoint K b.A b.c b.Q) :
    ∃ t, poly (coefficients b n t) = minpoly k (x P) ∧
      Irreducible (poly (coefficients b n t)) := by
  have ho := (include_order (K := K) b.Q).trans (b.order.trans he)
  obtain ⟨u,t,hu,_,_,hm,hf⟩ := MarkedIrreducible.marked _ P (hd.trans_eq he) ho
    (include_fixed b.Q) hlang
  have h : u = abscissa b.Q n := by
    funext i
    apply (algebraMap k K).injective
    rw [hu,abscissa,abscissa,← map_nsmul,include_x]
  refine ⟨t,?_⟩
  rw [spec,← h]
  exact ⟨hm,hf⟩

end Geometric

/-- The search over the base field must accept at least one parameter.
No computation over the algebraic closure is needed by the search. -/
theorem exists_irreducible [CharP k 2] (hd : 2 < d) (he : d = 2*n) :
    ∃ t, Irreducible (poly (coefficients b n t)) := by
  classical
  let K := AlgebraicClosure k
  obtain ⟨P,hP⟩ := lang_surjective (K := K) b.A b.hc (includePoint K b.A b.c b.Q)
  rw [AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_eq_iff_eq_add'] at hP
  obtain ⟨t,_,ht⟩ := of_lang b hd he P hP
  exact ⟨t,ht⟩

end BinaryCircle.MarkedPolynomial
