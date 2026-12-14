import BinaryHecke.LangGeometry
import BinaryHecke.Bridge
import Mathlib.Tactic.Linarith

/-!
# An elementary bound over the quadratic constants

The rational points and the anti-rational points together number at most
2(q+1). For a fixed x-coordinate, including infinity, either there are
two different points on one side or there is a single self-opposite
point on both sides. The norm maps points over the quadratic constants
to rational points with anti-rational kernel. The arithmetic-geometric
mean inequality now gives the required upper bound (q+1)².

We need neither point counting nor a Hasse bound for this step.
-/

noncomputable section

namespace BinaryHecke.Elliptic.Data

open Polynomial

variable {q d : ℕ} {E K : Type*} [AddCommGroup E] [Field K] (D : Data q d E K)

def rational : AddSubgroup E where
  carrier := {x | D.π x = x}
  zero_mem' := map_zero _
  add_mem' := by
    intro x y hx hy
    exact (map_add D.π x y).trans (congrArg₂ (·+·) hx hy)
  neg_mem' := by
    intro x hx
    exact (map_neg D.π x).trans (congrArg Neg.neg hx)

def quadratic : AddSubgroup E where
  carrier := {x | D.π (D.π x) = x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change D.π (D.π (x+y)) = x+y
    rw [map_add,map_add]
    exact congrArg₂ (·+·) hx hy
  neg_mem' := by
    intro x hx
    change D.π (D.π (-x)) = -x
    rw [map_neg,map_neg]
    exact congrArg Neg.neg hx

@[simp] theorem mem_rational (x : E) : x ∈ D.rational ↔ D.π x = x := Iff.rfl

@[simp] theorem mem_quadratic (x : E) :
    x ∈ D.quadratic ↔ D.π (D.π x) = x := Iff.rfl

section Count

/-- Either lift of a fixed x-coordinate is determined by a bit. At a
self-opposite point the bit distinguishes the two summands instead. -/
private def flag (x : E) (b : Bool) : Bool := by
  classical
  exact if x = -x then b else decide (WellOrderingRel x (-x))

private theorem same_flag {x : E} {b c : Bool} (h : flag x b = flag (-x) c) :
    x = -x := by
  classical
  by_contra hn
  rcases trichotomous_of WellOrderingRel x (-x) with hlt|he|hgt
  · simp [flag,hn,Ne.symm hn,hlt,asymm hlt] at h
  · exact hn he
  · simp [flag,hn,Ne.symm hn,hgt,asymm hgt] at h

private abbrev Both := D.rational ⊕ D.twist

private def point : D.Both → E
  | .inl x => x.val
  | .inr x => x.val

private def side : D.Both → Bool
  | .inl _ => false
  | .inr _ => true

private theorem x_fixed (a : D.Both) (h : D.point a ≠ 0) :
    D.x (D.point a)^q = D.x (D.point a) := by
  cases a with
  | inl x =>
    change D.x x.val ^ q = D.x x.val
    rw [← D.coord x.val h, (D.mem_rational x).mp x.property]
  | inr x => exact D.fixed_anti h x.property

private def encode (a : D.Both) : Option {x : K // x^q = x} × Bool := by
  classical
  exact (if h : D.point a = 0 then none else some ⟨D.x (D.point a), D.x_fixed a h⟩,
    flag (D.point a) (D.side a))

private theorem point_or_neg {a b : D.Both} (he : (D.encode a).1 = (D.encode b).1) :
    D.point a = D.point b ∨ D.point a = -(D.point b) := by
  classical
  by_cases ha : D.point a = 0
  · by_cases hb : D.point b = 0
    · exact Or.inl (ha.trans hb.symm)
    · simp [encode,ha,hb] at he
  by_cases hb : D.point b = 0
  · simp [encode,ha,hb] at he
  apply D.pair _ _ ha hb
  simp only [encode, dif_neg ha, dif_neg hb, Option.some.injEq] at he
  exact congrArg Subtype.val he

private theorem encode_injective : Function.Injective D.encode := by
  classical
  intro a b he
  have hflag : flag (D.point a) (D.side a) = flag (D.point b) (D.side b) :=
    congrArg Prod.snd he
  have hpt : D.point a = D.point b := by
    rcases D.point_or_neg (congrArg Prod.fst he) with h|h
    · exact h
    · rw [h] at hflag
      exact h.trans (same_flag hflag.symm).symm
  have hside : D.side a = D.side b := by
    by_cases ht : D.point b = -(D.point b)
    · rw [hpt] at hflag
      simpa only [flag, if_pos ht] using hflag
    · cases a with
      | inl x =>
        cases b with
        | inl y => rfl
        | inr y =>
          have hx := (D.mem_rational _).mp x.property
          change x.val = y.val at hpt
          rw [hpt, (D.mem_twist _).mp y.property] at hx
          exact (ht hx.symm).elim
      | inr x =>
        cases b with
        | inr y => rfl
        | inl y =>
          have hx := (D.mem_twist _).mp x.property
          change x.val = y.val at hpt
          rw [hpt, (D.mem_rational _).mp y.property] at hx
          exact (ht hx).elim
  cases a <;> cases b <;> simp only [side] at hside
  · exact congrArg Sum.inl (Subtype.ext hpt)
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (Subtype.ext hpt)

private theorem fixed_count [Fintype K] (hq : 1 < q) :
    Nat.card {x : K // x^q=x} ≤ q := by
  classical
  have hd : (X^q-X : K[X]).natDegree = q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X,natDegree_X_pow]; exact hq),
      natDegree_X_pow]
  have hp : (X^q-X : K[X]) ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hd
    omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply le_trans (b := (X^q-X : K[X]).natDegree) _ hd.le
  apply card_le_degree_of_subset_roots
  intro x hx
  have h := (Finset.mem_filter.mp (Finset.mem_val.mp hx)).2
  rw [mem_roots hp, IsRoot.def, eval_sub, eval_pow, eval_X, h, sub_self]

theorem rational_twist_bound [Fintype K] (hq : 1 < q) :
    Nat.card D.rational + Nat.card D.twist ≤ (q+1)*2 := by
  classical
  have := Finite.of_injective _ D.encode_injective
  have : Finite D.rational := Finite.of_injective
    (Sum.inl : D.rational → D.Both) Sum.inl_injective
  have : Finite D.twist := Finite.of_injective
    (Sum.inr : D.twist → D.Both) Sum.inr_injective
  have h := Nat.card_le_card_of_injective _ D.encode_injective
  rw [Both, Nat.card_sum, Nat.card_eq_fintype_card (α := Option _ × Bool),
    Fintype.card_prod, Fintype.card_bool, Fintype.card_option] at h
  have hc := fixed_count (K := K) hq
  rw [Nat.card_eq_fintype_card] at hc
  omega

end Count

section Norm

/-- Norm to the original constants. -/
def plus (x : D.quadratic) : D.rational := by
  refine ⟨x.val + D.π x.val, ?_⟩
  rw [mem_rational, map_add, (D.mem_quadratic _).mp x.property, add_comm]

private theorem difference (x y : D.quadratic) (h : D.plus x = D.plus y) :
    x.val - y.val ∈ D.twist := by
  have he : x.val + D.π x.val = y.val + D.π y.val := congrArg Subtype.val h
  rw [mem_twist,map_sub]
  calc
    _ = (x.val + D.π x.val) - (y.val + D.π y.val) - (x.val - y.val) := by abel
    _ = _ := by rw [he,sub_self,zero_sub]

private def lift (x : D.quadratic) : D.quadratic := Function.invFun D.plus (D.plus x)

private theorem lift_spec (x : D.quadratic) : D.plus (D.lift x) = D.plus x :=
  Function.invFun_eq ⟨x,rfl⟩

/-- Inject into the product using one representative of each norm fibre.
This does not require the norm map to be surjective. -/
def normEmbedding : D.quadratic ↪ D.rational × D.twist where
  toFun x := (D.plus x, ⟨x.val - (D.lift x).val, D.difference _ _ (D.lift_spec x).symm⟩)
  inj' := by
    intro x y he
    have hplus : D.plus x = D.plus y := congrArg Prod.fst he
    have hdiff : x.val - (D.lift x).val = y.val - (D.lift y).val :=
      congrArg (fun p : D.rational × D.twist => p.2.val) he
    have hr : D.lift x = D.lift y := congrArg (Function.invFun D.plus) hplus
    rw [hr] at hdiff
    exact Subtype.ext ((sub_add_cancel _ (D.lift y).val).symm.trans
      ((congrArg (· + (D.lift y).val) hdiff).trans (sub_add_cancel _ _)))

private theorem factors_finite [Finite K] : Finite (D.rational × D.twist) := by
  have := Finite.of_injective _ D.encode_injective
  have : Finite D.rational := Finite.of_injective
    (Sum.inl : D.rational → D.Both) Sum.inl_injective
  have : Finite D.twist := Finite.of_injective
    (Sum.inr : D.twist → D.Both) Sum.inr_injective
  infer_instance

theorem quadratic_finite [Finite K] : Finite D.quadratic := by
  have := D.factors_finite
  exact Finite.of_injective D.normEmbedding D.normEmbedding.injective

theorem quadratic_bound [Fintype K] (hq : 1 < q) :
    Nat.card D.quadratic ≤ (q+1)^2 := by
  have := D.factors_finite
  have hl := Nat.card_le_card_of_injective _ D.normEmbedding.injective
  rw [Nat.card_prod] at hl
  exact hl.trans (by
    have hs := D.rational_twist_bound hq
    nlinarith [two_mul_le_add_sq (Nat.card D.rational) (Nat.card D.twist),
      Nat.pow_le_pow_left hs 2])

/-- Usable for an arbitrary concrete presentation of the finite Jacobian. -/
theorem jacobian_bound [Fintype K] (hq : 1 < q)
    {J : Type*} [Fintype J] (ι : J → E) (hinj : Function.Injective ι)
    (hfix : ∀ j, D.π (D.π (ι j)) = ι j) : Fintype.card J ≤ (q+1)^2 := by
  let f : J → D.quadratic := fun j => ⟨ι j, hfix j⟩
  have hf : Function.Injective f := fun _ _ h => hinj (congrArg Subtype.val h)
  have := D.quadratic_finite
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective f hf).trans (D.quadratic_bound hq)

end Norm

open LangGeometry

/-- Rational points over the quadratic constants are allowed in the
divisor group because the order of Q is greater than two. -/
theorem quadratic_away {E' : Type*} [AddCommGroup E'] (U : Elliptic.Quotient D E')
    {x : E} (hx : D.π (D.π x) = x) : U.φ x ∉ LangGeometry.pair U 1 := by
  have haux (y : E) (hy : D.π (D.π y) = y) (he : U.φ y = 1 • U.A) : False := by
    have h := marked_translation U he
    have h₂ : (LangGeometry.twist D.π)^[2] y = y := by
      simp [LangGeometry.twist,Function.iterate_succ_apply',hy]
    rw [h₂,sub_self,Nat.mul_one] at h
    exact D.order_gt.not_ge (Nat.le_of_dvd (by decide) (addOrderOf_dvd_of_nsmul_eq_zero h.symm))
  simp only [LangGeometry.pair, Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro (he | he)
  · exact haux x hx he
  · exact haux (-x) (by rw [map_neg,map_neg,hx]) (by rw [map_neg,he,neg_neg])

end BinaryHecke.Elliptic.Data
