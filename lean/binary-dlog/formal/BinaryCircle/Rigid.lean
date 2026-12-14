import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Frobenius intersections of a projectivity

Work over the geometric field. The affine equation of the graph on
the conjugate diagonal is (cX+d)X^q−(aX+b). Its derivative and the
equation generate the determinant, so the finite roots are simple.
The missing leading coefficient corresponds precisely to the point
at infinity. Symmetry places every root in the quadratic field.
-/

noncomputable section

namespace BinaryCircle.Rank

open Polynomial Finset

variable {F : Type*} [Field F] {q : ℕ}

/-- The point at infinity is `none`. -/
def σ (q : ℕ) (x : Option F) : Option F := x.map (· ^ q)

@[simp] theorem σ_none (q : ℕ) : σ q (none : Option F) = none := rfl
@[simp] theorem σ_some (q : ℕ) (t : F) : σ q (some t) = some (t^q) := rfl

/-- A representative vector of a geometric line. -/
def vec : Option F → F × F
  | none => (1,0)
  | some x => (x,1)

/-- The functional cutting out the line. -/
def row : Option F → F × F →ₗ[F] F
  | none => LinearMap.snd F F F
  | some x => LinearMap.fst F F F - x • LinearMap.snd F F F

@[simp] theorem row_none (v : F × F) : row none v = v.2 := rfl
@[simp] theorem row_some (x : F) (v : F × F) : row (some x) v = v.1-x*v.2 := rfl

theorem vec_ne (x : Option F) : vec x ≠ 0 := by cases x <;> simp [vec]
@[simp] theorem row_vec (x : Option F) : row x (vec x) = 0 := by cases x <;> simp [vec]

theorem row_zero (x : Option F) (v : F × F) (hv : row x v = 0) :
    ∃ t : F, v = t • vec x := by
  cases x with
  | none =>
    refine ⟨v.1,?_⟩
    rw [row_none] at hv
    ext <;> simp [vec,hv]
  | some x =>
    rw [row_some,sub_eq_zero] at hv
    refine ⟨v.2,?_⟩
    ext <;> simp [vec,hv,mul_comm]

theorem row_unique {x y : Option F} {v : F × F} (hv : v ≠ 0)
    (hx : row x v = 0) (hy : row y v = 0) : x = y := by
  obtain ⟨t,ht⟩ := row_zero x v hx
  have hn : t ≠ 0 := by intro he; exact hv (by rw [ht,he,zero_smul])
  rw [ht,map_smul,smul_eq_mul] at hy
  have he := (mul_eq_zero.mp hy).resolve_left hn
  cases x <;> cases y <;> simp [vec] at he ⊢
  exact sub_eq_zero.mp he

theorem row_exists (v : F × F) : ∃ x : Option F, row x v = 0 := by
  by_cases h : v.2 = 0
  · exact ⟨none,h⟩
  · exact ⟨some (v.1/v.2),by rw [row_some,div_mul_cancel₀ _ h,sub_self]⟩

abbrev Projectivity (F : Type*) [Field F] := (F × F) ≃ₗ[F] (F × F)

def Graph (U : Projectivity F) (x y : Option F) : Prop := row y (U (vec x)) = 0

theorem graph_unique (U : Projectivity F) {x y z : Option F}
    (hx : Graph U x z) (hy : Graph U y z) : x = y := by
  have aux (w : Option F) (hw : Graph U w z) : row w (U.symm (vec z)) = 0 := by
    obtain ⟨t,ht⟩ := row_zero z _ hw
    have hn : t ≠ 0 := by
      intro he
      exact vec_ne w (U.injective (by rw [ht,he,zero_smul,map_zero]))
    have he := congrArg (fun v => row w (U.symm v)) ht
    simp only [U.symm_apply_apply,row_vec,map_smul,smul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hn
  apply row_unique _ (aux x hx) (aux y hy)
  intro h
  exact vec_ne z (U.symm.injective (by rw [h,map_zero]))

namespace Projectivity

variable (U : Projectivity F)

def a := (U (1,0)).1
def b := (U (0,1)).1
def c := (U (1,0)).2
def d := (U (0,1)).2

theorem apply_pair (x y : F) :
    U (x,y) = (U.a*x+U.b*y,U.c*x+U.d*y) := by
  have h : (x,y) = x • ((1,0) : F × F) + y • ((0,1) : F × F) := by ext <;> simp
  rw [h,map_add,map_smul,map_smul]
  ext <;> simp [a,b,c,d,mul_comm]

theorem det_ne : U.a*U.d-U.b*U.c ≠ 0 := by
  intro h
  have hv : (U.d,-U.c) = (0,0) := by
    apply U.injective
    rw [U.apply_pair, show ((0,0):F × F) = 0 from rfl, map_zero]
    exact Prod.ext (by change U.a*U.d+U.b*(-U.c) = 0; rwa [mul_neg, ← sub_eq_add_neg])
      (by change U.c*U.d+U.d*(-U.c) = 0; ring)
  have hd : U.d = 0 := congrArg Prod.fst hv
  have hc : U.c = 0 := neg_eq_zero.mp (congrArg Prod.snd hv)
  obtain ⟨⟨x,y⟩,hh⟩ := U.surjective (0,1)
  rw [U.apply_pair,hc,hd,zero_mul,zero_mul,zero_add] at hh
  exact zero_ne_one (congrArg Prod.snd hh)

def equation (q : ℕ) : F[X] := (C U.c * X + C U.d) * X^q - (C U.a * X + C U.b)

theorem affine (q : ℕ) (x : F) :
    Graph U (some x) (σ q (some x)) ↔ (U.equation q).eval x = 0 := by
  rw [Graph, σ_some, vec, row_some, U.apply_pair, equation]
  simp only [eval_sub,eval_mul,eval_add,eval_pow,eval_X,eval_C,mul_one,
    sub_eq_zero]
  rw [mul_comm (x^q), eq_comm]

theorem infinity (q : ℕ) : Graph U none (σ q none) ↔ U.c = 0 := Iff.rfl

private theorem aff_bound (x y : F) : (C x * X + C y).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
    (by simp))

theorem equation_degree [DecidableEq F] (hq : 1 < q) :
    (U.equation q).natDegree = if U.c = 0 then q else q+1 := by
  classical
  rw [equation]
  have hh := aff_bound U.a U.b
  split
  · rename_i hc
    have hd : U.d ≠ 0 := by
      intro hd
      exact U.det_ne (by rw [hc,hd,mul_zero,mul_zero,sub_zero])
    rw [hc,C_0,zero_mul,zero_add,natDegree_sub_eq_left_of_natDegree_lt
      (by rw [natDegree_C_mul_X_pow _ _ hd]; omega),natDegree_C_mul_X_pow _ _ hd]
  · rename_i hc
    have hd : (C U.c * X + C U.d).natDegree = 1 := by
      have hlt : (C U.d).natDegree < (C U.c * X).natDegree := by
        rw [natDegree_C_mul hc,natDegree_C,natDegree_X]
        decide
      rw [natDegree_add_eq_left_of_natDegree_lt hlt,natDegree_C_mul hc,natDegree_X]
    have hn : C U.c * X + C U.d ≠ 0 := by intro he; rw [he,natDegree_zero] at hd; omega
    have hl : ((C U.c * X + C U.d) * X^q).natDegree = q+1 := by
      rw [natDegree_mul hn (pow_ne_zero _ X_ne_zero),hd,natDegree_X_pow,add_comm]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega),hl]

theorem equation_separable (hq : (q:F) = 0) : (U.equation q).Separable := by
  have hd : derivative (U.equation q) = C U.c * X^q - C U.a := by
    simp [equation,derivative_X_pow,hq]
  let t := U.a * U.d - U.b * U.c
  refine ⟨C t⁻¹ * C U.c, -(C t⁻¹ * (C U.c * X + C U.d)),?_⟩
  rw [hd,equation]
  calc
    _ = C t⁻¹ * C t := by
      conv_rhs => rhs; unfold t; rw [C_sub,C_mul,C_mul]
      ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ (show t ≠ 0 from U.det_ne), C_1]

/-- There are q+1 distinct geometric solutions, including infinity
exactly when the lower left matrix entry vanishes. -/
theorem count [IsAlgClosed F] (hq : 1 < q) (hc : (q:F) = 0)
    (μ : Finset (Option F)) (hm : ∀ x, x ∈ μ ↔ Graph U x (σ q x)) :
    μ.card = q+1 := by
  classical
  let S := (U.equation q).roots.toFinset.image some
  have hne : U.equation q ≠ 0 := by
    intro he
    have h := U.equation_degree hq
    rw [he,natDegree_zero] at h
    split at h <;> omega
  have hcard : S.card = if U.c = 0 then q else q+1 := by
    unfold S
    rw [Finset.card_image_of_injective _ (show Function.Injective (some : F → Option F) from fun _ _ => Option.some.inj),
      Multiset.toFinset_card_of_nodup (nodup_roots (U.equation_separable hc)),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,U.equation_degree hq]
  have hfin (x : F) : some x ∈ μ ↔ some x ∈ S := by
    rw [hm,U.affine]
    simp [S,mem_roots hne,IsRoot.def]
  have hnone : none ∉ S := by simp [S]
  by_cases h : U.c = 0
  · have he : μ = insert none S := by
      ext x
      cases x with
      | none => rw [hm,U.infinity]; simp [h]
      | some x => simpa using hfin x
    rw [he,card_insert_of_notMem hnone,hcard,if_pos h]
  · have he : μ = S := by
      ext x
      cases x with
      | none => rw [hm,U.infinity]; simp [h,hnone]
      | some x => exact hfin x
    rw [he,hcard,if_neg h]

end Projectivity

/-- All rational directions over the quadratic extension, in geometric
coordinates. -/
def Rational (q : ℕ) (μ : Finset (Option F)) : Prop :=
  ∀ x, x ∈ μ ↔ σ q (σ q x) = x

variable {μ : Finset (Option F)}

theorem Rational.card [IsAlgClosed F] (h : Rational q μ) (hq : 1 < q)
    (hc : (q:F) = 0) : μ.card = q^2+1 := by
  apply Projectivity.count (LinearEquiv.refl F (F × F)) (Nat.one_lt_pow (by decide) hq)
    (by rw [Nat.cast_pow,hc,zero_pow (by decide : 2 ≠ 0)])
  intro x
  rw [h]
  have he : σ q (σ q x) = σ (q^2) x := by
    cases x <;> simp [sq,pow_mul]
  rw [he]
  constructor
  · intro hx
    rw [Graph,hx,LinearEquiv.refl_apply,row_vec]
  · intro hx
    exact row_unique (vec_ne x) hx (row_vec x)

/-- Symmetry of the graph puts every solution on the rational locus.
No descent of a matrix representative is assumed. -/
theorem Rational.contains (h : Rational q μ) {U : Projectivity F}
    (hsym : ∀ x y, Graph U x y → Graph U (σ q y) (σ q x))
    {x : Option F} (hx : Graph U x (σ q x)) : x ∈ μ :=
  (h x).mpr (graph_unique U (hsym _ _ hx) hx)

end BinaryCircle.Rank
