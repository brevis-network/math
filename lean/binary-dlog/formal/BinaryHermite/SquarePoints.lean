import BinaryHermite.Square
import BinaryCircle.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Polynomial.Roots

/-!
# Unit order of the quadratic-extension point group

For the trace homomorphism the image lies in the fixed group and the
kernel in the anti-fixed group. Each group has at most 2q elements by
the horizontal coordinate alone. Neither trace surjectivity nor a
point-count estimate for the quadratic extension is required.
-/

namespace BinaryHermite.Square

open Finset Polynomial

variable {n a q d : ℕ} {T Γ K : Type*} [AddCommGroup T] [AddCommGroup Γ]
  [Fintype T] [Fintype Γ] [Field K]

theorem points_unit (P : Square n a q d) (g : BinaryCircle.Geometry T Γ)
    (hT : Fintype.card T ≤ 2*q) (hG : Nat.card g.tr.ker ≤ 2*q) :
    IsUnit (Fintype.card Γ : ZMod ((remaining n q)^2)) := by
  have hR : Nat.card g.tr.range ≤ 2*q := by
    refine (Nat.card_le_card_of_injective (fun x : g.tr.range => (x:T))
      Subtype.val_injective).trans ?_
    rw [Nat.card_eq_fintype_card]
    exact hT
  apply P.group_unit Nat.card_pos hG Nat.card_pos hR
  rw [← Nat.card_eq_fintype_card, ← g.tr.ker.card_mul_index, AddSubgroup.index_ker]

/-- The horizontal coordinate over a field containing the quadratic
extension. The origin is assigned the same coordinate as the unique
nonidentity point of order two. -/
structure Coordinates (g : BinaryCircle.Geometry T Γ) (q : ℕ) (K : Type*) [Field K] where
  x : Γ → K
  frob : ∀ z, x (g.σ z) = (x z)^q
  neg : ∀ z, x (-z) = x z
  pair : ∀ z w, z ≠ 0 → w ≠ 0 → x z = x w → z = w ∨ z = -w
  self : ∀ z, x z = x 0 → -z = z

namespace Coordinates

variable {g : BinaryCircle.Geometry T Γ} (D : Coordinates g q K)

omit [Fintype T] [Fintype Γ] in
theorem fiber [DecidableEq K] (Z : Finset Γ) (t : K) :
    (Z.filter fun z => D.x z = t).card ≤ 2 := by
  classical
  have pair_le (u v : Γ) : ({u, v} : Finset Γ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  by_cases hex : ∃ z, z ∈ Z ∧ z ≠ 0 ∧ D.x z = t
  · obtain ⟨z, _, hz, ht⟩ := hex
    by_cases he : t = D.x 0
    · apply le_trans _ (pair_le 0 z)
      apply Finset.card_le_card
      intro w hw
      have heq := (mem_filter.mp hw).2.trans ht.symm
      by_cases hw' : w = 0
      · simp [hw']
      have h := D.pair w z hw' hz heq
      rw [D.self z (ht.trans he)] at h
      simp [h.elim id id]
    · apply le_trans _ (pair_le z (-z))
      apply Finset.card_le_card
      intro w hw
      have hw' := (mem_filter.mp hw).2
      have hn : w ≠ 0 := by intro h; rw [h] at hw'; exact he hw'.symm
      exact mem_insert.mpr ((D.pair w z hn hz (hw'.trans ht.symm)).imp_right
        (fun h => mem_singleton.mpr h))
  · apply le_trans _ (pair_le 0 0)
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hw, ht⟩ := mem_filter.mp hw
    exact mem_insert.mpr (.inl (by by_contra h; exact hex ⟨w, hw, h, ht⟩))

omit [Fintype T] [Fintype Γ] in
theorem bound_of_power {m : ℕ} {Y : Type*} [Fintype Y] (hq : 1 < m)
    (f : Y → Γ) (hf : Function.Injective f)
    (hp : ∀ y, (D.x (f y))^m = D.x (f y)) :
    Fintype.card Y ≤ 2*m := by
  classical
  let Z := univ.image f
  have hZ : Z.card = Fintype.card Y := (card_image_of_injective univ hf).trans card_univ
  have hdeg : (X^m-X:K[X]).natDegree = m := by
    have hlt : (X:K[X]).natDegree < (X^m:K[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]
      exact hq
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hne : (X^m-X:K[X]) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  have hc : (Z.image D.x).card ≤ m := by
    apply le_trans _ hdeg.le
    apply card_le_degree_of_subset_roots
    intro t ht
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (show t ∈ Z.image D.x from ht)
    obtain ⟨y, _, rfl⟩ := mem_image.mp hz
    rw [mem_roots hne, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    exact hp y
  have hmap : Set.MapsTo D.x (Z : Set Γ) (Z.image D.x : Set K) :=
    fun z hz => mem_image_of_mem D.x hz
  rw [← hZ, card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _t ∈ Z.image D.x, 2 := sum_le_sum (fun t _ => D.fiber Z t)
    _ = 2 * (Z.image D.x).card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 2 hc

include D in
omit [Fintype T] [Fintype Γ] in
/-- The two geometric signs have the same coordinate, hence every
sign-fixed subset embeds over at most q distinct horizontal values. -/
theorem bound {Y : Type*} [Fintype Y] (hq : 1 < q)
    (f : Y → Γ) (hf : Function.Injective f)
    (hsgn : ∀ y, g.σ (f y) = f y ∨ g.σ (f y) = -f y) :
    Fintype.card Y ≤ 2*q := by
  apply D.bound_of_power hq f hf
  intro y
  rw [← D.frob]
  rcases hsgn y with h|h
  · rw [h]
  · rw [h, D.neg]

omit [Fintype T] [Fintype Γ] in
theorem quadratic (z : Γ) : D.x z ^ (q^2) = D.x z := by
  rw [sq, pow_mul, ← D.frob, ← D.frob, g.invol]

include D in
omit [Fintype T] [Fintype Γ] in
theorem finite_total (hq : 1 < q) : Finite Γ := by
  classical
  by_contra h
  let : Infinite Γ := ⟨h⟩
  obtain ⟨Z,hZ⟩ := Infinite.exists_subset_card_eq Γ (2*q^2+1)
  have hb := D.bound_of_power (one_lt_pow₀ hq (by decide : (2:ℕ) ≠ 0))
    (fun z : Z => (z:Γ)) Subtype.val_injective (fun _ => D.quadratic _)
  rw [Fintype.card_coe, hZ] at hb
  omega

include D in
omit [Fintype T] [Fintype Γ] in
theorem finite_base (hq : 1 < q) : Finite T := by
  let : Finite Γ := D.finite_total hq
  exact Finite.of_injective g.ι g.inj

include D in
omit [Fintype T] [Fintype Γ] in
theorem total_bound (hq : 1 < q) : Nat.card Γ ≤ 2*q^2 := by
  let : Finite Γ := D.finite_total hq
  let : Fintype Γ := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact D.bound_of_power (one_lt_pow₀ hq (by decide : (2:ℕ) ≠ 0))
    id Function.injective_id D.quadratic

include D

omit [Fintype Γ] in
theorem fixed_bound (hq : 1 < q) : Fintype.card T ≤ 2*q :=
  D.bound hq g.ι g.inj fun t => .inl ((g.fixed _).mpr ⟨t, rfl⟩)

omit [Fintype T] in
theorem anti_bound (hq : 1 < q) : Nat.card g.tr.ker ≤ 2*q := by
  classical
  let : Fintype g.tr.ker := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  apply D.bound hq (fun t : g.tr.ker => (t:Γ)) Subtype.val_injective
  intro t
  right
  have ht := g.tr_spec (t:Γ)
  rw [AddMonoidHom.mem_ker.mp t.property, map_zero] at ht
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans ht.symm)

end Coordinates

theorem points_unit_of_coords (P : Square n a q d) (g : BinaryCircle.Geometry T Γ)
    (D : Coordinates g q K) :
    IsUnit (Fintype.card Γ : ZMod ((remaining n q)^2)) := by
  have hq : 1 < q := by have := P.q_large; omega
  exact P.points_unit g (D.fixed_bound hq) (D.anti_bound hq)

omit [Fintype T] [Fintype Γ] in
theorem points_unit_nat (P : Square n a q d) (g : BinaryCircle.Geometry T Γ)
    (D : Coordinates g q K) :
    IsUnit (Nat.card Γ : ZMod ((remaining n q)^2)) := by
  have hq : 1 < q := by have := P.q_large; omega
  let : Finite Γ := D.finite_total hq
  let : Finite T := D.finite_base hq
  let : Fintype Γ := Fintype.ofFinite _
  let : Fintype T := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact P.points_unit_of_coords g D

section Model

open BinaryHecke.Model WeierstrassCurve

variable {k : Type*} [Field k] [Algebra k K] [Fintype k] [DecidableEq K]
  [CharP K 2] {A C : k}

omit [Fintype k] [DecidableEq K] in
private theorem zero_coordinate (P : Point K A C) (hz : x P = x (0 : Point K A C)) :
    -P = P := by
  have hy : y (-P) = y P := by
    rw [y_neg, hz]
    exact add_zero _
  cases P with
  | zero => rfl
  | some u v h =>
    rw [Affine.Point.neg_some, Affine.Point.some.injEq]
    exact ⟨rfl, hy⟩

omit [Fintype T] [Fintype Γ] in
/-- The ordinary Weierstrass model supplies the coordinate data for
either sign of Frobenius, hence also for the quadratic twist. -/
def modelCoordinates (g : BinaryCircle.Geometry T Γ)
    (f : Γ →+ Point K A C) (hf : Function.Injective f) (hk : Fintype.card k = q)
    (hσ : ∀ z, f (g.σ z) = π K A C (f z) ∨ f (g.σ z) = -π K A C (f z)) :
    Coordinates g q K where
  x z := x (f z)
  frob z := by
    rw [← hk, ← x_frob]
    rcases hσ z with h|h
    · rw [h]
    · rw [h, x_neg]
  neg z := by rw [map_neg, x_neg]
  pair z w hz hw he := by
    have hn (z : Γ) (h : z ≠ 0) : f z ≠ 0 := (map_ne_zero_iff _ hf).mpr h
    exact (BinaryHecke.Model.pair (f z) (f w) (hn z hz) (hn w hw) he).imp
      (fun h => hf h) (fun h => hf (h.trans (map_neg f w).symm))
  self z hz := hf (by rw [map_neg]; exact zero_coordinate _ (by rwa [map_zero] at hz))

theorem points_unit_model (P : Square n a q d) (g : BinaryCircle.Geometry T Γ)
    (f : Γ →+ Point K A C) (hf : Function.Injective f) (hk : Fintype.card k = q)
    (hσ : ∀ z, f (g.σ z) = π K A C (f z) ∨ f (g.σ z) = -π K A C (f z)) :
    IsUnit (Fintype.card Γ : ZMod ((remaining n q)^2)) :=
  P.points_unit_of_coords g (modelCoordinates g f hf hk hσ)

end Model
end BinaryHermite.Square
