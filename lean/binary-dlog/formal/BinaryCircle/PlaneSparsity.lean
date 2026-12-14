import BinaryCircle.Sparsity
import BinaryCircle.PlaneNormalize

/-!
# Row support without a plane compatibility assumption

Even an arbitrary nonzero bilinear equation has at most q+1 distinct
projective roots on the Frobenius graph. This upper bound suffices
for the elimination budget. It does not require that the weights in
the computation give the true multiplicities of a rational circle.
-/

namespace BinaryCircle.Plane.Raw

open Polynomial Finset

variable {K : Type*} [Field K] {q : ℕ} (A : Raw K)

/-- Affine restriction to the Frobenius graph. -/
noncomputable def graphPoly (q : ℕ) : K[X] :=
  C A.e * X^(q+1) + C A.t * X^1 + C A.u * X^q + C A.f * X^0

theorem graph_eval (z : K) : (A.graphPoly q).eval z = A.eval (some z) (frob q (some z)) := by
  simp only [graphPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X, frob, Option.map_some, eval]
  ring

theorem graph_ne (hq : 1 < q) (ha : A.Nonzero) : A.graphPoly q ≠ 0 := by
  intro he
  have hc (n : ℕ) := congrArg (fun P : K[X] => P.coeff n) he
  simp only [graphPoly, coeff_add, coeff_C_mul_X_pow, coeff_zero] at hc
  have h₀ := hc 0
  have h₁ := hc 1
  have ht := hc q
  have he' := hc (q+1)
  have hpos : 0 < q := by omega
  have hq₁ : 1 < q+1 := by omega
  simp only [if_pos, if_neg hq.ne, if_neg hq.ne', if_neg hpos.ne, if_neg hpos.ne',
    if_neg hq₁.ne, if_neg hq₁.ne', if_neg (Nat.succ_ne_zero q),
    if_neg (Nat.zero_ne_add_one q), if_neg (Nat.ne_of_lt (Nat.lt_succ_self q)),
    if_neg (Nat.ne_of_gt (Nat.lt_succ_self q)), if_neg zero_ne_one, if_neg one_ne_zero,
    add_zero, zero_add] at h₀ h₁ ht he'
  simp [Nonzero, h₀, h₁, ht, he'] at ha

theorem graph_degree (hq : 1 < q) : (A.graphPoly q).natDegree ≤ q+1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [graphPoly, coeff_add, coeff_C_mul_X_pow]
  split_ifs <;> first | omega | simp

theorem graph_degree_at_infinity (hq : 1 < q) (he : A.e = 0) :
    (A.graphPoly q).natDegree ≤ q := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [graphPoly, he, map_zero, zero_mul, zero_add, coeff_add, coeff_C_mul_X_pow]
  split_ifs <;> first | omega | simp

variable [DecidableEq K]

theorem mult_ne_zero_iff (q : ℕ) (x : Option K) :
    A.mult q x ≠ 0 ↔ A.eval x (frob q x) = 0 := by
  unfold mult
  split_ifs <;> simp_all

/-- The possible point at infinity is charged against the missing
leading coefficient. -/
theorem support_bound [Fintype K] (hq : 1 < q) (ha : A.Nonzero) :
    (univ.filter fun x => A.mult q x ≠ 0).card ≤ q+1 := by
  let Z := univ.filter (fun z => (A.graphPoly q).eval z = 0)
  have hz : Z.card ≤ (A.graphPoly q).natDegree := by
    by_contra! h
    exact A.graph_ne hq ha (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Z
      (fun z hmem => (mem_filter.mp hmem).2) h)
  have he : (univ.filter fun x => A.mult q x ≠ 0).card =
      (if A.e = 0 then 1 else 0) + Z.card := by
    rw [card_filter, Fintype.sum_option]
    unfold Z
    rw [card_filter]
    simp only [mult_ne_zero_iff, graph_eval]
    rfl
  rw [he]
  split
  · rename_i h
    have hh := A.graph_degree_at_infinity hq h
    omega
  · exact (zero_add _).le.trans (hz.trans (A.graph_degree hq))

end BinaryCircle.Plane.Raw

namespace BinaryCircle.Data

open Finset
open _root_.BinaryCircle.Matrix

variable {T Γ X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [DecidableEq T] [DecidableEq X] [DecidableEq R] [Fintype T] [Fintype X]
  (D : Data T Γ X I R)

/-- A bound on distinct active labels suffices over any coefficient
ring, regardless of the total of the positive multiplicities. -/
theorem sparse_of_labels (q : ℕ)
    (hs : ∀ j a i k, (univ.filter fun x => D.mult j a i k x ≠ 0).card ≤ q+1)
    (r : Rows T Γ I) : (locations (D.matrix r)).card ≤ q+5 := by
  rcases r with a|⟨j,t⟩|⟨j,a,i,k⟩
  · exact (D.symmetry_support a).trans (by omega)
  · exact (D.fiber_support j t).trans (by omega)
  let n := D.mult j a i k
  let p : Cols T X → R := pointRow j (fun x => (n x : R))
  have hsub : locations p ⊆ (univ.filter fun x => n x ≠ 0).image (fun x => Sum.inl (j,x)) := by
    rintro (⟨b,x⟩|t) hc
    · have he := (mem_locations _ _).mp hc
      by_cases hj : j = b
      · subst b
        have hn : n x ≠ 0 := fun hz => he (by simp [p, pointRow, hz])
        exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,hn⟩, rfl⟩
      · exact (he (by simp [p, pointRow, hj])).elim
    · exact ((mem_locations _ _).mp hc rfl).elim
  have hp : (locations p).card ≤ q+1 :=
    (card_le_card hsub).trans (card_image_le.trans (hs j a i k))
  change (locations (p - (D.totalRow j (D.b j - a) i + D.totalRow j (D.b j + a) k))).card ≤ (q+1)+(2+2)
  exact (locations_sub _ _).trans (Nat.add_le_add hp
    ((locations_add _ _).trans (Nat.add_le_add (D.total_support _ _ _) (D.total_support _ _ _))))

end BinaryCircle.Data
