import BinaryHecke.Weighted
import BinaryHecke.ExactScalar

/-!
# The exact spherical norm

We retain all degree-zero twists and use full automorphism groups.
Write Γ for X(k₂). A rational point labels a split double line and a
nonsplit self-extension. A nonrational point labels a pair of conjugate
lines, counted twice as the point runs over Γ. After multiplication by
2(q²−1), the two rational terms together give the square of the same
trace as the conjugate terms. Orthogonality of the square of the
character finishes the calculation.
-/

namespace BinaryHecke.Spherical

open Old

variable {Γ X R : Type*} [AddCommGroup Γ] [Fintype Γ] [CommRing R]

/-- The two-dimensional trace of a character and its inverse. -/
def tr (η : Γ → Rˣ) (x : Γ) : R := (η x:R) + ((η x)⁻¹:Rˣ).val

/-- Orthogonality for the square of the character. -/
theorem square_sum (η : Γ → Rˣ) (hη : ∀ x y, η (x+y) = η x * η y)
    {z : Γ} (hz : IsUnit ((η z:R)^2 - 1)) :
    ∑ x, (η x:R)^2 = 0 := by
  apply hz.mul_right_eq_zero.mp
  rw [sub_mul,one_mul,sub_eq_zero,Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft z)
  intro x
  change (η z:R)^2 * (η x:R)^2 = (η (z+x):R)^2
  rw [hη,Units.val_mul,mul_pow]

/-- Orthogonality requires neither a cyclic group nor a faithful
character. It suffices to know one point where the square differs
from one by a unit. -/
theorem trace_sum (η : Γ → Rˣ) (hη : ∀ x y, η (x+y) = η x * η y)
    {z : Γ} (hz : IsUnit ((η z:R)^2 - 1)) :
    ∑ x, tr η x ^ 2 = 2 * (Fintype.card Γ:R) := by
  have hi : ∀ x y, (η (x+y))⁻¹ = (η x)⁻¹ * (η y)⁻¹ := by
    intro x y
    rw [hη,mul_inv]
  have hu : IsUnit (((η z)⁻¹:Rˣ).val^2 - 1) := by
    have h : (η z:R)^2 * (((η z)⁻¹:Rˣ).val^2 - 1) = -((η z:R)^2 - 1) := by
      rw [mul_sub,← mul_pow,Units.mul_inv,one_pow,mul_one,neg_sub]
    exact (IsUnit.mul_iff.mp (h.symm ▸ hz.neg)).2
  have ht (x : Γ) : tr η x ^ 2 = (η x:R)^2 + ((η x)⁻¹:Rˣ).val^2 + 2 := by
    rw [tr,add_sq,mul_assoc,Units.mul_inv]
    ring
  simp only [ht,Finset.sum_add_distrib,square_sum η hη hz,
    square_sum (fun x => (η x)⁻¹) hi hu,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

variable [DecidableEq Γ] [Fintype X] [DecidableEq X]

/-- The weighted support count. Split and nonsplit rational classes
each occur once and the conjugate classes occur twice. Classes where
the function vanishes need not be listed. -/
def Counted (T : Finset Γ) (s j c : Γ → X) (F : X → R) : Prop :=
  ∀ v, F v ≠ 0 →
    2 * (T.filter fun y => s y = v).card +
    2 * (T.filter fun y => j y = v).card +
    (Tᶜ.filter fun y => c y = v).card = 2

omit [AddCommGroup Γ] [DecidableEq Γ] [Fintype Γ] in
private theorem sum_fiber (A : X → R) (s : Γ → X) (T : Finset Γ) :
    ∑ y ∈ T, A (s y) = ∑ v, ((T.filter fun y => s y = v).card:R) * A v := by
  rw [← Finset.sum_fiberwise T s]
  apply Fintype.sum_congr
  intro v
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]

omit [AddCommGroup Γ] in
/-- Push the three class families forward to the finite support. -/
theorem Counted.transfer {T : Finset Γ} {s j c : Γ → X} {F : X → R}
    (h : Counted T s j c F) (A : X → R) (hz : ∀ v, F v = 0 → A v = 0) :
    (∑ y ∈ T, 2 * (A (s y) + A (j y))) + (∑ y ∈ Tᶜ, A (c y)) = 2 * ∑ v, A v := by
  rw [← Finset.mul_sum,Finset.sum_add_distrib,sum_fiber A s,sum_fiber A j,sum_fiber A c,
    ← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Fintype.sum_congr
  intro v
  by_cases hv : F v = 0
  · rw [hz v hv]
    ring
  have hc := congrArg (Nat.cast : ℕ → R) (h v hv)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_two] at hc
  rw [mul_add,← mul_assoc,← mul_assoc,← add_mul,← add_mul,hc]

/-- The pointwise geometric input. The equations at the rational
split objects are the constant term and the degree-zero Fourier
normalization. At a conjugate pair we use the degree-two Hecke
equation on the split object. -/
structure Table (Γ : Type*) [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (q a : R) (b F : X → R) where
  η : Γ → Rˣ
  add : ∀ x y, η (x+y) = η x * η y
  rational : Finset Γ
  origin : 0 ∈ rational
  trivial : ∀ x ∈ rational, η x = 1
  split : Γ → X
  jordan : Γ → X
  pair : Γ → X
  counted : Counted rational split jordan pair F
  split_weight : ∀ x ∈ rational, q * (q-1) * (q^2-1) * b (split x) = 1
  jordan_weight : ∀ x ∈ rational, q * (q-1) * b (jordan x) = 1
  pair_weight : ∀ x ∉ rational, (q^2-1) * b (pair x) = 1
  constant : ∀ x ∈ rational, F (split x) + (q-1) * F (jordan x) = 0
  first : ∀ x ∈ rational, F (split x) - F (jordan x) = q * a
  degree_two : ∀ x ∉ rational, -(q^2-q) * F (pair x) = q * tr η x * F (split 0)

namespace Table

variable {q a : R} {b F : X → R} (D : Table Γ q a b F)

omit [Fintype X] in
/-- The rational values follow from the two normalization equations. -/
theorem rational_values (hq : IsUnit q) {x : Γ} (hx : x ∈ D.rational) :
    F (D.split x) = (q-1) * a ∧ F (D.jordan x) = -a := by
  have hj : F (D.jordan x) = -a := by
    apply hq.mul_left_cancel
    calc
      _ = (F (D.split x) + (q-1) * F (D.jordan x)) -
          (F (D.split x) - F (D.jordan x)) := by ring
      _ = _ := by rw [D.constant x hx,D.first x hx]; ring
  refine ⟨?_,hj⟩
  calc
    _ = (F (D.split x) - F (D.jordan x)) + F (D.jordan x) := by ring
    _ = _ := by rw [D.first x hx,hj]; ring

omit [Fintype X] in
/-- A degree-two modification of the trivial bundle has q²−q
nonrational directions. Twisting back to degree zero changes sign. -/
theorem pair_value (hq : IsUnit q) (h₁ : IsUnit (q-1)) {x : Γ} (hx : x ∉ D.rational) :
    F (D.pair x) = -(tr D.η x * a) := by
  apply (hq.mul h₁).mul_left_cancel
  calc
    _ = -(-(q^2-q) * F (D.pair x)) := by ring
    _ = _ := by rw [D.degree_two x hx,(D.rational_values hq D.origin).1]; ring

omit [Fintype X] in
/-- Combining the two rational terms exactly matches the character
trace squared at a rational point. -/
theorem rational_contribution (hq : IsUnit q) (h₁ : IsUnit (q-1)) {x : Γ}
    (hx : x ∈ D.rational) :
    2 * ((q^2-1) * b (D.split x) * F (D.split x)^2 +
      (q^2-1) * b (D.jordan x) * F (D.jordan x)^2) = a^2 * tr D.η x ^ 2 := by
  obtain ⟨hs,hj⟩ := D.rational_values hq hx
  rw [hs,hj,tr,D.trivial x hx,inv_one,Units.val_one]
  apply (hq.mul h₁).mul_left_cancel
  calc
    _ = 2 * ((q * (q-1) * (q^2-1) * b (D.split x)) * ((q-1)*a)^2 +
        (q * (q-1) * b (D.jordan x)) * (q^2-1) * (-a)^2) := by ring
    _ = _ := by rw [D.split_weight x hx,D.jordan_weight x hx]; ring

/-- Exact norm with the automorphism weights of the full bundle
classes and an arbitrary degree-zero coefficient a. -/
theorem norm (hq : IsUnit q) (h₁ : IsUnit (q-1)) (h₂ : IsUnit (2:R))
    {z : Γ} (hz : IsUnit ((D.η z:R)^2 - 1)) :
    (q^2-1) * weighted b F F = a^2 * (Fintype.card Γ:R) := by
  let A := fun v => (q^2-1) * b v * F v ^ 2
  have hA : (q^2-1) * weighted b F F = ∑ v, A v := by
    rw [weighted_apply,Finset.mul_sum]
    exact Fintype.sum_congr _ _ fun v => by unfold A; ring
  apply h₂.mul_left_cancel
  rw [hA,← D.counted.transfer A (fun v hv => by simp [A,hv])]
  calc
    _ = ∑ x, a^2 * tr D.η x ^ 2 := by
      rw [← Finset.sum_add_sum_compl D.rational]
      congr 1
      · exact Finset.sum_congr rfl fun x hx => D.rational_contribution hq h₁ hx
      · apply Finset.sum_congr rfl
        intro x hx
        have hx' := Finset.mem_compl.mp hx
        unfold A
        rw [D.pair_weight _ hx',D.pair_value hq h₁ hx']
        ring
    _ = _ := by rw [← Finset.mul_sum,trace_sum D.η D.add hz]; ring

/-- The norm is a unit when a and the order of Γ are units. -/
theorem norm_unit (hq : IsUnit q) (h₁ : IsUnit (q-1)) (h₂ : IsUnit (2:R))
    (ha : IsUnit a) (hΓ : IsUnit (Fintype.card Γ:R))
    {z : Γ} (hz : IsUnit ((D.η z:R)^2 - 1)) :
    IsUnit (weighted b F F) := by
  have hu := (ha.pow 2).mul hΓ
  rw [← D.norm hq h₁ h₂ hz] at hu
  exact (IsUnit.mul_iff.mp hu).2

end Table
open Parameters

variable {n a s q N C p e : ℕ} [Fact p.Prime]

omit [AddCommGroup Γ] [DecidableEq Γ] in
/-- The crude coordinate bound suffices for the order of Γ. -/
theorem point_bound (g : Good n a s q N C)
    {K : Type*} [Fintype K] (hk : Fintype.card K = q^2) (m : Γ ↪ Option (K × K)) :
    Fintype.card Γ ≤ q^C := by
  apply (Fintype.card_le_of_injective m m.injective).trans
  rw [Fintype.card_option,Fintype.card_prod,hk,← pow_add]
  have hq := g.q_large
  calc
    q ^ (2+2) + 1 ≤ q ^ 4 + q ^ 4 := Nat.add_le_add_left (Nat.one_le_pow _ _ g.q_pos) _
    _ = q ^ 4 * 2 := by ring
    _ ≤ q ^ 4 * q := Nat.mul_le_mul_left _ (by omega)
    _ = q ^ 5 := (pow_succ q 4).symm
    _ ≤ q ^ C := Nat.pow_le_pow_right g.q_pos g.c_min

/-- At the marked point either choice of the conjugate representative
gives a nontrivial square character, since u⁴−1 is a unit. -/
theorem Table.padic_norm_unit {A : ℤ_[p]} {b F : X → ℤ_[p]}
    (D : Table Γ (q:ℤ_[p]) A b F) (g : Good n a s q N C)
    (he : 0 < e) (hd : p^e ∣ remaining n q C) {u : ℤ_[p]ˣ}
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4)
    (hA : IsUnit A) (hΓ : Fintype.card Γ ≤ q^C)
    {z : Γ} (hz : D.η z = u^2 ∨ (D.η z)⁻¹ = u^2) :
    IsUnit (weighted b F F) := by
  have hp := (dvd_pow_self p he.ne').trans hd
  have h₁ := g.padic_q_power hp (by decide : 0 < 1) (by have := g.c_min; omega)
  rw [pow_one] at h₁
  apply D.norm_unit (g.padic_q hp) h₁ (g.padic_two hp) hA
    (g.padic_unit Fintype.card_pos hΓ hp) (z:=z)
  have hu' := g.padic_root_power he hd hu (by decide : 0 < 2) (by have := g.c_min; omega)
  rcases hz with hz|hz
  · rw [hz,Units.val_pow_eq_pow_val,← pow_mul]
    exact hu'
  · have hi : (D.η z:ℤ_[p])^2 * (u.val^(2*2) - 1) = -((D.η z:ℤ_[p])^2 - 1) := by
      rw [pow_mul,← Units.val_pow_eq_pow_val u 2,← hz,mul_sub,← mul_pow,Units.mul_inv,
        one_pow,mul_one,neg_sub]
    have hm := ((D.η z).isUnit.pow 2).mul hu'
    rw [hi] at hm
    simpa only [neg_neg] using hm.neg

end BinaryHecke.Spherical
