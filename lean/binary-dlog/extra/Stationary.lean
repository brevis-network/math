import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Scalar readout from stationary preimages

The lifted equations live in S. In the application S = ZMod (L*L),
e = L and reduction goes to ZMod L. No ambient rank assumption is made.
The common vector is P and the true vector is v. The letter W denotes
the bilinear pairing itself. These lemmas are independent of BinaryPT.
-/

namespace Stationary

variable {S R X Y I : Type*} [CommRing S] [CommRing R]
  [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]

/-- Directions whose anchor image is zero modulo the modulus of interest. -/
def Tests (e : S) (C : X →ₗ[S] Y) (M : I → X →ₗ[S] Y)
    (W : Y →ₗ[S] Y →ₗ[S] S) (x : X) : Prop :=
  ∀ i t y, C t = e • y → W (C t) (M i x) = 0

section Lift
variable (e k : S) (C : X →ₗ[S] Y) (M : I → X →ₗ[S] Y)
    (W : Y →ₗ[S] Y →ₗ[S] S) (P : Y)

/-- Orthogonality and the known norm determine all pairings against the
true column, including when the selected anchor coefficient is a nonunit. -/
theorem paired (he : e*e = 0) (hp : W P P = e*k)
    (hc : ∀ z, W (C z) P = 0) (hm : ∀ i z, W P (M i z) = 0)
    {v : X} {d : I → S} (hv : ∀ i, ∃ u, M i v = d i • P + e • u)
    {x : X} {a : S} {y : Y} (hx : C x = a • P + e • y) (i : I) :
    W (C x) (M i v) = -(e * a * k * d i) := by
  have ha := hc x
  rw [hx, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hp] at ha
  obtain ⟨u, hu⟩ := hv i
  rw [hx, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hm, hu, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  linear_combination d i * ha + W y u * he

/-- Every true vector passes all the homogeneous linear tests. -/
theorem true_passes (he : e*e = 0)
    (hc : ∀ z, W (C z) P = 0)
    {v : X} {d : I → S} (hv : ∀ i, ∃ u, M i v = d i • P + e • u) :
    Tests e C M W v := by
  intro i t y ht
  obtain ⟨u, hu⟩ := hv i
  rw [hu, map_add, map_smul, map_smul, hc, ht, map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination W y u * he

/-- Lifted self-pairings are divisible by the modulus e. -/
theorem divisible (hm : ∀ i z, W P (M i z) = 0)
    {x : X} {a : S} {y : Y} (hx : C x = a • P + e • y) (i : I) :
    ∃ q, W (C x) (M i x) = e*q := by
  refine ⟨W y (M i x), ?_⟩
  rw [hx, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hm, mul_zero, zero_add]

/-- Both arguments in a divided pairing can use arbitrary lifts. For a
kernel direction the coefficient of P in the first argument is zero. -/
theorem lift_invariant (he : e*e = 0) (hm : ∀ i z, W P (M i z) = 0)
    (hs : ∀ i x y, W (C x) (M i y) = W (C y) (M i x))
    {x y : X} {a b : S} {u w : Y}
    (hx : C x = a • P + e • u) (hy : C y = b • P + e • w)
    (i : I) (dx dy : X) :
    W (C (x + e • dx)) (M i (y + e • dy)) = W (C x) (M i y) := by
  have step {z : X} {s : S} {v : Y} (hz : C z = s • P + e • v) (t dt : X) :
      W (C z) (M i (t + e • dt)) = W (C z) (M i t) := by
    rw [map_add, map_smul, map_add, map_smul, smul_eq_mul, add_eq_left,
      hz, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hm, mul_zero, zero_add,
      ← mul_assoc, he, zero_mul]
  have hy' : C (y + e • dy) = b • P + e • (w + C dy) := by
    rw [map_add, map_smul, hy, smul_add, add_assoc]
  rw [hs, step hy', hs, step hx]

/-- The readout identity does not divide by either anchor coefficient. -/
theorem readout (he : e*e = 0) (hp : W P P = e*k)
    (hc : ∀ z, W (C z) P = 0) (hm : ∀ i z, W P (M i z) = 0)
    (hs : ∀ i x y, W (C x) (M i y) = W (C y) (M i x))
    {v : X} {d : I → S} (hv : ∀ i, ∃ u, M i v = d i • P + e • u)
    {r : S} {u : Y} (hr : C v = r • P + e • u)
    {x : X} {a : S} {y : Y} (hx : C x = a • P + e • y)
    (st : Tests e C M W x) (i : I) (q : S) (hq : W (C x) (M i x) = e*q) :
    e * (r*q + k*a^2*d i) = 0 := by
  have ht : C (r • x - a • v) = e • (r • y - a • u) := by
    rw [map_sub, map_smul, map_smul, hx, hr, smul_add, smul_add, smul_sub,
      smul_comm r a, smul_comm r e, smul_comm a e]
    abel
  have h := st i _ _ ht
  rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hq, hs i v x,
    paired e k C M W P he hp hc hm hv hx i] at h
  linear_combination h

end Lift

/-- A primitive right hand side makes the anchor a unit and fixes the
scale. This step is valid over an arbitrary commutative residue ring. -/
theorem recover [Fintype I] (d q : I → R) (a k r : R)
    (ha : IsUnit a) (hk : IsUnit k)
    (primitive : ∃ w : I → R, ∑ i, w i * d i = 1)
    (h : ∀ i, r*q i + k*a^2*d i = 0) :
    IsUnit r ∧ ∃ u : Rˣ, ∀ i, q i = ↑u * d i := by
  let s := -(k*a^2)
  have hs : IsUnit s := (hk.mul (ha.pow 2)).neg
  have eq (i : I) : r*q i = s*d i := by
    dsimp [s]
    linear_combination h i
  obtain ⟨w, hw⟩ := primitive
  have prod : r * (∑ i, w i * q i) = s := by
    calc
      _ = ∑ i, w i * (r * q i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = ∑ i, w i * (s * d i) := by simp_rw [eq]
      _ = s * (∑ i, w i * d i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = s := by rw [hw, mul_one]
  have hr : IsUnit r := isUnit_of_mul_isUnit_left (by rw [prod]; exact hs)
  refine ⟨hr, hr.unit⁻¹*hs.unit, fun i => ?_⟩
  apply hr.mul_right_injective
  change r * q i = r * (↑(hr.unit⁻¹ * hs.unit) * d i)
  rw [eq, Units.val_mul, ← mul_assoc, ← mul_assoc, hs.unit_spec]
  have hi : r * ↑hr.unit⁻¹ = 1 := by simpa only [hr.unit_spec] using Units.mul_inv hr.unit
  rw [hi, one_mul]

/-- Exact cancellation of one factor L at precision L^2. -/
theorem cancel_modulus {L : ℕ} [NeZero L] (x : ZMod (L*L)) :
    (L : ZMod (L*L)) * x = 0 ↔
      ZMod.castHom (dvd_mul_right L L) (ZMod L) x = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod (L*L)) = x :=
    ⟨x.val, ZMod.natCast_zmod_val x⟩
  rw [map_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    ZMod.natCast_eq_zero_iff, Nat.mul_dvd_mul_iff_left (NeZero.pos L)]

/-- Cancel the precision L first, and then reduce further to any D dividing L. -/
theorem cancel_to_divisor {D L : ℕ} [NeZero L] (hD : D ∣ L)
    (z : ZMod (L*L)) (hz : (L : ZMod (L*L))*z = 0) :
    ZMod.castHom (dvd_mul_of_dvd_left hD L) (ZMod D) z = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod (L*L)) = z := ⟨z.val, ZMod.natCast_zmod_val z⟩
  have hh := (cancel_modulus _).mp hz
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hh ⊢
  exact hD.trans hh

/-- Apply the readout directly to any factor of L where the stationary
anchor is a unit. Primitivity is required only after reduction to that factor. -/
theorem readout_factor {L D : ℕ} [NeZero L] [Fintype I] (hD : D ∣ L)
    {U V : Type*} [AddCommGroup U] [Module (ZMod (L*L)) U]
    [AddCommGroup V] [Module (ZMod (L*L)) V]
    (C : U →ₗ[ZMod (L*L)] V) (M : I → U →ₗ[ZMod (L*L)] V)
    (W : V →ₗ[ZMod (L*L)] V →ₗ[ZMod (L*L)] ZMod (L*L)) (P : V)
    (k a r : ZMod (L*L)) (d q : I → ZMod (L*L)) (x v : U)
    (hp : W P P = (L : ZMod (L*L))*k)
    (hc : ∀ z, W (C z) P = 0) (hm : ∀ i z, W P (M i z) = 0)
    (hs : ∀ i z t, W (C z) (M i t) = W (C t) (M i z))
    (hv : ∀ i, ∃ u, M i v = d i • P + (L : ZMod (L*L)) • u)
    (hr : ∃ u, C v = r • P + (L : ZMod (L*L)) • u)
    (hx : ∃ y, C x = a • P + (L : ZMod (L*L)) • y)
    (st : Tests (L : ZMod (L*L)) C M W x)
    (hq : ∀ i, W (C x) (M i x) = (L : ZMod (L*L))*q i) :
    let red := ZMod.castHom (dvd_mul_of_dvd_left hD L) (ZMod D)
    IsUnit (red a) → IsUnit (red k) → (∃ w : I → ZMod D, ∑ i, w i * red (d i) = 1) →
    IsUnit (red r) ∧ ∃ u : (ZMod D)ˣ, ∀ i, red (q i) = ↑u * red (d i) := by
  intro red ha hk prim
  apply recover (fun i => red (d i)) (fun i => red (q i)) _ _ _ ha hk prim
  obtain ⟨u, hu⟩ := hr
  obtain ⟨y, hy⟩ := hx
  have he : (L : ZMod (L*L))*L = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  intro i
  have h := cancel_to_divisor hD _ (readout _ k C M W P he hp hc hm hs hv hu hy st i (q i) (hq i))
  simpa only [map_add, map_mul, map_pow] using h


/-- Dividing out the common precision gives a family of dual rows. This
identity holds on every column, including lifts of nonlifting directions. -/
theorem dual_lift (red : S →+* R) (e k : S) (cancel : ∀ z, e*z = 0 → red z = 0)
    (M : I → X →ₗ[S] Y) (W : Y →ₗ[S] Y →ₗ[S] S) (P : Y)
    (hp : W P P = e*k) (ho : ∀ i t, W P (M i t) = 0)
    (oh : ∀ i t, W (M i t) P = 0)
    (hs : ∀ i j x y, W (M i x) (M j y) = W (M j x) (M i y))
    (d : I → S) (v : X) (u : I → Y) (hv : ∀ i, M i v = d i • P + e • u i) :
    (∀ i j t, red (W (u i) (M j t)) = red (W (u j) (M i t))) ∧
    (∀ i, red (W (u i) P) = -(red k * red (d i))) := by
  constructor
  · intro i j t
    have h := hs i j v t
    rw [hv, hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        ho, ho, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply cancel
    linear_combination h
  · intro i
    have h := oh i v
    rw [hv, map_add, map_smul, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hp] at h
    apply eq_neg_of_add_eq_zero_left
    rw [← map_mul, ← map_add]
    apply cancel
    linear_combination h

section Dual
variable {U V : Type*} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

/-- Equating rows at just the pairs incident with the anchor gives every
minor on that anchor. The point equations only enter as hypotheses. -/
theorem star_minors (M : I → U →ₗ[R] V) (f : I → V →ₗ[R] R) (j : I)
    (P : V) (d : I → R) (v : U) (hv : ∀ i, M i v = d i • P)
    (star : ∀ i t, f j (M i t) = f i (M j t)) :
    ∀ i, d j * f i P = d i * f j P := by
  intro i
  have h := star i v
  rw [hv, hv, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  exact h.symm

/-- Projection of any row solution onto the anchor belongs to the principal
ideal of the true anchor. The family dual_lift attains a unit multiple. -/
theorem star_divides [Fintype I] (d y : I → R) (j : I)
    (primitive : ∃ w : I → R, ∑ i, w i * d i = 1)
    (minors : ∀ i, d j * y i = d i * y j) : d j ∣ y j := by
  obtain ⟨w,hw⟩ := primitive
  refine ⟨∑ i, w i * y i, ?_⟩
  calc
    y j = (∑ i, w i * d i) * y j := by rw [hw, one_mul]
    _ = d j * ∑ i, w i * y i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← minors, mul_left_comm]

theorem star_readout [Fintype I] (d y : I → R) (j : I)
    (primitive : ∃ w : I → R, ∑ i, w i * d i = 1)
    (minors : ∀ i, d j * y i = d i * y j) (hy : IsUnit (y j)) :
    IsUnit (d j) ∧ ∃ u : Rˣ, ∀ i, y i = ↑u * d i := by
  refine recover d y 1 (-(y j)) (d j) isUnit_one hy.neg primitive (fun i => ?_)
  rw [minors]
  ring

/-- Equations on every pair give a single scalar even at nonunit anchors. -/
theorem simultaneous [Fintype I] (d y : I → R)
    (primitive : ∃ w : I → R, ∑ i, w i * d i = 1)
    (minors : ∀ j i, d j * y i = d i * y j) :
    ∃ a : R, ∀ j, y j = a * d j := by
  obtain ⟨w,hw⟩ := primitive
  refine ⟨∑ i, w i * y i, fun j => ?_⟩
  calc
    y j = (∑ i, w i * d i) * y j := by rw [hw, one_mul]
    _ = (∑ i, w i * y i) * d j := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_assoc, ← minors j i, mul_comm (d j), ← mul_assoc]

end Dual

#print axioms cancel_to_divisor
#print axioms dual_lift
#print axioms star_minors
#print axioms star_divides
#print axioms star_readout
#print axioms simultaneous

#print axioms true_passes
#print axioms divisible
#print axioms lift_invariant
#print axioms readout
#print axioms recover
#print axioms cancel_modulus
#print axioms readout_factor

end Stationary
