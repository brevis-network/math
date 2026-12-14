import BinaryHecke.ExactScalar
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Ring.GeomSum

/-!
# Automorphism denominators

At a rational point, restriction to the completed local bundle embeds
its automorphism group into the invertible matrices over the local
ring. A finite subgroup in the kernel of reduction to the fiber is a
2-group. The proof uses a finite geometric sum, so no topology on
the local ring is needed. The image has cardinality at most q⁴ in
rank two. This makes the reciprocal automorphism weights integral
at every retained prime, independently of the instability of the bundle.
-/

namespace BinaryHecke.Stabilizer

variable {B k G R : Type*} [CommRing B] [IsLocalRing B] [Field k] [CharP k 2]
  [Group G] [CommRing R] {J : Type*} [Fintype J] [DecidableEq J]

/-- A matrix in the first congruence subgroup whose odd power is the
identity must itself be the identity. -/
theorem odd_trivial (φ : B →+* k) (hφ : Function.Surjective φ)
    (M : Matrix J J B) (hr : φ.mapMatrix M = 1) {m : ℕ} (hm : Odd m)
    (hp : M ^ m = 1) : M = 1 := by
  let S := ∑ i ∈ Finset.range m, M ^ i
  have hs : φ.mapMatrix S = 1 := by
    simp only [S,map_sum,map_pow,hr,one_pow,Finset.sum_const,Finset.card_range]
    obtain ⟨r,rfl⟩ := hm
    rw [add_nsmul,mul_nsmul,two_nsmul,one_nsmul]
    have hz (x : Matrix J J k) : x + x = 0 := by
      ext i j
      rw [Matrix.add_apply,CharTwo.add_self_eq_zero,Matrix.zero_apply]
    rw [hz,smul_zero,zero_add]
  have hu : IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det]
    let _ : Algebra B k := φ.toAlgebra
    apply Old.unit_of_reduction (R:=B) (A:=k) hφ
    change IsUnit (φ S.det)
    rw [RingHom.map_det,hs,Matrix.det_one]
    exact isUnit_one
  apply sub_eq_zero.mp
  apply hu.mul_right_eq_zero.mp
  unfold S
  rw [geom_sum_mul,hp,sub_self]

omit [IsLocalRing B] [CharP k 2] in
/-- The action on the fiber, viewed as a representation in the
invertible matrices over the residue field. -/
def reduction (φ : B →+* k) (ι : G →* Matrix J J B) : G →* (Matrix J J k)ˣ :=
  (φ.mapMatrix.toMonoidHom.comp ι).toHomUnits

omit [IsLocalRing B] [CharP k 2] in
@[simp] theorem reduction_val (φ : B →+* k) (ι : G →* Matrix J J B) (g : G) :
    (reduction φ ι g).val = φ.mapMatrix (ι g) := rfl

variable [Finite G]

/-- The kernel of a faithful local representation after reduction to
the fiber is a 2-group. -/
theorem kernel_two (φ : B →+* k) (hφ : Function.Surjective φ)
    (ι : G →* Matrix J J B) (hi : Function.Injective ι) :
    IsPGroup 2 (reduction φ ι).ker := by
  obtain ⟨a,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd
    (Nat.card_pos (α:=(reduction φ ι).ker)).ne'
  rw [isPGroup_iff_pow_pow_eq_one]
  intro g
  have hg : φ.mapMatrix (ι g.val) = 1 := by
    rw [← reduction_val,MonoidHom.mem_ker.mp g.property,Units.val_one]
  refine ⟨a,Subtype.ext (hi ?_)⟩
  change ι (g.val ^ 2 ^ a) = ι 1
  rw [map_pow,map_one]
  apply odd_trivial φ hφ _ (by rw [map_pow,hg,one_pow]) hm
  have hpow : g ^ (2 ^ a * m) = 1 := by rw [← he]; exact pow_card_eq_one'
  have hpow' : g.val ^ (2 ^ a * m) = 1 := congrArg Subtype.val hpow
  rw [← pow_mul,← map_pow,hpow',map_one]

variable [Fintype k]

/-- The order is a power of two times a divisor of the order of the
general linear group. -/
theorem order_decomposition (φ : B →+* k) (hφ : Function.Surjective φ)
    (ι : G →* Matrix J J B) (hi : Function.Injective ι) :
    ∃ a r : ℕ, Nat.card G = 2 ^ a * r ∧ 0 < r ∧ r ∣ Nat.card (Matrix J J k)ˣ := by
  obtain ⟨a,ha⟩ := IsPGroup.iff_card.mp (kernel_two φ hφ ι hi)
  refine ⟨a,Nat.card (reduction φ ι).range,?_,Nat.card_pos,
    (reduction φ ι).range.card_subgroup_dvd_card⟩
  rw [← (reduction φ ι).ker.card_mul_index,ha,Subgroup.index_ker]

omit [CharP k 2] in
theorem order_bound (k : Type*) [Field k] [Fintype k] :
    Nat.card (Matrix (Fin 2) (Fin 2) k)ˣ ≤ Fintype.card k ^ 4 := by
  apply (Nat.card_le_card_of_injective Units.val Units.val_injective).trans
  rw [Nat.card_congr Matrix.of.symm,Nat.card_fun,Nat.card_fun,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card (α:=Fin 2),Fintype.card_fin,← pow_mul]

/-- Any group acting faithfully on the local rank-two bundle has unit
order when the small positive integers are invertible. -/
theorem order_unit (φ : B →+* k) (hφ : Function.Surjective φ)
    (ι : G →* Matrix (Fin 2) (Fin 2) B) (hi : Function.Injective ι)
    (h₂ : IsUnit (2:R))
    (hu : ∀ r : ℕ, 0 < r → r ≤ Fintype.card k ^ 4 → IsUnit (r:R)) :
    IsUnit (Nat.card G:R) := by
  obtain ⟨a,r,he,hr,hd⟩ := order_decomposition φ hφ ι hi
  have hr' := (Nat.le_of_dvd Nat.card_pos hd).trans (order_bound k)
  rw [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_two]
  exact (h₂.pow a).mul (hu r hr hr')

/-- The signed reciprocal weight exists uniquely and is a unit. -/
theorem signed_weight {n : ℕ} (hn : IsUnit (n:R)) {ε : R} (hε : IsUnit ε) :
    ∃! w : R, IsUnit w ∧ (n:R) * w = ε := by
  obtain ⟨u,hu⟩ := hn
  rw [← hu]
  refine ⟨↑u⁻¹ * ε, ⟨u⁻¹.isUnit.mul hε,?_⟩,?_⟩
  · rw [← mul_assoc,Units.mul_inv,one_mul]
  · intro w hw
    apply u.isUnit.mul_left_cancel
    rw [hw.2,← mul_assoc,Units.mul_inv,one_mul]

end BinaryHecke.Stabilizer

namespace BinaryHecke.Parameters.Good

variable {B k G : Type*} [CommRing B] [IsLocalRing B] [Field k]
  [Fintype k] [CharP k 2] [Group G] [Finite G]
  {n a s q N C p : ℕ} (h : Good n a s q N C)
include h

/-- The denominator is invertible in the composite coefficient ring. -/
theorem stabilizer_unit (hk : Fintype.card k = q)
    (φ : B →+* k) (hφ : Function.Surjective φ)
    (ι : G →* Matrix (Fin 2) (Fin 2) B) (hi : Function.Injective ι) :
    IsUnit (Nat.card G : ZMod (remaining n q C)) := by
  apply Stabilizer.order_unit φ hφ ι hi
  · have ht : 2 ≤ q^C := (show 2 ≤ q by have := h.q_large; omega).trans h.q_le
    simpa only [Nat.cast_ofNat] using h.small_unit (by decide : 0 < 2) ht
  · intro r hr hr'
    rw [hk] at hr'
    exact h.small_unit hr (hr'.trans (Nat.pow_le_pow_right h.q_pos (by have := h.c_min; omega)))

/-- The same denominator is a unit over the full p-adic integer ring. -/
theorem padic_stabilizer_unit [Fact p.Prime] (hp : p ∣ remaining n q C)
    (hk : Fintype.card k = q) (φ : B →+* k) (hφ : Function.Surjective φ)
    (ι : G →* Matrix (Fin 2) (Fin 2) B) (hi : Function.Injective ι) :
    IsUnit (Nat.card G : ℤ_[p]) := by
  apply Stabilizer.order_unit φ hφ ι hi (h.padic_two hp)
  intro r hr hr'
  rw [hk] at hr'
  exact h.padic_unit hr (hr'.trans (Nat.pow_le_pow_right h.q_pos (by have := h.c_min; omega))) hp

end BinaryHecke.Parameters.Good
