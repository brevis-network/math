import BinaryKummer.Presentation
import BinaryLog.PrimePower
import Mathlib.Tactic.Ring

/-!
# Primitive Hermite sample logarithms

This argument uses only the joint order of the sampled field elements.
A common unit scale is absorbed into the choice of a power base. A
linear readout of a scalar table can only increase its annihilator, so
primitive sample logarithms certify the upstream scalar coordinates.
-/

namespace BinaryHermite.Primitive

open BinaryLog BinaryKummer

variable {I J K : Type*} {S L : ℕ}

/-- Change a common logarithm scale without changing the exact period. -/
theorem unit_rescale [CommMonoid K] [NeZero L] (γ : K) (hγ : orderOf γ = L)
    (t : ZMod L) (ht : IsUnit t) :
    ∃ g : K, orderOf g = L ∧ ∀ a : ZMod L, g^(t*a).val = γ^a.val := by
  obtain ⟨u, hu⟩ := ht.exists_left_inv
  have hc : u.val.Coprime L := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact IsUnit.of_mul_eq_one t hu
  have hζ : IsPrimitiveRoot γ L := IsPrimitiveRoot.iff_orderOf.mpr hγ
  refine ⟨γ^u.val, IsPrimitiveRoot.iff_orderOf.mp (hζ.pow_of_coprime u.val hc), fun a => ?_⟩
  rw [← pow_mul]
  apply pow_eq_pow_of_modEq _ hζ.pow_eq_one
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, ← mul_assoc, hu, one_mul]

section Powers

variable [Field K] {A : I → K} {g : K} {t : I → ZMod L}

/-- A common solution of the projected power equations has trivial
annihilator if the unprojected bases have joint order `S*L`. -/
theorem power_primitive (hM : 0 < S*L) (hf : PrimePower.Faithful A (S*L))
    (hg : g^L = 1) (he : ∀ i, g^(t i).val = (A i)^S) : Presentation.Primitive t := by
  let _ : NeZero L := ⟨(Nat.pos_of_mul_pos_left hM).ne'⟩
  have hf' := PrimePower.faithful_project A hM (dvd_mul_left L S) hf
  rw [Nat.mul_div_cancel _ (NeZero.pos L)] at hf'
  intro r hr
  apply hf' r
  intro i
  have hdiv : L ∣ (t i).val * r := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact hr i
  obtain ⟨k, hk⟩ := hdiv
  change ((A i)^S)^r = 1
  rw [← he i, ← pow_mul, hk, pow_mul, hg, one_pow]

/-- Relative sample logs are power coordinates for another generator. -/
theorem relative_powers [NeZero L] (γ : K) (hγ : orderOf γ = L)
    {l : I → ZMod L} (hl : ∀ i, γ^(l i).val = (A i)^S)
    (ht : ∃ a : ZMod L, IsUnit a ∧ ∀ i, t i = a * l i) :
    ∃ g : K, orderOf g = L ∧ ∀ i, g^(t i).val = (A i)^S := by
  obtain ⟨a, ha, he⟩ := ht
  obtain ⟨u, hu, hu'⟩ := unit_rescale γ hγ a ha
  exact ⟨u, hu, fun i => by rw [he, hu', hl]⟩

theorem of_relative (hM : 0 < S*L) (hf : PrimePower.Faithful A (S*L))
    (γ : K) (hγ : orderOf γ = L) {l : I → ZMod L} (hl : ∀ i, γ^(l i).val = (A i)^S)
    (ht : ∃ a : ZMod L, IsUnit a ∧ ∀ i, t i = a * l i) : Presentation.Primitive t := by
  let _ : NeZero L := ⟨(Nat.pos_of_mul_pos_left hM).ne'⟩
  obtain ⟨u, hu, he⟩ := relative_powers γ hγ hl ht
  exact power_primitive hM hf (show u^L = 1 from hu ▸ pow_orderOf_eq_one u) he

end Powers

/-- No injectivity of the readout is necessary. -/
theorem input_of_primitive (P : (J → ZMod L) →ₗ[ZMod L] (I → ZMod L))
    {d : J → ZMod L} (hp : Presentation.Primitive (P d)) :
    Presentation.Primitive d := by
  intro r hr
  have hz : (r : ZMod L) • d = 0 := funext fun i => (mul_comm _ _).trans (hr i)
  have h : (r : ZMod L) • P d = 0 := by rw [← map_smul, hz, map_zero]
  exact hp r fun i => (mul_comm _ _).trans (congrFun h i)

/-- A sample uses two coordinates and the common origin, with
multiplicities if two indices coincide. -/
def triple (left right : I → J) (origin : J) :
    (J → ZMod L) →ₗ[ZMod L] (I → ZMod L) where
  toFun d i := d (left i) + d (right i) - 2 * d origin
  map_add' := by
    intro a b
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro a b
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

theorem triple_primitive (left right : I → J) (origin : J) {d : J → ZMod L}
    (h : Presentation.Primitive (fun i => d (left i) + d (right i) - 2 * d origin)) :
    Presentation.Primitive d :=
  input_of_primitive (triple left right origin) h

/-- The primal and dual vectors needed by the projected linear solver
can be connected without factoring the modulus. -/
theorem input_certificate [NeZero L] [Fintype J]
    (P : (J → ZMod L) →ₗ[ZMod L] (I → ZMod L)) {d : J → ZMod L}
    (hp : Presentation.Primitive (P d)) :
    ∃ w : J → ZMod L, w ⬝ᵥ d = 1 :=
  (Presentation.primitive_iff_surjective d).mp (input_of_primitive P hp) 1

end BinaryHermite.Primitive
