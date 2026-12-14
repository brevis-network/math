import BinaryHecke.GaloisParameters

/-!
# Explicit unnormalized eigenvalues at the bounded good places

For even degree the indicated translation is known up to sign. The
negative exponent is evaluated using the known period of the scalar.
The calculation uses only natural powers and ring operations. It agrees
with the integral dihedral trace at every retained prime power.
-/

namespace BinaryHecke.Spherical

open Parameters Dihedral DihedralGroup
open scoped BinaryHecke.LocalParameters

/-- The index `j` comes from the translation in a labeled geometric fiber.
It is irrelevant at odd degree. The positive integer `s^4` is the square
root of the cardinality of the ground field. -/
def oldVal (s N b j : ℕ) (A : Type*) [CommRing A] : A :=
  if b % 2 = 0 then ((s:A)^4)^b * (((s:A)^4)^j + ((s:A)^4)^(N - j % N)) else 0

variable {A B : Type*} [CommRing A] [CommRing B]
  {s N b j n a q C : ℕ}

/-- All entries can be computed before choosing a prime-power factor. -/
theorem map_oldVal (π : A →+* B) (s N b j : ℕ) :
    π (oldVal s N b j A) = oldVal s N b j B := by
  unfold oldVal
  split <;> simp only [map_mul, map_add, map_pow, map_natCast, map_zero]

variable [NeZero N]

theorem inverse_power {u : Aˣ} (hu : u ^ N = 1) (j : ℕ) :
    u.val^(N - j % N) = (u⁻¹).val^j := by
  have h : u ^ (j % N) = u ^ j := by
    rw [← ZMod.val_natCast N j]
    exact character_nat hu j
  have he : u ^ (N - j % N) = (u^j)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← h, ← pow_add, Nat.sub_add_cancel (Nat.mod_lt j (NeZero.pos N)).le, hu]
  rw [← Units.val_pow_eq_pow_val, he, ← inv_pow, Units.val_pow_eq_pow_val]

theorem even {u : Aˣ} (hu : u ^ N = 1) (hs : u.val = (s:A)^4)
    (hb : b % 2 = 0) (j : ℕ) :
    oldVal s N b j A = ((s:A)^4)^b * (u.val^j + (u⁻¹).val^j) := by
  rw [oldVal, if_pos hb, ← hs, inverse_power hu]

theorem degree_two (g : Good n a s q N C) {u : Aˣ} (hu : u^N = 1)
    (hs : u.val = (s:A)^4) (j : ℕ) :
    oldVal s N 2 (2*j) A = eigen (q:A) u j := by
  rw [even hu hs (by decide), ← hs, g.root_square_at hs]
  rfl

variable {p e : ℕ} [Fact p.Prime] (χ : PadicCharacter p e N s)
  {G : Type*} [Group G] {π : G →* DihedralGroup N} {g : G}

/-- Either orientation of the even-degree translation gives the same
answer. The reflection at odd degree has zero trace. -/
theorem local_value (h :
    if b % 2 = 0 then π g = r (j : ZMod N) ∨ π g = r (-(j : ZMod N))
    else ∃ z, π g = sr z) :
    oldVal s N b j (ZMod (p^e)) =
      algebraMap ℤ_[p] (ZMod (p^e))
        (((s:ℤ_[p])^4)^b * (χ.integral π g).val.trace) := by
  rw [PadicCharacter.integral, inflate, MonoidHom.comp_apply, map_mul, map_pow,
    map_pow, map_natCast]
  by_cases hb : b % 2 = 0
  · rw [if_pos hb] at h
    rw [even (χ.scalar_period (ZMod (p^e))) χ.power_val hb]
    rcases h with hx|hx
    · rw [hx, trace_rotation, map_add, map_pow, map_pow]
      rfl
    · rw [hx, trace_inverse_rotation, map_add, map_pow, map_pow]
      rfl
  · rw [if_neg hb] at h
    obtain ⟨z,hz⟩ := h
    rw [oldVal,if_neg hb,hz,trace_reflection,map_zero,mul_zero]

include χ in
/-- The degree-two auxiliary rows have a unit difference. -/
theorem unit_difference (h : Good n a s q N C) (hd : p^e ∣ remaining n q C) :
    IsUnit (oldVal s N 2 (2*2) (ZMod (p^e)) - oldVal s N 2 (2*3) (ZMod (p^e))) := by
  have hval := degree_two h (χ.scalar_period (ZMod (p^e))) χ.power_val
  rw [hval,hval]
  exact h.kill_unit_mod (ZMod.castHom hd (ZMod (p^e))) χ.power_val

/-- One identity at every listed place, in the same convention as the
trace lift for the integral old character. -/
theorem specialize {I T : Type*} [CommRing T] [Algebra ℤ_[p] T]
    (aug : T →ₐ[ℤ_[p]] ℤ_[p]) (v : I → T) (points : I → G) (d shift : I → ℕ)
    (hold : ∀ i, aug (v i) = (((s:ℤ_[p])^4)^(d i)) * (χ.integral π (points i)).val.trace)
    (hshape : ∀ i, if d i % 2 = 0 then
        π (points i) = r (shift i : ZMod N) ∨ π (points i) = r (-(shift i : ZMod N))
      else ∃ z, π (points i) = sr z)
    (i : I) :
    oldVal s N (d i) (shift i) (ZMod (p^e)) =
      algebraMap ℤ_[p] (ZMod (p^e)) (aug (v i)) := by
  rw [hold]
  exact local_value χ (hshape i)

end BinaryHecke.Spherical
