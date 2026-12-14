import Mathlib.Data.ZMod.QuotientRing

/-!
# Prime-power reductions and gluing in the scalar ring

The factorization of `L` is used to prove identities. It is not a required
input to the linear system over the composite modulus.
-/

namespace BinaryHecke.CRT

variable {L : ℕ}

abbrev modN (p : L.primeFactors) : ℕ := (p : ℕ) ^ L.factorization (p:ℕ)

abbrev red (p : L.primeFactors) : ZMod L →+* ZMod (modN p) :=
  ZMod.castHom (Nat.ordProj_dvd L (p:ℕ)) (ZMod (modN p))

theorem prime (p : L.primeFactors) : (p:ℕ).Prime :=
  Nat.prime_of_mem_primeFactors p.property

theorem exp_pos (p : L.primeFactors) : 0 < L.factorization (p:ℕ) :=
  (prime p).factorization_pos_of_dvd (Nat.mem_primeFactors.mp p.property).2.2
    (Nat.dvd_of_mem_primeFactors p.property)

abbrev residue (p : L.primeFactors) : ZMod (modN p) →+* ZMod (p:ℕ) :=
  ZMod.castHom (dvd_pow_self (p:ℕ) (exp_pos p).ne') (ZMod (p:ℕ))

theorem unit_iff (p : L.primeFactors) (x : ZMod (modN p)) :
    IsUnit x ↔ residue p x ≠ 0 := by
  let _ : NeZero (modN p) := ⟨pow_ne_zero _ (prime p).ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
  exact ZMod.isUnit_natCast_iff_not_dvd_pow (prime p) (exp_pos p)

theorem red_surjective (p : L.primeFactors) : Function.Surjective (red p) :=
  ZMod.castHom_surjective _

variable [NeZero L]

theorem equiv_apply (x : ZMod L) (p : L.primeFactors) :
    (ZMod.equivPi L (NeZero.ne L) x) p = red p x :=
  RingHom.congr_fun (Subsingleton.elim
    ((Pi.evalRingHom (fun i : L.primeFactors => ZMod (modN i)) p).comp
      (ZMod.equivPi L (NeZero.ne L)).toRingHom) (red p)) x

theorem ext {x y : ZMod L} (h : ∀ p : L.primeFactors, red p x = red p y) : x = y := by
  apply (ZMod.equivPi L (NeZero.ne L)).injective
  funext p
  rw [equiv_apply, equiv_apply, h]

/-- The unique scalar with the prescribed local coordinates. -/
noncomputable def glue (v : ∀ p : L.primeFactors, ZMod (modN p)) : ZMod L :=
  (ZMod.equivPi L (NeZero.ne L)).symm v

@[simp]
theorem red_glue (v : ∀ p : L.primeFactors, ZMod (modN p)) (p : L.primeFactors) :
    red p (glue v) = v p := by
  rw [← equiv_apply, glue, RingEquiv.apply_symm_apply]

theorem unit_of_local {x : ZMod L} (hu : ∀ p : L.primeFactors, IsUnit (red p x)) :
    IsUnit x := by
  choose inv hinv using fun p => isUnit_iff_exists_inv.mp (hu p)
  refine IsUnit.of_mul_eq_one (glue inv) (ext fun p => ?_)
  rw [map_mul, red_glue, hinv, map_one]

theorem glue_unit (v : ∀ p : L.primeFactors, ZMod (modN p))
    (h : ∀ p, IsUnit (v p)) : IsUnit (glue v) :=
  unit_of_local fun p => by rw [red_glue]; exact h p

/-- Nonvanishing at the residue fields is sufficient, including when a
prime occurs to higher multiplicity. -/
theorem glue_unit_of_residue (v : ∀ p : L.primeFactors, ZMod (modN p))
    (h : ∀ p, residue p (v p) ≠ 0) : IsUnit (glue v) :=
  glue_unit v fun p => (unit_iff p _).mpr (h p)

/-- If a vector has the same local proportionality law at every prime,
the local units combine into one global unit. -/
theorem glue_proportional {ι : Type*} (x y : ι → ZMod L)
    (h : ∀ p : L.primeFactors, ∃ v : ZMod (modN p), residue p v ≠ 0 ∧
      ∀ i, red p (x i) = v * red p (y i)) :
    ∃ v : ZMod L, IsUnit v ∧ ∀ i, x i = v * y i := by
  choose v hv he using h
  refine ⟨glue v, glue_unit_of_residue v hv, fun i => ext fun p => ?_⟩
  rw [map_mul, red_glue, he]

end BinaryHecke.CRT
