import BinaryHecke.GaloisArithmetic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# The integral dihedral representation

The character value u need only be an N-th root of unity. The
representation sends a rotation to a diagonal matrix and a reflection
to an exchange of the two axes. These formulas commute with arbitrary
coefficient maps, including maps to nonreduced quotient rings.
-/

namespace BinaryHecke.Dihedral

open Cocycle DihedralGroup

variable {N : ℕ} [NeZero N] {R S : Type*} [CommRing R] [CommRing S]

section Character

variable {u : Rˣ}

/-- The cyclic character on the translations. -/
def character (u : Rˣ) (i : ZMod N) : Rˣ := u ^ i.val

omit [NeZero N] in
private theorem period (hu : u^N = 1) (n : ℕ) : u ^ (n % N) = u ^ n := by
  calc
    _ = u ^ (n % N + N * (n / N)) := by rw [pow_add, pow_mul, hu, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

omit [NeZero N] in
theorem character_nat (hu : u^N = 1) (n : ℕ) :
    character u (n : ZMod N) = u^n := by
  rw [character, ZMod.val_natCast, period hu]

omit [NeZero N] in
theorem character_zero (u : Rˣ) : character u (0 : ZMod N) = 1 := by
  rw [character, ZMod.val_zero, pow_zero]

theorem character_add (hu : u^N = 1) (i j : ZMod N) :
    character u (i+j) = character u i * character u j := by
  rw [character, ZMod.val_add, period hu, pow_add, character, character]

theorem character_sub (hu : u^N = 1) (i j : ZMod N) :
    character u (j-i) = (character u i)⁻¹ * character u j := by
  rw [← inv_mul_eq_iff_eq_mul, inv_inv, ← character_add hu, add_sub_cancel]

end Character

theorem diag_one : diag (1 : Rˣ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem diag_mul (x y : Rˣ) : diag (x*y) = diag x * diag y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem diag_swap (x : Rˣ) : diag x * swap R = swap R * diag x⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, swap, Matrix.mul_apply, Fin.sum_univ_two]

def value (u : Rˣ) : DihedralGroup N → M R
  | r i => diag (character u i)
  | sr i => swap R * diag (character u i)

omit [NeZero N] in
theorem value_one (u : Rˣ) : value u (1 : DihedralGroup N) = 1 := by
  rw [one_def, value, character_zero, diag_one]

theorem value_mul {u : Rˣ} (hu : u^N = 1) (g h : DihedralGroup N) :
    value u (g*h) = value u g * value u h := by
  rcases g with i | i <;> rcases h with j | j
  · rw [r_mul_r, value, value, value, character_add hu, diag_mul]
  · rw [r_mul_sr, value, value, value, character_sub hu, diag_mul, ← mul_assoc,
      ← diag_swap, mul_assoc]
  · rw [sr_mul_r, value, value, value, character_add hu, diag_mul, mul_assoc]
  · rw [sr_mul_sr, value, value, value, character_sub hu, diag_mul,
      ← mul_assoc, mul_assoc (swap R), diag_swap, ← mul_assoc, swap_sq, one_mul]

/-- The representation defined over any coefficient ring. -/
def repr (u : Rˣ) (hu : u^N = 1) : DihedralGroup N →* (M R)ˣ :=
  MonoidHom.toHomUnits
    { toFun := value u
      map_one' := value_one u
      map_mul' := value_mul hu }

variable {u : Rˣ} (hu : u^N = 1)

theorem repr_val (g : DihedralGroup N) : (repr u hu g).val = value u g := rfl

theorem rotation (n : ℕ) : (repr u hu (r n)).val = diag (u^n) := by
  rw [repr_val, value, character_nat hu]

theorem generator : (repr u hu (r 1)).val = diag u := by
  simpa only [Nat.cast_one, pow_one] using rotation hu 1

theorem frobenius : (repr u hu (r 2)).val = diag (u^2) := by
  simpa only [Nat.cast_ofNat] using rotation hu 2

theorem exchange : (repr u hu (sr 0)).val = swap R := by
  rw [repr_val, value, character_zero, diag_one, mul_one]

theorem trace_rotation (n : ℕ) :
    (repr u hu (r n)).val.trace = u.val^n + (u⁻¹).val^n := by
  rw [rotation hu, Matrix.trace_fin_two]
  simp [diag]

theorem trace_inverse_rotation (n : ℕ) :
    (repr u hu (r (-(n : ZMod N)))).val.trace = u.val^n + (u⁻¹).val^n := by
  have he : character u (-(n : ZMod N)) = (u^n)⁻¹ := by
    rw [← zero_sub (n : ZMod N), character_sub hu, character_zero, mul_one, character_nat hu]
  rw [repr_val, value, he, Matrix.trace_fin_two, add_comm]
  simp [diag]

theorem trace_reflection (i : ZMod N) : (repr u hu (sr i)).val.trace = 0 := by
  rw [repr_val, value, Matrix.trace_fin_two]
  simp [swap, diag, Matrix.mul_apply, Fin.sum_univ_two]

theorem det_rotation (i : ZMod N) : (repr u hu (r i)).val.det = 1 := by
  rw [repr_val, value, Matrix.det_fin_two]
  simp [diag]

theorem det_reflection (i : ZMod N) : (repr u hu (sr i)).val.det = -1 := by
  rw [repr_val, value, Matrix.det_mul, ← show (repr u hu (r i)).val =
    diag (character u i) from rfl, det_rotation, mul_one, Matrix.det_fin_two]
  simp [swap]

theorem map_diag (φ : R →+* S) (x : Rˣ) :
    (diag x).map φ = diag (Units.map φ.toMonoidHom x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

theorem map_swap (φ : R →+* S) : (swap R).map φ = swap S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap]

/-- Specialization to the residue field or to a prime-power quotient. -/
theorem map_repr (φ : R →+* S) {v : Sˣ} (hv : v^N = 1) (he : φ u.val = v.val)
    (g : DihedralGroup N) : (repr u hu g).val.map φ = (repr v hv g).val := by
  have he' : Units.map φ.toMonoidHom u = v := Units.ext he
  cases g with
  | r i => rw [repr_val, repr_val, value, value, map_diag, character, map_pow, he', character]
  | sr i => rw [repr_val, repr_val, value, value, Matrix.map_mul, map_diag,
      map_swap, character, map_pow, he', character]

/-- Distinct diagonal entries are separated integrally whenever q−1
is a unit and u²=q. -/
theorem separated (h : IsUnit (u.val^2 - 1)) : IsUnit (u.val - (u⁻¹).val) := by
  apply isUnit_of_mul_isUnit_left (y := u.val)
  rw [sub_mul, Units.inv_mul, ← sq]
  exact h

section Quotient

variable {G : Type*} [Group G] {π : G →* DihedralGroup N}

/-- Representation of the original group through the quotient. -/
def inflate (π : G →* DihedralGroup N) (u : Rˣ) (hu : u^N = 1) : G →* (M R)ˣ :=
  (repr u hu).comp π

theorem trivial {g : G} (h : π g = 1) : inflate π u hu g = 1 := by
  rw [inflate, MonoidHom.comp_apply, h, map_one]

theorem translation {g : G} (h : π g = r 1) : (inflate π u hu g).val = diag u := by
  rw [inflate, MonoidHom.comp_apply, h, generator]

theorem transposition {g : G} (h : π g = sr 0) : (inflate π u hu g).val = swap R := by
  rw [inflate, MonoidHom.comp_apply, h, exchange]

theorem frob {g : G} (h : π g = r 2) : (inflate π u hu g).val = diag (u^2) := by
  rw [inflate, MonoidHom.comp_apply, h, frobenius]

theorem specialize (π : G →* DihedralGroup N) (φ : R →+* S) {v : Sˣ}
    (hv : v^N = 1) (he : φ u.val = v.val) (g : G) :
    (inflate π u hu g).val.map φ = (inflate π v hv g).val :=
  map_repr hu φ hv he (π g)

open GaloisBound

variable [TopologicalSpace G] {J K : Type*} [AddCommGroup J] [Fintype J] [Field K]
  {f s z : G} {degree : G → K} {rep : ℤ × J → G} {q : ℕ}

/-- Group-theoretic specialization of the Galois bound. The arithmetic
Frobenius at the marked point is rotation by two. -/
theorem artin_hyp {v : Kˣ} (hv : v^N = 1) (H : Artin π z degree rep)
    (h2 : (2 : K) ≠ 0) (hj : (Fintype.card J : K) ≠ 0)
    (hπ : Function.Surjective π) (hN : ((2*N : ℕ) : K) ≠ 0)
    (hf : π f = r 2) (hs : π s = sr 0) (hq : v.val^2 = (q : K))
    (h4 : (q : K)^4 ≠ 1)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2)) :
    Hyp π (inflate π v hv) (v^2) f s z degree := by
  have hq' : (v^2).val = (q : K) := by rw [Units.val_pow_eq_pow_val, hq]
  exact H.hyp h2 hj hπ (by rw [DihedralGroup.card]; exact hN) (fun _ => trivial hv)
    (frob hv hf) (transposition hv hs) (by rw [hq']; exact h4) hq' hwild

end Quotient

end BinaryHecke.Dihedral
