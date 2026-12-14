import BinaryHecke.Dihedral
import BinaryHecke.LocalParameters

/-!
# Dihedral Galois data at each retained prime power

The same integral character gives the old prime-to-level eigenvalues,
the residual representation and the representation at the full local
precision. The small-order estimates supply the nonresonance hypotheses,
the invertibility of the deck group order and the Jacobian test.
-/

noncomputable section

namespace BinaryHecke.Dihedral

open Parameters GaloisBound Cocycle DihedralGroup
open scoped BinaryHecke.LocalParameters

variable {p e n a s q N C : ℕ} [Fact p.Prime]

/-- A root with prescribed reduction at the full local precision. -/
structure PadicCharacter (p e N s : ℕ) [Fact p.Prime] where
  u : ℤ_[p]ˣ
  period : u^N = 1
  reduction : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4

namespace PadicCharacter

def lift (h : Good n a s q N C) (he : 0 < e) (hd : p^e ∣ remaining n q C) :
    PadicCharacter p e N s :=
  let w := (h.padic_root he hd).exists
  ⟨w.choose, w.choose_spec.1, w.choose_spec.2⟩

variable (χ : PadicCharacter p e N s)

theorem unique (h : Good n a s q N C) (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (ψ : PadicCharacter p e N s) : χ.u = ψ.u :=
  (h.padic_root he hd).unique ⟨χ.period, χ.reduction⟩ ⟨ψ.period, ψ.reduction⟩

def scalar (R : Type*) [CommRing R] [Algebra ℤ_[p] R] : Rˣ :=
  Units.map (algebraMap ℤ_[p] R).toMonoidHom χ.u

theorem scalar_val (R : Type*) [CommRing R] [Algebra ℤ_[p] R] :
    (χ.scalar R).val = algebraMap ℤ_[p] R χ.u.val := rfl

theorem scalar_period (R : Type*) [CommRing R] [Algebra ℤ_[p] R] :
    (χ.scalar R)^N = 1 := by
  rw [scalar, ← map_pow, χ.period, map_one]

theorem power_val : (χ.scalar (ZMod (p^e))).val = (s : ZMod (p^e))^4 :=
  χ.reduction

theorem residue_val (he : 0 < e) :
    (χ.scalar (ZMod p)).val = (s : ZMod p)^4 := by
  rw [scalar_val, ← (LocalParameters.red p he).commutes, ← scalar_val, power_val,
    map_pow, map_natCast]

theorem power_square (h : Good n a s q N C) :
    (χ.scalar (ZMod (p^e))).val^2 = (q : ZMod (p^e)) := h.root_square_at χ.power_val

theorem residue_square (h : Good n a s q N C) (he : 0 < e) :
    (χ.scalar (ZMod p)).val^2 = (q : ZMod p) := h.root_square_at (χ.residue_val he)

theorem separated_integral (h : Good n a s q N C) (he : 0 < e)
    (hd : p^e ∣ remaining n q C) : IsUnit (χ.u.val - (χ.u⁻¹).val) := by
  apply separated
  apply isUnit_of_map_unit (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  rw [map_sub, map_pow, map_one]
  change IsUnit ((χ.scalar (ZMod p)).val^2 - 1)
  rw [χ.residue_square h he]
  have hp := (dvd_pow_self p he.ne').trans hd
  simpa only [pow_one] using h.q_power_unit_at (ZMod.castHom hp (ZMod p))
    (show 0 < 1 by decide) (by have := h.c_min; omega)

theorem separated_at (h : Good n a s q N C) (he : 0 < e)
    (hd : p^e ∣ remaining n q C) (R : Type*) [CommRing R] [Algebra ℤ_[p] R] :
    IsUnit ((χ.scalar R).val - ((χ.scalar R)⁻¹).val) := by
  have hu := (χ.separated_integral h he hd).map (algebraMap ℤ_[p] R)
  rw [map_sub] at hu
  exact hu

variable [NeZero N] {G : Type*} [Group G]

/-- The integral representation before reduction. -/
def integral (π : G →* DihedralGroup N) : G →* (M ℤ_[p])ˣ := inflate π χ.u χ.period

/-- The same representation over any coefficient algebra. -/
def over (π : G →* DihedralGroup N) (R : Type*) [CommRing R] [Algebra ℤ_[p] R] :
    G →* (M R)ˣ := inflate π (χ.scalar R) (χ.scalar_period R)

theorem over_val (π : G →* DihedralGroup N)
    (R : Type*) [CommRing R] [Algebra ℤ_[p] R] (g : G) :
    (χ.integral π g).val.map (algebraMap ℤ_[p] R) = (χ.over π R g).val :=
  specialize χ.period π _ _ (χ.scalar_val R).symm g

theorem reduce_val (π : G →* DihedralGroup N) (he : 0 < e) (g : G) :
    (χ.over π (ZMod (p^e)) g).val.map (LocalParameters.red p he) =
      (χ.over π (ZMod p) g).val := by
  apply specialize (χ.scalar_period _) π (LocalParameters.red p he).toRingHom
    (χ.scalar_period _)
  exact (LocalParameters.red p he).commutes _

variable {π : G →* DihedralGroup N}

/-- Both orientations of a degree-two orbit give the same eigenvalue. -/
theorem degree_two {g : G} (j : ℕ)
    (hg : π g = r (2*j : ℕ) ∨ π g = r (-((2*j : ℕ) : ZMod N))) :
    (q : ℤ_[p]) * (χ.integral π g).val.trace = eigen (q : ℤ_[p]) χ.u j := by
  rw [integral, inflate, MonoidHom.comp_apply]
  rcases hg with h | h
  · rw [h, trace_rotation, eigen]
  · rw [h, trace_inverse_rotation, eigen]

/-- A rational point with deck image the simple reflection gives an
exchange matrix at the full precision. -/
theorem exchange_at {g : G} (hg : π g = sr 0)
    (R : Type*) [CommRing R] [Algebra ℤ_[p] R] :
    (χ.over π R g).val = swap R := transposition _ hg

theorem diagonal_at {g : G} (hg : π g = r 1)
    (R : Type*) [CommRing R] [Algebra ℤ_[p] R] :
    (χ.over π R g).val = diag (χ.scalar R) := translation _ hg

variable [TopologicalSpace G] {J : Type*} [AddCommGroup J] [Fintype J]
  {f s₀ z : G} {degree : G → ZMod p} {rep : ℤ × J → G}

/-- At each retained prime the geometric data imply the Galois
hypotheses. Only the Hasse upper bound for the size of J is needed. -/
theorem residual_hyp (h : Good n a s q N C) (he : 0 < e)
    (hd : p^e ∣ remaining n q C)
    (H : Artin π z degree rep) (hj : Fintype.card J ≤ (q+1)^2)
    (hπ : Function.Surjective π) (hf : π f = r 2) (hs : π s₀ = sr 0)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2)) :
    Hyp π (χ.over π (ZMod p)) ((χ.scalar (ZMod p))^2) f s₀ z degree := by
  let φ := ZMod.castHom ((dvd_pow_self p he.ne').trans hd) (ZMod p)
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using
      (h.small_unit_at φ (show 0 < 2 by decide) (by have := h.q_large; have := h.q_le; omega)).ne_zero
  have hJ := (h.small_unit_at φ (Fintype.card_pos (α := J))
    (hj.trans h.quadratic_card_bound)).ne_zero
  have hN := (h.small_unit_at φ (Nat.mul_pos (show 0 < 2 by decide) h.N_pos)
    h.double_N_bound).ne_zero
  have h4 : (q : ZMod p)^4 ≠ 1 :=
    sub_ne_zero.mp (h.q_power_unit_at φ (show 0 < 4 by decide) (by have := h.c_min; omega)).ne_zero
  exact artin_hyp (χ.scalar_period _) H h2 hJ hπ hN hf hs (χ.residue_square h he) h4 hwild

end PadicCharacter

end BinaryHecke.Dihedral
