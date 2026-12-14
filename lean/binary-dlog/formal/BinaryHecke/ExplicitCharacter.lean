import BinaryHecke.Dihedral
import Mathlib.Tactic.Group

/-!
# The character of a cyclic family of explicit radicals

Write Pⱼ = P+jQ. For a variable point W use the normalized rational
function

    Fⱼ(W) = (x(W-Pⱼ₊₁)+x(Q))/(x(Pⱼ₊₁)+x(Q)).

Its orders along the positive orbit are +1, -2, +1 at three consecutive
points. All its orders on the negative orbit are zero. The local action
on a chosen root of each Fⱼ and the permutation by the constants are the
input. The resulting additive character on the quadratic-constant cover
is constructed explicitly. It is independent of the choice of roots.
-/

namespace BinaryHecke.Explicit

open Dihedral DihedralGroup GaloisBound

variable {d : ℕ} [NeZero d] {R : Type*} [CommRing R] {u : Rˣ}

/-- In the application u is q in the scalar ring. -/
def weight (u : Rˣ) (j : ZMod d) : R := ((character u j)⁻¹).val

def weighted (u : Rˣ) (v : ZMod d → R) : R := ∑ j, weight u j * v j

theorem shift_weight (hu : u^d = 1) (i j : ZMod d) :
    weight u j = (character u i).val * weight u (j+i) := by
  rw [weight, weight, character_add hu, mul_inv_rev, Units.val_mul,
    Units.mul_inv_cancel_left]

theorem shift (hu : u^d = 1) (v : ZMod d → R) (i : ZMod d) :
    weighted u (fun j => v (j+i)) = (character u i).val * weighted u v := by
  rw [weighted, weighted, Finset.mul_sum]
  refine Fintype.sum_bijective (fun j => j+i) (Equiv.addRight i).bijective _ _ ?_
  intro j
  rw [← mul_assoc, ← shift_weight hu]

theorem weighted_add (u : Rˣ) (a b : ZMod d → R) :
    weighted u (fun j => a j + b j) = weighted u a + weighted u b := by
  simp only [weighted, mul_add, Finset.sum_add_distrib]

theorem weighted_sub (u : Rˣ) (a b : ZMod d → R) :
    weighted u (fun j => a j - b j) = weighted u a - weighted u b := by
  simp only [weighted, mul_sub, Finset.sum_sub_distrib]

theorem weighted_scalar (u : Rˣ) (r : R) (a : ZMod d → R) :
    weighted u (fun j => r * a j) = r * weighted u a := by
  rw [weighted, weighted, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- Changing the chosen radicals adds a term of this form. -/
theorem independent (hu : u^d = 1) (a b : ZMod d → R) (i : ZMod d) :
    weighted u (fun j => b j + ((character u i).val * a j - a (j+i))) =
      weighted u b := by
  rw [weighted_add, weighted_sub, weighted_scalar, shift hu, sub_self, add_zero]

theorem second_diff (hu : u^d = 1) (v : ZMod d → R) :
    weighted u (fun j => v j + v (j+2) - 2*v (j+1)) =
      (1-u.val)^2 * weighted u v := by
  have h₁ : character u (1 : ZMod d) = u := by
    simpa only [Nat.cast_one, pow_one] using character_nat hu 1
  have h₂ : character u (2 : ZMod d) = u^2 := by
    simpa only [Nat.cast_two] using character_nat hu 2
  rw [weighted_sub, weighted_add, weighted_scalar, shift hu, shift hu, h₁, h₂,
    Units.val_pow_eq_pow_val]
  ring

/-- Orders at Pᵢ of the horizontal translates Fⱼ. -/
def orderAt (R : Type*) [CommRing R] (i j : ZMod d) : R :=
  (if j = i then 1 else 0) + (if j+2 = i then 1 else 0) - 2*(if j+1 = i then 1 else 0)

theorem order_weighted (hu : u^d = 1) (i : ZMod d) :
    weighted u (orderAt R i) = (1-u.val)^2 * weight u i := by
  let f : ZMod d → R := fun j => if j = i then 1 else 0
  have he : weighted u f = weight u i := by simp [weighted, f]
  exact (second_diff hu f).trans (by rw [he])

section Symbols

variable {G V : Type*} [Group G] [TopologicalSpace G] [CommGroup V]
  [MulDistribMulAction G V] {π : G →* DihedralGroup d} {z : G}

/-- Root action on the kernel of the dihedral quotient. The exponent
vector c and the constant degree k can be extended arbitrarily as
locally constant functions off the kernel. The positive representatives
are translations fixing the large field of constants. A single
representative in each dihedral class suffices. -/
structure Symbols (π : G →* DihedralGroup d) (z : G) (u : Rˣ)
    (V : Type*) [CommGroup V] [MulDistribMulAction G V] where
  period : u^d = 1
  inertia : π z = 1
  k : G → ZMod d
  degree : ∀ g t, k (g*t) = k g + k t
  k_cont : IsLocallyConstant k
  k_zero : k z = 0
  ζ : R → V
  injective : Function.Injective ζ
  exponential : ∀ a b, ζ (a+b) = ζ a * ζ b
  cyclotomic : ∀ g, π g = 1 → ∀ a, g • ζ a = ζ ((character u (k g)).val * a)
  t : ZMod d → V
  c : G → ZMod d → R
  c_cont : IsLocallyConstant c
  roots : ∀ g, π g = 1 → ∀ j, g • t j = ζ (c g j) * t (j+k g)
  positive : ∀ i, ∃ a, π a = r i ∧
    ∀ j, (a⁻¹*z*a) • t j = ζ (orderAt R i j) * t j
  negative : ∀ i, ∃ a, π a = sr i ∧
    ∀ j, (a⁻¹*z*a) • t j = ζ 0 * t j

omit [TopologicalSpace G] [NeZero d] in
theorem kernel_conj {a g : G} (hg : π g = 1) : π (a⁻¹*g*a) = 1 := by
  rw [map_mul, map_mul, hg, mul_one, map_inv, inv_mul_cancel]

omit [TopologicalSpace G] [NeZero d] in
theorem conjugate_value {b : G → R} (hb : AddOn π b)
    (hz : π z = 1) {a t : G} (he : π a = π t) :
    b (a⁻¹*z*a) = b (t⁻¹*z*t) := by
  let g := t⁻¹*a
  have hg : π g = 1 := by rw [show g = t⁻¹*a from rfl, map_mul, he, map_inv, inv_mul_cancel]
  have heq : a⁻¹*z*a = g⁻¹*(t⁻¹*z*t)*g := by dsimp [g]; group
  have hi : π g⁻¹ = 1 := by rw [map_inv, hg, inv_one]
  have hc : π (t⁻¹*z*t) = 1 := kernel_conj hz
  rw [heq, hb _ _ (by rw [map_mul, hi, hc, one_mul]) hg, hb _ _ hi hc, hb.inv hg]
  abel

namespace Symbols

variable (S : Symbols π z u V)

omit [NeZero d] in
theorem exponents (g t : G) (hg : π g = 1) (ht : π t = 1) (j : ZMod d) :
    S.c (g*t) j = (character u (S.k g)).val * S.c t j + S.c g (j+S.k t) := by
  have he := S.roots (g*t) (by rw [map_mul, hg, ht, one_mul]) j
  rw [mul_smul, S.roots t ht, smul_mul', S.cyclotomic g hg, S.roots g hg, ← mul_assoc,
    ← S.exponential, S.degree, add_assoc, add_comm (S.k t) (S.k g)] at he
  exact S.injective (mul_right_cancel he.symm)

def χ (g : G) : R := weight u (S.k g) * weighted u (S.c g)

theorem locally : IsLocallyConstant S.χ :=
  S.k_cont.comp₂ S.c_cont (fun i a => weight u i * weighted u a)

theorem additive : AddOn π S.χ := by
  intro g t hg ht
  have he : S.c (g*t) = fun j =>
      (character u (S.k g)).val * S.c t j + S.c g (j+S.k t) := funext (S.exponents g t hg ht)
  rw [χ, he, weighted_add, weighted_scalar, shift S.period, S.degree, weight,
    character_add S.period, mul_inv_rev, Units.val_mul, mul_add]
  have hh (a b : Rˣ) (x : R) :
      ((b⁻¹).val * (a⁻¹).val) * (a.val * x) = (b⁻¹).val * x := by
    rw [mul_assoc, Units.inv_mul_cancel_left]
  rw [hh, mul_comm ((character u (S.k t))⁻¹).val ((character u (S.k g))⁻¹).val,
    hh, add_comm]
  rfl

omit [NeZero d] in
theorem degree_conj (a : G) : S.k (a⁻¹*z*a) = 0 := by
  have ho : S.k 1 = 0 := by
    have h := S.degree 1 1
    rw [one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  rw [S.degree, S.degree, S.k_zero, add_zero, ← S.degree, inv_mul_cancel, ho]

theorem local_value (a : G) {v : ZMod d → R}
    (he : ∀ j, (a⁻¹*z*a) • S.t j = S.ζ (v j) * S.t j) :
    S.χ (a⁻¹*z*a) = weighted u v := by
  have hc : S.c (a⁻¹*z*a) = v := by
    funext j
    have h := S.roots (a⁻¹*z*a) (kernel_conj S.inertia) j
    rw [he, S.degree_conj, add_zero] at h
    exact S.injective (mul_right_cancel h.symm)
  rw [χ, hc, S.degree_conj, weight, character_zero, inv_one, Units.val_one, one_mul]

theorem rotation {a : G} {i : ZMod d} (ha : π a = r i) :
    S.χ (a⁻¹*z*a) = (1-u.val)^2 * weight u i := by
  obtain ⟨t,ht,hact⟩ := S.positive i
  rw [conjugate_value S.additive S.inertia (ha.trans ht.symm),
    S.local_value _ hact, order_weighted S.period]

theorem reflection {a : G} {i : ZMod d} (ha : π a = sr i) :
    S.χ (a⁻¹*z*a) = 0 := by
  obtain ⟨t,ht,hact⟩ := S.negative i
  rw [conjugate_value S.additive S.inertia (ha.trans ht.symm),
    S.local_value _ (v := fun _ => 0) hact]
  simp [weighted]

end Symbols
end Symbols
end BinaryHecke.Explicit
