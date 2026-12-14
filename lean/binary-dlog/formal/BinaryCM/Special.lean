import BinaryCM.PolyComp
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots

/-!
# Denominator of the reduced horizontal map

The second coordinate of iterated duplication has degree at most `q² - q` on the
affine chart, while that of `G ∘ F` has degree `q(q - 1) + deg F.d`.
-/

noncomputable section
namespace BinaryCM

open Polynomial

variable {k : Type*} [Field k]

/-- In characteristic two, each term of the new second coordinate contains
at least two factors of the old one. Its degree deficit thus at least doubles.
When the parameter vanishes, this coordinate stays equal to one. -/
private theorem dup_polys [CharP k 2] (a : k) (e : ℕ) :
    ∃ P Q : k[X], (∀ x : k, (dup a)^[e] (x, 1) = (P.eval x, Q.eval x)) ∧
      P.natDegree ≤ 2^e * 2^e ∧ Q.natDegree + 2^e ≤ 2^e * 2^e ∧ (a = 0 → Q = 1) := by
  induction e with
  | zero => exact ⟨X, 1, by simp⟩
  | succ e ih =>
    obtain ⟨P, Q, hev, hp, hq, h0⟩ := ih
    have he : 0 < (2 : ℕ)^e := by positivity
    have hsize : 2^(e+1) * 2^(e+1) = 4 * (2^e * 2^e) := by ring
    refine ⟨P^4 - C a * P^2 * Q^2, C (a^2) * P^2 * Q^2 + Q^4, ?_, ?_, ?_, ?_⟩
    · intro x
      have h4 : (4 : k) = 0 := by
        rw [show (4 : k) = 2 * 2 by ring, CharTwo.two_eq_zero, zero_mul]
      rw [Function.iterate_succ_apply', hev]
      simp [dup, h4, CharTwo.two_eq_zero]
    · rw [hsize]
      apply (natDegree_sub_le _ _).trans
      refine max_le (natDegree_pow_le_of_le 4 hp) ?_
      grw [natDegree_mul_le, natDegree_mul_le, natDegree_pow_le, natDegree_pow_le,
        natDegree_C]
      omega
    · rw [hsize, pow_succ]
      grw [natDegree_add_le, natDegree_mul_le, natDegree_mul_le, natDegree_pow_le,
        natDegree_pow_le, natDegree_pow_le, natDegree_C]
      omega
    · intro ha
      simp [ha, h0 ha]

variable {e : ℕ} {a : k} {F G : Pair k}

/-- At `(0,1)` iterated duplication has second coordinate one. If the denominator
vanished there, the composite would instead have second coordinate zero. -/
private theorem d_ne_zero {b c : k} (hF : F.Good (2^e) b) (hG : G.Good (2^e) c)
    (hGF : G.Composes F e a) : F.d ≠ 0 := by
  intro hz
  have hfix : dup a (0, 1) = (0, 1) := by simp [dup]
  have h := hGF (0, 1)
  rw [Function.iterate_fixed hfix, hF.ev_one, hz, eval_zero,
    show (F.p.eval 0, (0 : k)) = F.p.eval 0 • ((1, 0) : k × k) by simp,
    G.ev_smul, hG.ev_inf] at h
  simpa using congrArg Prod.snd h

variable [CharP k 2] [Infinite k]

private theorem compare_degree {D : k[X]} {h : ℕ} (he : 0 < e)
    (hdeg : D.natDegree = 2^e * (2^e - 1) + h)
    (hev : ∀ x : k, D.eval x = ((dup a)^[e] (x, 1)).2) : a ≠ 0 ∧ h = 0 := by
  obtain ⟨P, Q, hv, _, hq, h0⟩ := dup_polys a e
  have hd : D = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono ?_
    intro x _
    change D.eval x = Q.eval x
    rw [hev, hv]
  rw [hd] at hdeg
  have hn : 1 < (2 : ℕ)^e := one_lt_pow₀ (by decide) he.ne'
  constructor
  · intro ha
    rw [h0 ha, natDegree_one] at hdeg
    have hpos := Nat.mul_pos (Nat.zero_lt_of_lt hn) (Nat.sub_pos_of_lt hn)
    omega
  · rw [hdeg, add_assoc, add_comm h, ← add_assoc, ← Nat.mul_succ,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hn.le] at hq
    omega

/-- It suffices that the coefficient of `X^(q-1)` in the outer denominator be
nonzero. The corresponding coefficient of the inner map is unrestricted. -/
theorem Pair.special_of_ne_zero {b c : k} (he : 0 < e) (hF : F.Good (2^e) b)
    (hG : G.Good (2^e) c) (hc : c ≠ 0) (hGF : G.Composes F e a) :
    a ≠ 0 ∧ ∃ r : k, r ≠ 0 ∧ F.d = C r := by
  have hd := d_ne_zero hF hG hGF
  have hdeg := hG.natDegree_comp_d hF hc hd
  have hev (x : k) : (G.comp F (2^e)).d.eval x = ((dup a)^[e] (x, 1)).2 := by
    rw [← hGF, ← hG.ev_comp hF, (hG.comp hF).ev_one]
  obtain ⟨ha, hdeg0⟩ := compare_degree he hdeg hev
  have hr := eq_C_of_natDegree_eq_zero hdeg0
  refine ⟨ha, F.d.coeff 0, ?_, hr⟩
  intro hz
  exact hd (by rw [hr, hz, map_zero])

/-- After reduction the inner horizontal map has constant nonzero denominator
and the parameter of the ordinary model is nonzero. -/
theorem Pair.special (he : 0 < e) (hF : F.Good (2^e) 0) (hG : G.Good (2^e) 1)
    (hGF : G.Composes F e a) : a ≠ 0 ∧ ∃ r : k, r ≠ 0 ∧ F.d = C r :=
  Pair.special_of_ne_zero he hF hG one_ne_zero hGF

end BinaryCM
