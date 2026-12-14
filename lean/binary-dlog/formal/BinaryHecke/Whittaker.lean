import BinaryHecke.Fourier
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Whittaker recursion at the good places

The divisor index type can be restricted to the effective divisors of
degree at most the chosen bound, away from the level. The recursion
uses only divisors of strictly smaller degree. A separate argument
in `BinaryHecke.LocalWhittaker` derives the coefficient recursion from the two local
modifications on extension classes.
-/

namespace BinaryHecke.Whittaker

open Module

variable {R T S I J : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [AddCommGroup S] [Module R S] [Module T S] [IsScalarTower R T S]

section Recursion

/-- Here v indexes the prime operators and u the effective-divisor
operators. At A+D, the correction is c = ω(-D) if A≥D and c=0
otherwise. In the zero case the index b plays no role. -/
structure Rule (q : R) (d : I → ℕ) (w : Dual R S) (a : I → Dual R S)
    (v : J → T) (u : I → T) : Prop where
  base : ∀ i, d i = 0 → u i = 1 ∧ a i = w
  step : ∀ i, 0 < d i →
    ∃ (t : J) (p b : I) (r : ℕ) (c : R),
      0 < r ∧ d i = d p + r ∧ (c = 0 ∨ d p = d b + r) ∧
      u i = u p * v t - (c * q ^ r) • u b ∧
      ∀ f, a p (v t • f) = q ^ r * a i f + c * a b f

variable {q : R} {d : I → ℕ} {w : Dual R S} {a : I → Dual R S}
  {v : J → T} {u : I → T}

omit [IsScalarTower R T S] in
/-- Every effective-divisor operator comes from the prime operators
already in the finite list. -/
theorem Rule.adjoin (h : Rule q d w a v u) :
    ∀ i, u i ∈ Algebra.adjoin R (Set.range v) := by
  have go : ∀ n : ℕ, ∀ i, d i < n → u i ∈ Algebra.adjoin R (Set.range v) := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      by_cases hzero : d i = 0
      · rw [(h.base i hzero).1]
        exact one_mem _
      obtain ⟨t,p,b,r,c,hr,hd,hc,hu,_⟩ := h.step i (by omega)
      rw [hu]
      refine sub_mem (mul_mem (ih p (by omega)) (Algebra.subset_adjoin ⟨t,rfl⟩)) ?_
      rcases hc with rfl | he
      · rw [zero_mul,zero_smul]
        exact zero_mem _
      · exact (Algebra.adjoin R (Set.range v)).smul_mem (ih b (by omega)) _
  exact fun i => go (d i+1) i (Nat.lt_succ_self _)

/-- The unnormalized Hecke convention contributes exactly q^deg A. -/
theorem Rule.value (h : Rule q d w a v u) :
    ∀ i f, w (u i • f) = q ^ d i * a i f := by
  have go : ∀ n : ℕ, ∀ i, d i < n → ∀ f, w (u i • f) = q ^ d i * a i f := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi f
      by_cases hzero : d i = 0
      · obtain ⟨hu,ha⟩ := h.base i hzero
        rw [hu,ha,hzero,one_smul,pow_zero,one_mul]
      obtain ⟨t,p,b,r,c,hr,hd,hc,hu,ha⟩ := h.step i (by omega)
      rw [hu,sub_smul,mul_smul,smul_assoc,map_sub,map_smul w (c*q^r),smul_eq_mul,
        ih p (by omega),ha f,hd,pow_add]
      rcases hc with rfl | he
      · simp only [zero_mul]
        ring
      · rw [ih b (by omega),he,pow_add]
        ring
  exact fun i => go (d i+1) i (Nat.lt_succ_self _)

/-- The coefficient family and the corresponding operators have
the same separation property whenever q is a unit. -/
theorem Rule.separating (h : Rule q d w a v u) (hq : IsUnit q)
    (ha : ∀ f, (∀ i, a i f = 0) → f = 0) :
    ∀ f, (∀ i, w (u i • f) = 0) → f = 0 := by
  intro f hf
  apply ha f
  intro i
  exact (hq.pow (d i)).mul_right_eq_zero.mp ((h.value i f).symm.trans (hf i))

end Recursion

end BinaryHecke.Whittaker
