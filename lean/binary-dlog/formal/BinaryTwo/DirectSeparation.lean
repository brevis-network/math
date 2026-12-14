import BinaryTwo.BoundCard
import BinaryTwo.Multiplicity
import BinaryTwo.Power
import BinaryHermite.NormalizeBasic

/-!
# Direct separation by the first multiplicity bound

If two exponents agreed up to scale, a positive exponent y below the
period would give a constant table. Replace y by its complement if
needed, then take an integer multiple in the middle half of the period.
For a constant table the normalized pair D = A = 1 is feasible. Its
top high digit contradicts the first multiplicity bound. This proof is
independent of the centering procedure and of the recovery algorithm.
-/

namespace BinaryTwo.DirectSeparation

open Polynomial BinaryLog.Radix
open BinaryHermite.Power (orbit)

variable {d s x : ℕ}

/-- Take the first multiple of a small positive integer strictly above
one quarter of the period. -/
theorem middle_multiple {M y : ℕ} (hy : 0 < y) (hm : 2*y ≤ M) :
    ∃ k : ℕ, M < 4*(y*k) ∧ 4*(y*k) ≤ 3*M := by
  refine ⟨M/(4*y)+1, ?_⟩
  have he := Nat.div_add_mod M (4*y)
  have hr := Nat.mod_lt M (show 0 < 4*y by omega)
  rw [← Nat.mul_assoc, Nat.mul_succ]
  omega

/-- In the middle half, the top base-s digit is positive and its
distance to s is larger than the allowed residue. -/
theorem top_digit (sz : Size d s) (lo : (s*s)^d-1 < 4*x) (hi : 4*x ≤ 3*((s*s)^d-1)) :
    ∃ i : Fin d, 4*d+4 < (s - high s d x i) % s := by
  have hd := sz.hd
  have hs := sz.hs
  have hs' : 0 < s := by omega
  let i : Fin d := ⟨d-1, by omega⟩
  let B := (s*s)^i.val
  let H := B*s
  have hB : 0 < B := pow_pos (Nat.mul_pos hs' hs') _
  have hH : 0 < H := Nat.mul_pos hB hs'
  have hpow : (s*s)^d = H*s := by
    change (s*s)^d = ((s*s)^(d-1)*s)*s
    rw [Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hx : x < H*s := by omega
  have hdiv : x/B < s*s := by
    apply (Nat.div_lt_iff_lt_mul hB).mpr
    rw [mul_comm (s*s), ← mul_assoc]
    exact hx
  have htop : high s d x i = x/H := by
    change x/B % (s*s) / s = x/(B*s)
    rw [Nat.mod_eq_of_lt hdiv, Nat.div_div_eq_div_mul]
  have hpos : 0 < x/H := by
    have hl : H*4 ≤ H*s := Nat.mul_le_mul_left _ (by omega)
    exact Nat.div_pos (by omega) hH
  refine ⟨i, ?_⟩
  rw [htop, Nat.mod_eq_of_lt (by omega : s - x/H < s)]
  by_contra! hbad
  have hscale : 3*s ≤ 4*(x/H) := by omega
  have ha := Nat.mul_le_mul_left H hscale
  rw [mul_left_comm H 3, mul_left_comm H 4] at ha
  have hb := Nat.mul_div_le x H
  omega

variable {K : Type*} [Field K] [CharP K 2] {Ω : Finset K} {β : K}
  (sz : Size d s) (hbound : Divide.Bound d s Ω) (hΩ : ∀ z ∈ Ω, z^(s*s) = z)
  (hβ : β^((s*s)^d) = β) (hinj : Function.Injective (orbit (s*s) d β))

include sz hbound hΩ hβ hinj

/-- At a middle exponent a constant table cannot pass the multiplicity
test with the particular feasible pair (1,1). -/
theorem middle_nonconstant (lo : (s*s)^d-1 < 4*x) (hi : 4*x ≤ 3*((s*s)^d-1))
    (c : K) (hc : c ≠ 0) (he : ∀ z ∈ Ω, (1+β*z)^x = c) : False := by
  have hx : x < (s*s)^d-1 := by omega
  let b := orbit (s*s) d β
  have hfit : Fits d s Ω (fun _ => 1) 1 1 :=
    ⟨by simp, by simp, eval_one, fun _ _ => by simp⟩
  have hr : ∀ z ∈ Ω, (1 : K) =
      (BinaryHermite.actual b (unpack (s*s) d x) c⁻¹).eval z := by
    intro z hz
    rw [show b = orbit (s*s) d β from rfl, Power.actual_eval sz β _ hx (hΩ z hz),
      he z hz, inv_mul_cancel₀ hc]
  obtain ⟨hw, hg, hdw, hdg, hev⟩ := hfit.polys sz b x c⁻¹ (inv_ne_zero hc)
    (hbound.card sz) hΩ (fun z hz => Power.F_fixed sz hβ (hΩ z hz)) hr
  have hm := (hbound _ _ hw hg hdw hdg hev).1
  obtain ⟨i, hi⟩ := top_digit sz lo hi
  have hb (j) : b j ^ s ≠ 0 := pow_ne_zero _ (Power.orbit_nz sz hinj j)
  have hread : BinaryHermite.read (fun j => b j^s) (leftPoly s x b 1) i = s - high s d x i := by
    rw [leftPoly, one_mul]
    exact Multiplicity.read_powers _ hb (Power.orbit_power_injective sz hinj) _ i
  rw [← hread] at hi
  exact (not_lt_of_ge (hm _ (neg_ne_zero.mpr (inv_ne_zero (hb i))))) hi

private theorem small_nonconstant (hx : 0 < x) (hsmall : 2*x ≤ (s*s)^d-1)
    (c : K) (hc : c ≠ 0) (he : ∀ z ∈ Ω, (1+β*z)^x = c) : False := by
  obtain ⟨k, hlo, hhi⟩ := middle_multiple hx hsmall
  apply middle_nonconstant sz hbound hΩ hβ hinj hlo hhi (c^k) (pow_ne_zero _ hc)
  exact fun z hz => by rw [pow_mul, he z hz]

theorem nonconstant (hx : 0 < x) (hx' : x < (s*s)^d-1)
    (c : K) (hc : c ≠ 0) (he : ∀ z ∈ Ω, (1+β*z)^x = c) : False := by
  by_cases hsmall : 2*x ≤ (s*s)^d-1
  · exact small_nonconstant sz hbound hΩ hβ hinj hx hsmall c hc he
  apply small_nonconstant sz hbound hΩ hβ hinj (Nat.sub_pos_of_lt hx') (by omega)
    c⁻¹ (inv_ne_zero hc)
  intro z hz
  apply mul_right_cancel₀ hc
  rw [inv_mul_cancel₀ hc, ← he z hz, ← pow_add, Nat.sub_add_cancel hx'.le]
  exact Power.period sz hβ hinj (hΩ z hz)

private theorem no_collision {y : ℕ} (hxy : x < y) (hy : y < (s*s)^d-1)
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : ∀ z ∈ Ω, u*(1+β*z)^x = v*(1+β*z)^y) : False := by
  apply nonconstant sz hbound hΩ hβ hinj (Nat.sub_pos_of_lt hxy) (by omega)
    (u/v) (div_ne_zero hu hv)
  intro z hz
  apply (eq_div_iff hv).mpr
  apply mul_right_cancel₀ (pow_ne_zero x (Power.base_nz sz hinj (hΩ z hz)))
  rw [mul_comm _ v, mul_assoc, ← pow_add, Nat.sub_add_cancel hxy.le, he z hz]

/-- A first-order test alone gives joint generation of the sample
ratios, even before constructing a decoder. -/
theorem separates : BinaryHermite.Normalize.Separates Ω β ((s*s)^d-1) := by
  intro x hx y hy u v hu hv he
  rcases lt_trichotomy x y with h | h | h
  · exact (no_collision sz hbound hΩ hβ hinj h hy hu hv he).elim
  · exact h
  · exact (no_collision sz hbound hΩ hβ hinj h hx hv hu
      (fun z hz => (he z hz).symm)).elim

end BinaryTwo.DirectSeparation
