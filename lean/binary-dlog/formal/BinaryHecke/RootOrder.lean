import BinaryHecke.ExactScalar

/-!
# Exact congruence of the integral dihedral character

For every exponent prime to p the difference of powers generates the same
ideal as the difference of the roots. This includes the root itself, its
square and its fourth power.
-/

namespace BinaryHecke.Parameters

open Finset

variable {n a s q N C p e j : ℕ} [Fact p.Prime]

/-- The sum factor in the difference of powers is a unit whenever the
common residue is a unit and the exponent is prime to p. -/
theorem root_power_span {x y : ℤ_[p]} (hy : IsUnit y) (hj : IsUnit (j:ℤ_[p]))
    (hxy : PadicInt.toZMod x = PadicInt.toZMod y) :
    Ideal.span {x^j-y^j} = Ideal.span {x-y} := by
  let S := ∑ i ∈ range j, x^i*y^(j-1-i)
  have hmod : PadicInt.toZMod S = (j:ZMod p) * PadicInt.toZMod y ^ (j-1) := by
    unfold S
    rw [map_sum]
    calc
      _ = ∑ _i ∈ range j, PadicInt.toZMod y ^ (j-1) := by
        refine sum_congr rfl fun i hi => ?_
        have hle : i ≤ j-1 := by rw [mem_range] at hi; omega
        rw [map_mul, map_pow, map_pow, hxy, ← pow_add, Nat.add_sub_of_le hle]
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hunit : IsUnit S := by
    apply isUnit_of_map_unit PadicInt.toZMod
    rw [hmod, ← map_natCast (PadicInt.toZMod : ℤ_[p] →+* ZMod p)]
    exact (hj.map _).mul ((hy.map _).pow _)
  rw [← geom_sum₂_mul, Ideal.span_singleton_mul_left_unit hunit]

/-- An exact kernel equality determines the p-adic valuation and rules
out zero, including when the valuation of zero is defined to be zero. -/
theorem valuation_of_kernel {x : ℤ_[p]}
    (h : RingHom.ker (PadicInt.toZModPow e : ℤ_[p] →+* ZMod (p^e)) = Ideal.span {x}) :
    x ≠ 0 ∧ x.valuation = e := by
  rw [PadicInt.ker_toZModPow] at h
  have hp : (p:ℤ_[p])^e ≠ 0 := NeZero.ne _
  have h₀ : x ∈ Ideal.span {(p:ℤ_[p])^e} := by rw [h]; exact Ideal.subset_span (by simp)
  have h₁ : (p:ℤ_[p])^e ∈ Ideal.span {x} := by rw [← h]; exact Ideal.subset_span (by simp)
  have hx : x ≠ 0 := by
    intro hz
    rw [hz, Ideal.mem_span_singleton, zero_dvd_iff] at h₁
    exact hp h₁
  rw [PadicInt.mem_span_pow_iff_le_valuation _ hx] at h₀
  have hh : (p:ℤ_[p])^e ∈ Ideal.span {(p:ℤ_[p])^x.valuation} := by
    rw [Ideal.mem_span_singleton] at h₁ ⊢
    exact (Ideal.mem_span_singleton.mp
      ((PadicInt.mem_span_pow_iff_le_valuation _ hx _).mpr le_rfl)).trans h₁
  rw [PadicInt.mem_span_pow_iff_le_valuation _ hp, PadicInt.valuation_pow,
    PadicInt.valuation_p, mul_one] at hh
  exact ⟨hx, le_antisymm hh h₀⟩

namespace Good

variable (h : Good n a s q N C)
include h

/-- The integral difference of the chosen root and the prescribed
square root generates exactly the prime-power kernel. -/
theorem lift_kernel (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hhi : ¬p^(e+1) ∣ q^N-1) {u : ℤ_[p]ˣ} (hn : u^N = 1)
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4) :
    RingHom.ker (PadicInt.toZModPow e : ℤ_[p] →+* ZMod (p^e)) =
      Ideal.span {u.val - (s:ℤ_[p])^4} := by
  have hp := (dvd_pow_self p he.ne').trans hd
  have hr : PadicInt.toZMod u.val = PadicInt.toZMod ((s:ℤ_[p])^4) := by
    rw [root_residue he hu, map_pow, map_natCast]
  have hq : (q:ℤ_[p]) = ((s:ℤ_[p])^4)^2 := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, h.sqrt_sq]
  have ht : IsUnit ((2:ℕ):ℤ_[p]) := by simpa only [Nat.cast_ofNat] using h.padic_two hp
  rw [h.old_kernel he hd hhi hn hu, eigen, Nat.mul_one, Old.raising_factor,
    Ideal.span_singleton_mul_right_unit (h.second_factor_unit he hd hu),
    ← neg_sub (u.val^2) (q:ℤ_[p]), Ideal.span_singleton_neg, hq, root_power_span (h.padic_sqrt hp) ht hr]

/-- In particular, lifting any exponent prime to p gives the same exact
p-adic order. -/
theorem lift_power_exact (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hhi : ¬p^(e+1) ∣ q^N-1) {u : ℤ_[p]ˣ} (hn : u^N = 1)
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4)
    (hj : IsUnit (j:ℤ_[p])) :
    PadicInt.valuation (u.val^j - ((s:ℤ_[p])^4)^j) = e := by
  have hp := (dvd_pow_self p he.ne').trans hd
  have hr : PadicInt.toZMod u.val = PadicInt.toZMod ((s:ℤ_[p])^4) := by
    rw [root_residue he hu, map_pow, map_natCast]
  exact (valuation_of_kernel ((h.lift_kernel he hd hhi hn hu).trans
    (root_power_span (h.padic_sqrt hp) hj hr).symm)).2

theorem lift_exact (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hhi : ¬p^(e+1) ∣ q^N-1) {u : ℤ_[p]ˣ} (hn : u^N = 1)
    (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4) :
    PadicInt.valuation (u.val - (s:ℤ_[p])^4) = e ∧
    PadicInt.valuation (u.val^2 - (q:ℤ_[p])) = e ∧
    PadicInt.valuation (u.val^4 - (q:ℤ_[p])^2) = e := by
  have hp := (dvd_pow_self p he.ne').trans hd
  have ht : IsUnit ((2:ℕ):ℤ_[p]) := by simpa only [Nat.cast_ofNat] using h.padic_two hp
  have ht' : IsUnit ((4:ℕ):ℤ_[p]) := by
    rw [show 4 = (2:ℕ)^2 by decide, Nat.cast_pow]
    exact ht.pow _
  have hq : ((s:ℤ_[p])^4)^2 = (q:ℤ_[p]) := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, h.sqrt_sq]
  refine ⟨(valuation_of_kernel (h.lift_kernel he hd hhi hn hu)).2, ?_, ?_⟩
  · rw [← hq]
    exact h.lift_power_exact he hd hhi hn hu ht
  · rw [← hq, ← pow_mul ((s:ℤ_[p])^4)]
    exact h.lift_power_exact he hd hhi hn hu ht'

theorem root_sums (he : 0 < e) (hd : p^e ∣ remaining n q C)
    {u : ℤ_[p]ˣ} (hu : PadicInt.toZModPow e u.val = (s : ZMod (p^e))^4) :
    IsUnit (u.val + (s:ℤ_[p])^4) ∧ IsUnit (u.val^2 + (q:ℤ_[p])) := by
  have hp := (dvd_pow_self p he.ne').trans hd
  have hr : PadicInt.toZMod u.val = PadicInt.toZMod ((s:ℤ_[p])^4) := by
    rw [root_residue he hu, map_pow, map_natCast]
  have hr' : PadicInt.toZMod (u.val^2) = PadicInt.toZMod (q:ℤ_[p]) := by
    rw [map_pow, hr, ← map_pow, ← Nat.cast_pow, ← Nat.cast_pow, h.sqrt_sq]
  have aux {x y : ℤ_[p]} (hy : IsUnit y) (hxy : PadicInt.toZMod x = PadicInt.toZMod y) :
      IsUnit (x + y) := by
    apply isUnit_of_map_unit (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
    rw [map_add, hxy, ← map_add, ← two_mul]
    exact ((h.padic_two hp).mul hy).map _
  exact ⟨aux (h.padic_sqrt hp) hr, aux (h.padic_q hp) hr'⟩

/-- Every retained prime has a unique lift satisfying both exact orders. -/
theorem root_exists_exact (ℓ : (remaining n q C).primeFactors) [Fact (ℓ:ℕ).Prime] :
    ∃! u : ℤ_[(ℓ:ℕ)]ˣ, u^N = 1 ∧
      PadicInt.toZModPow ((remaining n q C).factorization (ℓ:ℕ)) u.val =
        (s : ZMod (CRT.modN ℓ))^4 ∧
      PadicInt.valuation (u.val - (s:ℤ_[(ℓ:ℕ)])^4) =
        (remaining n q C).factorization (ℓ:ℕ) ∧
      PadicInt.valuation (u.val^4 - (q:ℤ_[(ℓ:ℕ)])^2) =
        (remaining n q C).factorization (ℓ:ℕ) := by
  have he := CRT.exp_pos ℓ
  have hd := Nat.ordProj_dvd (remaining n q C) (ℓ:ℕ)
  obtain ⟨u, ⟨hn, hu⟩, unique⟩ := h.padic_root he hd
  obtain ⟨h₁, _, h₄⟩ := h.lift_exact he hd (h.prime_power ℓ).2 hn hu
  exact ⟨u, ⟨hn, hu, h₁, h₄⟩, fun v hv => unique v ⟨hv.1, hv.2.1⟩⟩

end Good
end BinaryHecke.Parameters
