import BinaryHermite.MinimumBasic
import BinaryHermite.Equations

/-!
# Minimum-degree probes at one root

Multiplying by a linear factor costs at most one degree. A frozen factor
of exponent `r` costs at most `r` degrees. The endpoint of the `Q`-step
probe also comes from a single linear factor. The first exceptional step
is found by bisection and no minimum solution there can be divisible by
the frozen factor.
-/

namespace BinaryHermite

open Polynomial

variable {K : Type*} [Field K] {d r Q h v : ℕ} {b : Fin d → K} {Ω : Finset K}
  {R : K → K} {P : K[X]}

theorem Solves.ne_zero_of_point (h : Solves r b Ω R P) (hr : 0 < r)
    (hn : ∃ z ∈ Ω, R z ≠ 0) : P ≠ 0 := by
  obtain ⟨z,hz,hv⟩ := hn
  exact fun he => hv ((h.eval_eq hr hz).symm.trans (by rw [he,eval_zero]))

theorem minDegree_mul_linear (hex : ∃ P, Solves r b Ω R P) (i : Fin d) :
    minDegree r b Ω (fun z => R z * (factor (b i)).eval z) ≤ minDegree r b Ω R + 1 := by
  obtain ⟨P,hP,he⟩ := minDegree_spec hex
  exact (hP.mul_linear i).minDegree_le.trans
    (natDegree_mul_le.trans (Nat.add_le_add he.le (factor_degree_le _)))

theorem Size.big (p : Size d r Q h) : 1 < r*Q := by
  have := p.hr
  have := p.hQ
  have := p.hd
  exact lt_of_lt_of_le (by omega : 1 < r) (Nat.le_mul_of_pos_right _ (by omega))

variable [CharP K 2]

theorem minDegree_mul_pow (hr : ∃ k : ℕ, r = 2^k)
    (hex : ∃ P, Solves r b Ω R P) (i : Fin d) :
    minDegree r b Ω (fun z => R z * (factor (b i)).eval z ^ r) ≤ minDegree r b Ω R + r := by
  obtain ⟨P,hP,he⟩ := minDegree_spec hex
  have hd : ((factor (b i))^r).natDegree ≤ r := by
    rw [natDegree_pow]
    simpa only [mul_one] using Nat.mul_le_mul_left r (factor_degree_le (b i))
  exact (hP.mul_pow hr i).minDegree_le.trans
    (natDegree_mul_le.trans (Nat.add_le_add he.le hd))

theorem shift_feasible (hr : ∃ k : ℕ, r = 2^k)
    (hex : ∃ P, Solves r b Ω R P) (i : Fin d) (v : ℕ) :
    ∃ P, Solves r b Ω (shift r b R i v) P := by
  induction v with
  | zero => rwa [shift_zero]
  | succ v ih =>
    obtain ⟨P,hP⟩ := ih
    rw [shift_succ]
    exact ⟨_,hP.mul_pow hr i⟩

theorem minDegree_step (hr : ∃ k : ℕ, r = 2^k)
    (hex : ∃ P, Solves r b Ω R P) (i : Fin d) (v : ℕ) :
    minDegree r b Ω (shift r b R i (v+1)) ≤ minDegree r b Ω (shift r b R i v) + r := by
  rw [shift_succ]
  exact minDegree_mul_pow hr (shift_feasible hr hex i v) i

omit [CharP K 2] in
theorem minDegree_end (hex : ∃ P, Solves r b Ω R P) (i i' : Fin d)
    (hnext : ∀ z ∈ Ω, (factor (b i)).eval z ^ (r*Q) = (factor (b i')).eval z) :
    minDegree r b Ω (shift r b R i Q) ≤ minDegree r b Ω R + 1 := by
  obtain ⟨P,hP,he⟩ := minDegree_spec hex
  have hm : Solves r b Ω (shift r b R i Q) (P * factor (b i')) := by
    apply (hP.mul_linear i').congr
    intro z hz
    rw [shift_apply,hnext _ hz]
  exact hm.minDegree_le.trans
    (natDegree_mul_le.trans (Nat.add_le_add he.le (factor_degree_le _)))

/-- The first exceptional step, found by testing cumulative loss rather
than comparing every pair of adjacent minima. -/
theorem pick_drop (hr : ∃ k : ℕ, r = 2^k) (hbig : 1 < r*Q)
    (hex : ∃ P, Solves r b Ω R P) (i i' : Fin d)
    (hnext : ∀ z ∈ Ω, (factor (b i)).eval z ^ (r*Q) = (factor (b i')).eval z) :
    Drop (fun v => minDegree r b Ω (shift r b R i v)) r Q (pick r Q b Ω R i) := by
  apply firstDrop_spec (fun v _ => minDegree_step hr hex i v) _ hbig
  rw [shift_zero]
  exact minDegree_end hex i i' hnext

/-- Cancellation of a divisible solution lowers the degree by exactly
`r`. Thus it cannot attain a strict drop. -/
theorem drop_not_dvd (hr : ∃ k : ℕ, r = 2^k) (i : Fin d)
    (hb : b i ≠ 0) (hn : ∀ z ∈ Ω, (factor (b i)).eval z ≠ 0)
    (hR : ∃ z ∈ Ω, R z ≠ 0)
    (hP : Solves r b Ω (shift r b R i (v+1)) P)
    (hd : P.natDegree < minDegree r b Ω (shift r b R i v) + r) :
    ¬ factor (b i)^r ∣ P := by
  have hrp : 0 < r := by obtain ⟨k,rfl⟩ := hr; exact Nat.pow_pos (by decide)
  have hnon : P ≠ 0 := by
    apply hP.ne_zero_of_point hrp
    obtain ⟨z,hz,hv⟩ := hR
    exact ⟨z,hz,by rw [shift_apply]; exact mul_ne_zero hv (pow_ne_zero _ (hn z hz))⟩
  rintro ⟨D,hD⟩
  rw [mul_comm] at hD
  rw [shift_succ,hD] at hP
  have hp := Solves.div_pow hr i hn hP
  rw [hD] at hnon hd
  obtain ⟨hu,hf⟩ := mul_ne_zero_iff.mp hnon
  rw [natDegree_mul hu hf,natDegree_pow,factor_degree hb,mul_one] at hd
  exact (Nat.add_le_add_right hp.minDegree_le r).not_gt hd

theorem pick_nodiv (hr : ∃ k : ℕ, r = 2^k) (hbig : 1 < r*Q)
    (hex : ∃ P, Solves r b Ω R P) (i i' : Fin d)
    (hnext : ∀ z ∈ Ω, (factor (b i)).eval z ^ (r*Q) = (factor (b i')).eval z)
    (hb : b i ≠ 0) (hn : ∀ z ∈ Ω, (factor (b i)).eval z ≠ 0)
    (hR : ∃ z ∈ Ω, R z ≠ 0)
    (hP : Solves r b Ω (shift r b R i (pick r Q b Ω R i)) P)
    (hd : P.natDegree = minDegree r b Ω (shift r b R i (pick r Q b Ω R i))) :
    ¬ factor (b i)^r ∣ P := by
  have ht := pick_drop hr hbig hex i i' hnext
  have hp := ht.pos
  have hl := ht.lt
  generalize pick r Q b Ω R i = w at hp hl hd hP
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  apply drop_not_dvd hr i hb hn hR hP
  exact hd.trans_lt hl

/-- Link the per-root divisibility theorem directly to the permitted
high-digit intervals. -/
theorem pick_outside (size : Size d r Q h)
    (hex : ∃ P, Solves r b Ω R P) (i i' : Fin d)
    (hnext : ∀ z ∈ Ω, (factor (b i)).eval z ^ (r*Q) = (factor (b i')).eval z)
    (hb : b i ≠ 0) (hn : ∀ z ∈ Ω, (factor (b i)).eval z ≠ 0)
    (hR : ∃ z ∈ Ω, R z ≠ 0) (u : ℕ)
    (hdiv : u ≤ Q-13*h → ∀ C, Solves r b Ω (shift r b R i (pick r Q b Ω R i)) C →
      C.natDegree = minDegree r b Ω (shift r b R i (pick r Q b Ω R i)) →
        factor (b i)^(r*(u-1)) ∣ C) :
    u ≤ 1 ∨ Q-13*h < u := by
  by_cases ht : u ≤ Q-13*h
  · left
    by_contra hl
    obtain ⟨C,hC,he⟩ := minDegree_spec (shift_feasible size.rpow hex i (pick r Q b Ω R i))
    apply pick_nodiv size.rpow size.big hex i i' hnext hb hn hR hC he
    exact (pow_dvd_pow _ (Nat.le_mul_of_pos_right r (by omega : 0 < u-1))).trans
      (hdiv ht C hC he)
  · exact Or.inr (lt_of_not_ge ht)

end BinaryHermite
