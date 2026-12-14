import BinaryCM.PolyBasic

/-! Composition of normalized polynomial pairs, retaining the coefficient below the leading term. -/

noncomputable section
namespace BinaryCM

open Polynomial

private theorem weightedDegree_lt {n m d i b : ℕ} (hd : d < m) (hi : i < b) (hb : b ≤ n) :
    i * m + (n - i) * d < b * m + (n - b) * d := by
  have he : b * m = i * m + (b - i) * m := by rw [← add_mul, Nat.add_sub_of_le hi.le]
  have h := Nat.mul_lt_mul_of_pos_left hd (Nat.sub_pos_of_lt hi)
  rw [show n - i = (n - b) + (b - i) by omega, add_mul, he]
  omega

namespace Pair

/-- Substitute the two components of the inner pair into the outer homogeneous forms. -/
def comp {K : Type*} [CommRing K] (F G : Pair K) (n : ℕ) : Pair K :=
  ⟨homogen n (F.p.map C) (G.p, G.d), homogen n (F.d.map C) (G.p, G.d)⟩

section Ring

variable {K : Type*} [CommRing K] {F G : Pair K} {n m : ℕ} {h k : K}

/-- Strict inequality between the two inner degrees separates every term below `b`.
This also computes the coefficient at the bound when the actual degrees drop. -/
theorem Good.homogen_bound (hG : G.Good m k) {r : K[X]} {b d : ℕ}
    (hr : r.natDegree ≤ b) (hb : b ≤ n) (hd : G.d.natDegree ≤ d) (hlt : d < m) :
    (homogen n (r.map C) (G.p, G.d)).natDegree ≤ b*m + (n-b)*d ∧
    (homogen n (r.map C) (G.p, G.d)).coeff (b*m + (n-b)*d) =
      r.coeff b * G.d.coeff d ^ (n-b) := by
  have hp (i : ℕ) : (G.p^i).natDegree ≤ i*m :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ hG.2.1.le)
  have hq (i : ℕ) : (G.d^i).natDegree ≤ i*d :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd)
  have hterm (i : ℕ) :
      (C (r.coeff i) * G.p^i * G.d^(n-i)).natDegree ≤ i*m + (n-i)*d :=
    natDegree_mul_le.trans (Nat.add_le_add ((natDegree_C_mul_le _ _).trans (hp i)) (hq _))
  have hzero {i : ℕ} (hi : b < i) : C (r.coeff i) * G.p^i * G.d^(n-i) = 0 := by
    rw [coeff_eq_zero_of_natDegree_lt (hr.trans_lt hi), map_zero, zero_mul, zero_mul]
  simp only [homogen, coeff_map]
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro i _
    rcases lt_trichotomy i b with hi | rfl | hi
    · exact (hterm i).trans (weightedDegree_lt hlt hi hb).le
    · exact hterm i
    · rw [hzero hi, natDegree_zero]
      exact Nat.zero_le _
  · rw [finsetSum_coeff, Finset.sum_eq_single_of_mem b
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))]
    · rw [mul_assoc, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le (hp b) (hq (n-b)),
        coeff_pow_of_natDegree_le hG.2.1.le, coeff_pow_of_natDegree_le hd,
        hG.coeff_p, one_pow, one_mul]
    · intro i _ hine
      rcases hine.lt_or_gt with hi | hi
      · exact coeff_eq_zero_of_natDegree_lt ((hterm i).trans_lt (weightedDegree_lt hlt hi hb))
      · rw [hzero hi, coeff_zero]

theorem Good.comp [Nontrivial K] (hF : F.Good n h) (hG : G.Good m k) :
    (F.comp G n).Good (n*m) (h*k) := by
  have hp := hG.homogen_bound hF.2.1.le (le_refl n) le_rfl hG.2.2.1
  simp only [Nat.sub_self, zero_mul, add_zero, hF.coeff_p, pow_zero, one_mul] at hp
  have hd := hG.homogen_bound (show F.d.natDegree ≤ n-1 by have := hF.2.2.1; omega)
    (Nat.sub_le n 1) (show G.d.natDegree ≤ m-1 by have := hG.2.2.1; omega)
    (Nat.sub_lt hG.pos Nat.one_pos)
  have hn : n - (n - 1) = 1 := by have := hF.pos; omega
  have he : (n - 1) * m + (m - 1) = n * m - 1 := by
    have he' : n * m = (n - 1) * m + m := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hF.pos]
    have := hG.pos
    omega
  simp only [hn, one_mul, he, hF.2.2.2, hG.2.2.2, pow_one] at hd
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hp.1 hp.2,
    natDegree_eq_of_le_of_coeff_ne_zero hp.1 (hp.2.trans_ne one_ne_zero),
    hd.1.trans_lt (Nat.sub_lt (Nat.mul_pos hF.pos hG.pos) Nat.one_pos), hd.2⟩

theorem Good.natDegree_comp_d [IsDomain K] (hF : F.Good n h) (hG : G.Good m k)
    (hh : h ≠ 0) (hd : G.d ≠ 0) :
    (F.comp G n).d.natDegree = m * (n-1) + G.d.natDegree := by
  have H := hG.homogen_bound (show F.d.natDegree ≤ n-1 by have := hF.2.2.1; omega)
    (Nat.sub_le n 1) le_rfl hG.2.2.1
  have hn : n - (n - 1) = 1 := by have := hF.pos; omega
  simp only [hn, one_mul, Nat.mul_comm (n-1) m, hF.2.2.2, pow_one, coeff_natDegree] at H
  exact natDegree_eq_of_le_of_coeff_ne_zero H.1
    (H.2.trans_ne (mul_ne_zero hh (leadingCoeff_ne_zero.mpr hd)))

end Ring

section Field

variable {K : Type*} [Field K] {F G : Pair K} {n m : ℕ} {h k : K}

/-- Homogeneous composition agrees everywhere, including over poles of the inner fraction. -/
theorem Good.ev_comp (hF : F.Good n h) (hG : G.Good m k) (v : K × K) :
    (F.comp G n).ev (n*m) v = F.ev n (G.ev m v) := by
  have scale (c : K) (w : K × K)
      (he : (F.comp G n).ev (n*m) w = F.ev n (G.ev m w)) :
      (F.comp G n).ev (n*m) (c • w) = F.ev n (G.ev m (c • w)) := by
    rw [ev_smul, ev_smul G, ev_smul F, he, ← pow_mul, Nat.mul_comm m n]
  obtain ⟨x, y⟩ := v
  by_cases hy : y = 0
  · subst y
    rw [show (x, (0 : K)) = x • ((1, 0) : K × K) by simp [Prod.smul_mk]]
    apply scale
    rw [(hF.comp hG).ev_inf, hG.ev_inf, hF.ev_inf]
  · rw [show (x, y) = y • (x / y, (1 : K)) by simp [Prod.smul_mk, mul_div_cancel₀ x hy]]
    apply scale
    rw [(hF.comp hG).ev_one, hG.ev_one]
    simp only [Pair.comp, ev, homogen_eval]

theorem Free.comp (fF : F.Free n) (fG : G.Free m) (hF : F.Good n h) (hG : G.Good m k) :
    (F.comp G n).Free (n*m) := by
  intro v hv
  rw [hF.ev_comp hG]
  exact fF _ (fG _ hv)

theorem Good.exists_iterate (hF : F.Good n h) (fF : F.Free n) (e : ℕ) :
    ∃ G : Pair K, G.Good (n^e) (h^e) ∧ G.Free (n^e) ∧
      ∀ v, G.ev (n^e) v = (F.ev n)^[e] v := by
  induction e with
  | zero =>
    simp only [pow_zero, Function.iterate_zero_apply]
    let I : Pair K := ⟨X, 1⟩
    have hI (v : K × K) : I.ev 1 v = v := by
      simp [I, ev, homogen, coeff_X, coeff_one]
    exact ⟨I, ⟨monic_X, natDegree_X, by simp [I], by simp [I]⟩,
      fun v hv ↦ (hI v).trans_ne hv, hI⟩
  | succ e ih =>
    obtain ⟨G, hG, fG, evG⟩ := ih
    rw [pow_succ, pow_succ]
    refine ⟨G.comp F (n^e), hG.comp hF, fG.comp fF hG hF, fun v ↦ ?_⟩
    rw [hG.ev_comp hF, evG, Function.iterate_succ_apply]

end Field
end Pair
end BinaryCM
