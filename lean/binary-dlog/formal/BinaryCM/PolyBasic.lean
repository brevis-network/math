import BinaryCM.Base

/-! Evaluation in homogeneous coordinates, including change of the coefficient ring. -/

noncomputable section
namespace BinaryCM

open Polynomial

variable {K L : Type*} [CommRing K] [CommRing L] {n : ℕ} {p : K[X]}

theorem homogen_map (f : K →+* L) (n : ℕ) (p : K[X]) (v : K × K) :
    homogen n (p.map f) (f v.1, f v.2) = f (homogen n p v) := by
  simp only [homogen, coeff_map, map_sum, map_mul, map_pow]

theorem homogen_smul (n : ℕ) (p : K[X]) (c : K) (v : K × K) :
    homogen n p (c • v) = c^n * homogen n p v := by
  simp only [homogen, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : c^n = c^i * c^(n-i) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [h]
  ac_rfl

theorem homogen_C_mul (n : ℕ) (p : K[X]) (c : K) (v : K × K) :
    homogen n (C c * p) v = c * homogen n p v := by
  simp only [homogen, coeff_C_mul, Finset.mul_sum, mul_assoc]

theorem homogen_C (n : ℕ) (c : K) (v : K × K) :
    homogen n (C c) v = c * v.2^n := by
  unfold homogen
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi
    simp [coeff_C, hi]

theorem homogen_one (hp : p.natDegree ≤ n) (x : K) :
    homogen n p (x, 1) = p.eval x := by
  simp only [homogen, one_pow, mul_one, eval_eq_sum_range' (Nat.lt_succ_of_le hp) x]

theorem homogen_inf (n : ℕ) (p : K[X]) : homogen n p (1, 0) = p.coeff n := by
  unfold homogen
  rw [Finset.sum_eq_single_of_mem n (by simp)]
  · simp
  · intro i hi hne
    have h : n - i ≠ 0 := Nat.ne_of_gt
      (Nat.sub_pos_of_lt (lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hne))
    simp [zero_pow h]

theorem homogen_eval (n : ℕ) (p : K[X]) (v : K[X] × K[X]) (x : K) :
    (homogen n (p.map C) v).eval x = homogen n p (v.1.eval x, v.2.eval x) := by
  simp only [homogen, eval_finsetSum, eval_mul, eval_pow, coeff_map, eval_C]

namespace Pair

variable {F : Pair K} {h : K}

theorem ev_map (F : Pair K) (f : K →+* L) (n : ℕ) (v : K × K) :
    (F.map f).ev n (f v.1, f v.2) = (f (F.ev n v).1, f (F.ev n v).2) := by
  simp only [ev, map, homogen_map]

theorem ev_smul (F : Pair K) (n : ℕ) (c : K) (v : K × K) :
    F.ev n (c • v) = c^n • F.ev n v := by
  simp only [ev, homogen_smul, Prod.smul_mk, smul_eq_mul]

theorem ev_one (hp : F.p.natDegree ≤ n) (hd : F.d.natDegree ≤ n) (x : K) :
    F.ev n (x, 1) = (F.p.eval x, F.d.eval x) := by
  rw [ev, homogen_one hp, homogen_one hd]

theorem ev_inf (F : Pair K) (n : ℕ) :
    F.ev n (1, 0) = (F.p.coeff n, F.d.coeff n) := by
  rw [ev, homogen_inf, homogen_inf]

namespace Good

theorem pos (hF : F.Good n h) : 0 < n :=
  Nat.zero_lt_of_lt hF.2.2.1

theorem coeff_p (hF : F.Good n h) : F.p.coeff n = 1 :=
  hF.2.1 ▸ hF.1.coeff_natDegree

theorem coeff_d (hF : F.Good n h) : F.d.coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt hF.2.2.1

theorem ev_one (hF : F.Good n h) (x : K) :
    F.ev n (x, 1) = (F.p.eval x, F.d.eval x) :=
  Pair.ev_one hF.2.1.le hF.2.2.1.le x

theorem ev_inf (hF : F.Good n h) : F.ev n (1, 0) = (1, 0) := by
  rw [Pair.ev_inf, hF.coeff_p, hF.coeff_d]

theorem map [Nontrivial L] (hF : F.Good n h) (f : K →+* L) :
    (F.map f).Good n (f h) := by
  refine ⟨hF.1.map f, (hF.1.natDegree_map f).trans hF.2.1,
    lt_of_le_of_lt natDegree_map_le hF.2.2.1, ?_⟩
  rw [Pair.map]
  exact (coeff_map f _).trans (congrArg f hF.2.2.2)

theorem of_map {f : K →+* L} (hF : (F.map f).Good n (f h))
    (hf : Function.Injective f) : F.Good n h := by
  simp only [Pair.map, Good, natDegree_map_eq_of_injective hf, coeff_map] at hF
  exact ⟨monic_of_injective hf hF.1, hF.2.1, hF.2.2.1, hf hF.2.2.2⟩

end Good
end Pair
end BinaryCM
