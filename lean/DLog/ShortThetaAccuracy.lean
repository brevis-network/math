import DLog.ShortThetaCore

/-!
# Rational extraction with a certified denominator

The accuracy budget pays for canceling the constant term and dividing by
the first Gaussian weight. Each point in the short filter then uses one
additional unit-modulus factor.
-/

namespace DLog.ShortTheta

open Finset Matrix
open DLog.BallTheta (Oracle Correct)
open DLog.RationalInput (value)
open DLog.Precision (eps eps_pos eps_anti eps_le_one)
open DLog.DuplicationTable (Pair eps_add)
open DLog.BallPhase (Task)

variable {O : Oracle} {b : ℕ}

theorem work_le (b : ℕ) : eps (work b) ≤ z b * eps (22 * b + 8) := by
  have h := mul_le_mul_of_nonneg_right (z_lower b) (eps_pos (22 * b + 8)).le
  simpa only [eps, work, pow_add] using h

theorem node_error (b : ℕ) : |z b - (node b : ℝ)| ≤ eps (work b) := by
  have h := DuplicationTable.factor_error (work b)
    (by positivity : 0 ≤ (step b : ℚ) ^ 2)
  rw [Rat.cast_pow, Rat.cast_natCast] at h
  exact h

theorem node_lower (b : ℕ) : z b / 2 ≤ (node b : ℝ) := by
  have h := (abs_le.mp (node_error b)).2.trans (work_le b)
  rw [eps_add] at h
  have h' := mul_le_mul_of_nonneg_left (eps_le_one (22 * b)) (z_pos b).le
  linarith only [h, h', z_pos b]

theorem node_pos (b : ℕ) : 0 < node b :=
  Rat.cast_pos.mp ((half_pos (z_pos b)).trans_le (node_lower b))

theorem response_error (ho : Correct O) (b : ℕ) (u : ℚ) :
    ‖value (response O b u) - theta b u‖ ≤ eps (work b) :=
  ho 1 (basis b) (basis_det b) 0 (freq b u) (work b)

theorem value_extract (w : Pair) (q : ℚ) :
    value (extract q w) = 1 + (value w - 1) / ((q : ℝ) : ℂ) := by
  rw [Complex.div_ofReal]
  apply Complex.ext <;> simp [extract, DuplicationTable.quotient, value]

private theorem residual_approx (ho : Correct O) (hb : 0 < b) (u : ℚ) :
    ‖value (response O b u) - (1 + ((node b : ℝ) : ℂ) * (low u - 1))‖ ≤
      z b / 2 * eps (22 * b) := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (value (response O b u)) (theta b u)
    (1 + ((node b : ℝ) : ℂ) * (low u - 1))
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (theta b u)
    (1 + (z b : ℂ) * (low u - 1)) (1 + ((node b : ℝ) : ℂ) * (low u - 1))
  have hz : ‖low u - 1‖ ≤ 4 := by
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [low_norm u])
  have he : ‖(1 + (z b : ℂ) * (low u - 1)) -
      (1 + ((node b : ℝ) : ℂ) * (low u - 1))‖ ≤ eps (work b) * 4 := by
    rw [add_sub_add_left_eq_sub, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (node_error b) hz (norm_nonneg _) (eps_pos _).le
  refine h₁.trans ((add_le_add (response_error ho b u)
    (h₂.trans (add_le_add (residual hb u) he))).trans ?_)
  have hw := work_le b
  rw [eps_add (22 * b)] at hw ⊢
  linarith only [hw, mul_nonneg (z_pos b).le (eps_pos (22 * b)).le]

theorem extract_error (ho : Correct O) (hb : 0 < b) (u : ℚ) :
    ‖value (extract (node b) (response O b u)) - low u‖ ≤ eps (22 * b) := by
  have hp : 0 < (node b : ℝ) := Rat.cast_pos.mpr (node_pos b)
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [value_extract, show 1 + (value (response O b u) - 1) / ((node b : ℝ) : ℂ) - low u =
      (value (response O b u) - (1 + ((node b : ℝ) : ℂ) * (low u - 1))) /
        ((node b : ℝ) : ℂ) by field_simp; ring,
    norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_le_iff₀ hp, mul_comm _ (node b : ℝ)]
  exact (residual_approx ho hb u).trans (mul_le_mul_of_nonneg_right (node_lower b) (eps_pos _).le)

theorem entry_error (ho : Correct O) (hb : 0 < b) (u v : ℚ) :
    ‖value (entry O b (node b) u v) - Poisson.e (v : ℝ) * low u‖ ≤ eps (21 * b) := by
  have he := extract_error ho hb u
  have hh : ‖value (extract (node b) (response O b u))‖ ≤ 4 := by
    have h := norm_sub_le_norm_sub_add_norm_sub (value (extract (node b) (response O b u)))
      (low u) 0
    rw [sub_zero, sub_zero] at h
    linarith only [h, he, eps_le_one (22 * b), low_norm u]
  have hu : ‖Poisson.e (v : ℝ) - value (DuplicationTable.unit (22 * b + 2) v)‖ ≤
      eps (22 * b + 2) := by
    simpa only [Poisson.e, Complex.ofReal_ratCast] using DuplicationTable.unit_error (22 * b + 2) v
  rw [entry, Exponentials.value_mul, norm_sub_rev]
  rw [norm_sub_rev] at he
  refine (Precision.mul_error (Poisson.norm_e _).le hh hu he).trans ?_
  rw [eps_add]
  have hs : (2 : ℝ) ^ 1 * eps (22 * b) ≤ eps (21 * b) :=
    Precision.scale_eps_le (by omega)
  linarith only [hs]

/-- Reordering the finite ball and filter sums leaves one slope and one
linear phase for each filter point. -/
theorem target_eq (T : Task) (hk : T.k = 1) (hN : T.N = 1) :
    T.target = ∑ y ∈ T.filterBox, Poisson.e (linear T y : ℝ) * low (slope T y) := by
  rcases T with ⟨k, d, N, b, z, L, A, c⟩
  dsimp only at hk hN
  subst k
  subst N
  rw [Task.target, Task.domain, sum_product, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [low, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [phase, ← Poisson.e_add]
  simp only [linear, slope, Poisson.e, BallPhase.turn, dotProduct, Fin.sum_univ_one,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ratCast,
    Complex.ofReal_intCast, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
  congr 2
  ring

theorem close (ho : Correct O) {T : Task} (ht : T.Valid) (hk : T.k = 1) (hN : T.N = 1) :
    BallFourier.Close (BallFourier.interpret (evaluate O)) T := by
  rw [BallFourier.Close, BallFourier.interpret, evaluate, BallReference.value_sum,
    target_eq T hk hN]
  exact Precision.sum_error_le (n := 21 * T.b) (m := 20 * T.b) _ _ _ ht.box
    (fun _ _ => entry_error ho ht.bits _ _) (by omega)

variable {p r : ℕ}

/-- Only the nonempty pivots occur in the weighted inversion. -/
theorem local_accuracy [Fact p.Prime] [Fact r.Prime] (ho : Correct O)
    (Q : BallCRT.Query p) (hf : Q.Fits) (hk : Q.k = 1) (hN : Q.N = 1) :
    BallFourier.Local Q r (BallFourier.interpret (evaluate O)) := by
  intro j hj t _
  exact close ho (BallPhase.Data.task_valid Q (BallPhase.prepare Q r) hf
    (by omega) (by omega) hj t) hk hN

theorem residue_modEq [Fact p.Prime] [Fact r.Prime] (ho : Correct O)
    (Q : BallCRT.Query p) (hf : Q.Fits) (hk : Q.k = 1) (hN : Q.N = 1) (hv : Q.Valid r) :
    residue O Q r ≡ Q.lift [MOD r] := by
  rw [residue, BallShared.residue_eq]
  exact BallFourier.residue_modEq Q hf hv (local_accuracy ho Q hf hk hN)

theorem residue_eq_mod [Fact p.Prime] [Fact r.Prime] (ho : Correct O)
    (Q : BallCRT.Query p) (hf : Q.Fits) (hk : Q.k = 1) (hN : Q.N = 1) (hv : Q.Valid r) :
    residue O Q r = Q.lift % r := by
  have h : residue O Q r % r = Q.lift % r := residue_modEq ho Q hf hk hN hv
  exact (Nat.mod_eq_of_lt (show residue O Q r < r from ZMod.val_lt _)).symm.trans h

/-- The selected moduli may be any distinct valid primes with sufficient
product. The integer lift is used only in the proof. -/
theorem count_eq [Fact p.Prime] (ho : Correct O) (Q : BallCRT.Query p)
    (hf : Q.Fits) (hk : Q.k = 1) (hN : Q.N = 1) {rs : List ℕ}
    (hn : rs.Nodup) (hv : ∀ r ∈ rs, r.Prime ∧ Q.Valid r)
    (hgap : 4 * Q.lift < ∏ r ∈ rs.toFinset, r) :
    count O Q rs = (BallSearch.count Q.g Q.B Q.C Q.k Q.N Q.h : ZMod p) := by
  have hc : Set.Pairwise (↑rs.toFinset : Set ℕ) Nat.Coprime :=
    fun _ hi _ hj hne => (Nat.coprime_primes
      (hv _ (List.mem_toFinset.mp hi)).1 (hv _ (List.mem_toFinset.mp hj)).1).mpr hne
  have hb (r : ℕ) (hr : r ∈ rs) : residue O Q r ≡ Q.lift [MOD r] := by
    let _ : Fact r.Prime := ⟨(hv r hr).1⟩
    exact residue_modEq ho Q hf hk hN (hv r hr).2
  have hp : 0 < Recover.scale rs.length := by unfold Recover.scale; positivity
  have hprec : 8 * rs.length ≤ Recover.scale rs.length := Nat.le_pow_clog (by decide) _
  rw [count, CRT.stream_eq_mod (r := id) p hn hc hgap hb hp hprec, ZMod.natCast_mod,
    BallCRT.Query.lift]
  exact BallLift.lift_normalized Q.g Q.h Q.C hf.digits hf.radius

end DLog.ShortTheta
