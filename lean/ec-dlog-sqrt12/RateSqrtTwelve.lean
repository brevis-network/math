import ECIdentity.Rate

/-!
# The normalized time bound of the one-tape analysis

The paper charges long accesses and local node computations separately.
Two versions start from either lists of transition counts or the displayed
scan inequality and bounds on the outer and local calculations. The latter
also gives the exact natural clock. Both start with explicit hypotheses.
This file does not construct a search algorithm or verify its running time.
-/

namespace SqrtTwelveRate
open ECIdentity.Rate Filter Real
noncomputable section

def d (n : ℕ) := ⌈√12 * raw n⌉₊
def a (n : ℕ) := smallDim n
def g (n : ℕ) := ⌈(a n : ℝ) / d n⌉₊
def k (n : ℕ) := ⌈(n : ℝ) / (2 * a n)⌉₊
def A (n : ℕ) := 2 ^ k n
def B (n : ℕ) := A n ^ 2 + 1
def Y (n : ℕ) := B n ^ g n

theorem dimension (n : ℕ) :
    d n = ⌈√(12 * (n : ℝ) / Nat.clog 2 n)⌉₊ := by
  rw [d, raw, mul_div_assoc, sqrt_mul (by norm_num : (0:ℝ) ≤ 12)]

theorem tuning : Tuning d √12 := ceiling_tuning (by positivity)

theorem a_positive {n : ℕ} (hn : 1 < n) : 0 < (a n : ℝ) :=
  (sqrt_pos_of_pos (by positivity : (0:ℝ)<n)).trans_le (Nat.le_ceil _)

theorem small_bounds {n : ℕ} (hn : 1 < n) :
    (n : ℝ) / a n ≤ logb 2 (B n) ∧ logb 2 (B n) ≤ (n : ℝ) / a n + 3 := by
  have ha := a_positive hn
  have e : 2 * ((n : ℝ)/(2 * a n)) = (n : ℝ)/a n := by field_simp
  have hlo : (n : ℝ)/a n ≤ 2 * k n := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  have hhi : (k n : ℝ) < (n : ℝ)/(2 * a n) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h0 : 0 < (A n : ℝ)^2 := by unfold A; positivity
  have h1 : (1:ℝ) ≤ (A n : ℝ)^2 := by
    exact_mod_cast (show 1 ≤ (A n)^2 from Nat.one_le_pow _ _ (by unfold A; positivity))
  have hlog : logb 2 ((A n : ℝ)^2) = 2*k n := by
    simp only [A, Nat.cast_pow, Nat.cast_ofNat, logb_pow, log₂_two, mul_one]
  rw [B, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  constructor
  · rw [← hlog] at hlo
    exact hlo.trans (logb_le_logb_of_le (by norm_num) h0 (by linarith))
  · have hc := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (show (A n : ℝ)^2 + 1 ≤ 2 * (A n : ℝ)^2 by linarith)
    rw [logb_mul (by norm_num) h0.ne', log₂_two, hlog] at hc
    linarith

theorem grouped_bounds {n : ℕ} (hn : 1 < n) :
    (n : ℝ) / d n ≤ logb 2 (Y n) ∧
    logb 2 (Y n) ≤ (n : ℝ) / d n + 4 * √(n : ℝ) + 6 := by
  have ha : √(n : ℝ) ≤ (a n : ℝ) := Nat.le_ceil _
  have ha' : (a n : ℝ) < √(n : ℝ) + 1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
  have hap := a_positive hn
  have hd := tuning.dim_pos hn
  have hratio : (n : ℝ) / a n ≤ √(n : ℝ) := by
    apply (div_le_iff₀ hap).mpr
    exact (mul_self_sqrt (by positivity : 0 ≤ (n:ℝ))).symm.le.trans
      (mul_le_mul_of_nonneg_left ha (sqrt_nonneg _))
  have hAr : (a n : ℝ) / d n ≤ a n := div_le_self hap.le (by exact_mod_cast hd)
  have hprod : (a n : ℝ) / d n * ((n : ℝ) / a n) = (n : ℝ) / d n := by field_simp
  obtain ⟨hlo,hhi⟩ := small_bounds hn
  rw [Y, Nat.cast_pow, logb_pow]
  constructor
  · rw [← hprod]
    exact mul_le_mul (Nat.le_ceil _) hlo (by positivity) (by positivity)
  · calc
      _ ≤ ((a n : ℝ) / d n + 1) * ((n : ℝ) / a n + 3) :=
        mul_le_mul (Nat.ceil_lt_add_one (by positivity : 0 ≤ (a n : ℝ) / d n)).le
          hhi ((show 0 ≤ (n : ℝ) / a n by positivity).trans hlo) (by positivity)
      _ = (n : ℝ) / d n + (n : ℝ) / a n + 3 * ((a n : ℝ) / d n) + 3 := by
        rw [← hprod]
        ring
      _ ≤ _ := by linarith

theorem grouped_limit :
    Tendsto (fun n => logb 2 (Y n) / scale n) atTop (nhds (√(12:ℝ))⁻¹) := by
  have hhi := (tuning.quotient_ratio.add (sqrt_over_scale.const_mul 4)).add
    (scale_atTop.const_div_atTop 6)
  rw [mul_zero, add_zero, add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tuning.quotient_ratio hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (grouped_bounds hn).1 (sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    rw [← mul_div_assoc, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (grouped_bounds hn).2 (sqrt_nonneg _)

theorem optimum : Optimal (profile 6 (1/2) 10) √12 √12 := by
  apply profile_optimal (by positivity) (by norm_num) _ (by norm_num) (by positivity)
  all_goals rw [sq_sqrt (by norm_num)]; norm_num

theorem below_four : √(12:ℝ) < 4 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 4)]
  norm_num

def work (n : ℕ) : ℝ := twoCosts (Y n) (d n) n 6 (1/2) 10

theorem work_limit :
    Tendsto (fun n => logb 2 (work n) / scale n) atTop (nhds √12) := by
  rw [← optimum.value]
  apply twoCosts_ratio (B := Y) (d := d) (u := fun _ => 6)
    (v := fun _ => 1/2) (w := fun _ => 10) tuning _ grouped_limit
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
  exact Eventually.of_forall fun n => by unfold Y B; positivity

def total (C : ℝ) (n : ℕ) : ℝ := (2:ℝ) ^ (C * √(n:ℝ)) * work n

def outerOps (n : ℕ) : ℝ := (Y n : ℝ)^8
def scan (n : ℕ) : ℝ := (Y n : ℝ)^2
def nodes (n : ℕ) : ℝ := (Y n : ℝ)^2
def nodeTime (n : ℕ) : ℝ := (Y n : ℝ)^4 * (n:ℝ)^((d n:ℝ)/2)

/-- Only the first summand pays for scanning the stored series. -/
theorem access (n : ℕ) : outerOps n * scan n + nodes n * nodeTime n = work n := by
  have h6 (z : ℝ) : z ^ (6:ℝ) = z^6 := by
    exact_mod_cast Real.rpow_natCast z 6
  have h10 (z : ℝ) : z ^ (10:ℝ) = z^10 := by
    exact_mod_cast Real.rpow_natCast z 10
  unfold outerOps scan nodes nodeTime work twoCosts
  rw [h6, h10, show (1:ℝ)/2*(d n:ℝ) = (d n:ℝ)/2 by ring]
  ring

def overhead (C : ℝ) (n : ℕ) := (2:ℝ) ^ (C * √(n:ℝ))

/-- Account for each call by its own measured number of transitions. -/
structure Charges (n : ℕ) (C : ℝ) (time : ℕ) (globalSteps nodeSteps : List ℕ) : Prop where
  elapsed : time ≤ globalSteps.sum + nodeSteps.sum
  globalCount : (globalSteps.length : ℝ) ≤ overhead C n * outerOps n
  globalCost : ∀ j ∈ globalSteps, (j:ℝ) ≤ overhead C n * scan n
  localCount : (nodeSteps.length : ℝ) ≤ overhead C n * nodes n
  localCost : ∀ j ∈ nodeSteps, (j:ℝ) ≤ overhead C n * nodeTime n

private theorem list_time (xs : List ℕ) {a b : ℝ} (hb : 0 ≤ b)
    (hlen : (xs.length : ℝ) ≤ a) (hstep : ∀ j ∈ xs, (j:ℝ) ≤ b) :
    (xs.sum : ℝ) ≤ a * b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hlen hb)
  clear hlen
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, add_comm (_ * _)]
    exact add_le_add (hstep x List.mem_cons_self)
      (ih (fun j hj => hstep j (List.mem_cons_of_mem x hj)))

theorem Charges.total_le {n t : ℕ} {C : ℝ} {xs ys : List ℕ}
    (h : Charges n C t xs ys) : (t:ℝ) ≤ total (2*C) n := by
  have h1 := list_time (b := overhead C n * scan n) xs (by unfold overhead scan; positivity) h.globalCount h.globalCost
  have h2 := list_time (b := overhead C n * nodeTime n) ys (by unfold overhead nodeTime; positivity) h.localCount h.localCost
  have h0 : (t:ℝ) ≤ (xs.sum:ℝ) + (ys.sum:ℝ) := by exact_mod_cast h.elapsed
  refine (h0.trans (add_le_add h1 h2)).trans ?_
  rw [total, ← access, two_mul, add_mul, Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  unfold overhead
  exact le_of_eq (by ring)

theorem total_limit (C : ℝ) :
    Tendsto (fun n => logb 2 (total C n) / scale n) atTop (nhds √12) := by
  have h := (sqrt_over_scale.const_mul C).add work_limit
  rw [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp : 0 < work n := by unfold work twoCosts Y B; positivity
  have he (b : ℝ) : logb 2 ((2:ℝ)^b) = b := by
    rw [← log_div_log, log_rpow (by norm_num), mul_div_cancel_right₀ _ (by positivity)]
  rw [total, logb_mul (by positivity) hp.ne', he]
  ring

theorem field_limit (C : ℝ) :
    Tendsto (fun q => log (total C (bits q)) / lScale q) atTop (nhds √12) :=
  log_field_ratio (total_limit C)

theorem upper_bound {time : ℕ → ℕ} {C ε : ℝ}
    (hcost : ∀ᶠ q in atTop, (time q : ℝ) ≤ total C (bits q))
    (hε : 0 < ε) :
    ∀ᶠ q in atTop, (time q : ℝ) ≤ exp ((√12 + ε) * lScale q) :=
  transfer (total_limit C) hcost hε

/-- Section 10 supplies the premise. No algorithm is assumed to have
a normalized limit for its actual, possibly shorter running time. -/
theorem from_count {time : ℕ → ℕ} {C ε : ℝ}
    (hcost : ∀ᶠ q in atTop, ∃ xs ys, Charges (bits q) C (time q) xs ys)
    (hε : 0 < ε) :
    ∀ᶠ q in atTop, (time q : ℝ) ≤ exp ((√12 + ε) * lScale q) := by
  apply upper_bound (C := 2*C) _ hε
  filter_upwards [hcost] with q hq
  obtain ⟨_,_,hc⟩ := hq
  exact hc.total_le

/-- The explicit scan inequality and the five stage bounds of Section 10.
Choose C at least 4 by increasing the common upper allowance if necessary.
The polynomial in the record width has already been bounded by overhead C n. -/
structure Schedule (n : ℕ) (C : ℝ) (time G S N L S₀ : ℕ) : Prop where
  base : 4 ≤ C
  globalOps : (G:ℝ) ≤ overhead C n * outerOps n
  globalSpace : (S:ℝ) ≤ overhead C n * scan n
  calls : (N:ℝ) ≤ overhead C n * nodes n
  localOps : (L:ℝ) ≤ overhead C n * nodeTime n
  localSpace : (S₀:ℝ) ≤ overhead C n
  elapsed : (time:ℝ) ≤ overhead C n *
    (((G:ℝ) + N + 1) * (1 + (S:ℝ) + S₀) + N * ((L:ℝ) + 1) * (1 + (S₀:ℝ)))

private theorem scan_algebra {u v w H G S N L A : ℝ}
    (hH : 16 ≤ H) (hu : v ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hG : G ≤ H * u) (hS : S ≤ H * v) (hN : N ≤ H * v)
    (hL : L ≤ H * w) (hA : A ≤ H)
    (s : 0 ≤ S) (l : 0 ≤ L) (a₀ : 0 ≤ A) :
    H * ((G + N + 1) * (1 + S + A) + N * (L + 1) * (1 + A)) ≤
    H^5 * (u * v + v * w) := by
  have h₀ : 1 ≤ H := by linarith
  have h₁ : H ≤ H*v := le_mul_of_one_le_right (by linarith) hv
  have h₂ : H*v ≤ H*u := mul_le_mul_of_nonneg_left hu (by linarith)
  have h₃ : H ≤ H*w := le_mul_of_one_le_right (by linarith) hw
  have hpos : 0 ≤ H := by linarith
  have vu : 0 ≤ v := by linarith
  have uu : 0 ≤ u := by linarith
  have wu : 0 ≤ w := by linarith
  have h₄ : 9 * H^3 ≤ H^5 := by
    have hsq : 9 ≤ H^2 := by nlinarith
    simpa only [← pow_add] using mul_le_mul_of_nonneg_right hsq (pow_nonneg hpos 3)
  have h₅ : 4 * H^4 ≤ H^5 := by
    have hh := mul_le_mul_of_nonneg_right (show 4 ≤ H by linarith) (pow_nonneg hpos 4)
    simpa only [show H^5 = H * H^4 by ring] using hh
  calc
    _ ≤ H * ((3 * H * u) * (3 * H * v) + (H * v) * (2 * H * w) * (2 * H)) := by
      have hb : G + N + 1 ≤ 3 * H * u := by linarith
      have hc : 1 + S + A ≤ 3 * H * v := by linarith
      have hd : L + 1 ≤ 2 * H * w := by linarith
      have he : 1 + A ≤ 2 * H := by linarith
      gcongr
    _ = 9 * H^3 * (u*v) + 4 * H^4 * (v*w) := by ring
    _ ≤ H^5 * (u * v + v * w) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right h₄ (by positivity))
        (mul_le_mul_of_nonneg_right h₅ (by positivity))

theorem Schedule.total_le {n t G S N L A : ℕ} {C : ℝ}
    (hn : 1 < n) (h : Schedule n C t G S N L A) : (t : ℝ) ≤ total (5*C) n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn.le
  have hY : 1 ≤ (Y n : ℝ) := by
    exact_mod_cast (show 1 ≤ Y n from Nat.one_le_pow _ _ (by unfold B; omega))
  have hH : 16 ≤ overhead C n := by
    have hc : (4:ℝ) ≤ C * √(n:ℝ) :=
      h.base.trans (le_mul_of_one_le_right (by linarith [h.base]) (one_le_sqrt.mpr hn'))
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hc)
    norm_num
  have hnode : 1 ≤ nodeTime n :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hY) (one_le_rpow hn' (by positivity))
  have houter : nodes n ≤ outerOps n := pow_le_pow_right₀ hY (by decide : 2 ≤ 8)
  have hv : 1 ≤ nodes n := one_le_pow₀ hY
  have eq : (overhead C n)^5 = (2:ℝ)^((5*C) * √(n:ℝ)) := by
    rw [overhead, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
    ring_nf
  rw [total, ← eq, ← access]
  exact h.elapsed.trans (scan_algebra hH houter hv hnode h.globalOps h.globalSpace
    h.calls h.localOps h.localSpace (by positivity) (by positivity) (by positivity))

/-- The clock dominates every input size, including the finite initial range. -/
def clock (time : ℕ → ℕ) (q : ℕ) : ℕ :=
  max (time q) ⌈exp (√12 * lScale q)⌉₊

private theorem growth : Tendsto lScale atTop atTop := by
  have hx : Tendsto (fun q : ℕ => log q) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_sqrt_atTop.comp (hx.atTop_mul_atTop₀ (tendsto_log_atTop.comp hx))

theorem clock_bound {time : ℕ → ℕ} {C : ℝ}
    (hcost : ∀ᶠ q in atTop, ∃ G S N L A, Schedule (bits q) C (time q) G S N L A)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q in atTop, (clock time q : ℝ) ≤ exp ((√12 + ε) * lScale q) := by
  have ht := upper_bound (time := time) (C := 5*C) (by
    filter_upwards [hcost] with q hq
    obtain ⟨_, _, _, _, _, h⟩ := hq
    exact h.total_le (bits_gt_one q)) hε
  have hlarge := (growth.const_mul_atTop hε).eventually (eventually_ge_atTop (log 2))
  filter_upwards [ht, hlarge] with q hq he
  rw [clock, Nat.cast_max]
  refine max_le hq ?_
  have hs : 0 ≤ lScale q := sqrt_nonneg _
  have h1 : 1 ≤ exp (√12 * lScale q) := Real.one_le_exp (by positivity)
  have h2 : 2 ≤ exp (ε * lScale q) := (log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mp he
  rw [add_mul, exp_add]
  refine (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_
  exact (show exp (√12 * lScale q) + 1 ≤ exp (√12 * lScale q) * 2 by linarith).trans
    (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)

/-- Both clauses of the clock predicate, plus domination of actual time.
No trace of a specific search machine is postulated by this conclusion. -/
theorem exact_clock {time : ℕ → ℕ} {C : ℝ}
    (hcost : ∀ᶠ q in atTop, ∃ G S N L A, Schedule (bits q) C (time q) G S N L A) :
    (∀ q, time q ≤ clock time q) ∧
    Tendsto (fun q => log (clock time q) / lScale q) atTop (nhds √12) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop,
      (clock time q : ℝ) ≤ exp ((√12 + ε) * lScale q) := by
  have hlow (q : ℕ) : exp (√12 * lScale q) ≤ (clock time q : ℝ) := by
    rw [clock, Nat.cast_max]
    exact (Nat.le_ceil _).trans (le_max_right _ _)
  have hp (q : ℕ) := (exp_pos _).trans_le (hlow q)
  have hscale : ∀ᶠ q in atTop, 0 < lScale q :=
    growth.eventually (eventually_gt_atTop 0)
  refine ⟨fun _ => le_max_left _ _, tendsto_order.mpr ⟨?_, ?_⟩, clock_bound hcost⟩
  · intro z hz
    filter_upwards [hscale] with q hq
    exact hz.trans_le ((le_div_iff₀ hq).mpr ((le_log_iff_exp_le (hp q)).mpr (hlow q)))
  · intro z hz
    have he : 0 < (z - √12) / 2 := by linarith
    filter_upwards [hscale, clock_bound hcost _ he] with q hq hc
    exact ((div_le_iff₀ hq).mpr ((log_le_iff_le_exp (hp q)).mpr hc)).trans_lt (by linarith)

end
end SqrtTwelveRate

#print axioms SqrtTwelveRate.dimension
#print axioms SqrtTwelveRate.grouped_limit
#print axioms SqrtTwelveRate.access
#print axioms SqrtTwelveRate.Charges.total_le
#print axioms SqrtTwelveRate.from_count
#print axioms SqrtTwelveRate.Schedule.total_le
#print axioms SqrtTwelveRate.exact_clock
#print axioms SqrtTwelveRate.field_limit
#print axioms SqrtTwelveRate.optimum
#print axioms SqrtTwelveRate.below_four
