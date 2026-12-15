import ECIdentity.Rate

/-!
# Asymptotics of the cost bound with the recursive window lemma

The algorithmic bit-cost and base growth are explicit hypotheses.
Optimality refers only to the displayed upper bound.
-/

open Real Filter Topology
open ECIdentity.Rate

namespace ECIdentity.WindowCost

noncomputable section

theorem general_case {R : ℝ} (hR : R ≤ 12) :
    Optimal (profile 6 (1/2) R) (√12) (√12) := by
  apply profile_optimal (by positivity) (by norm_num) _ (by linarith) (by positivity)
  all_goals rw [sq_sqrt (by norm_num)]; norm_num

theorem small_characteristic {R : ℝ} (hR : R ≤ 6) :
    Optimal (profile 3 (1/2) R) (√6) (√6) := by
  apply profile_optimal (by positivity) (by norm_num) _ (by linarith) (by positivity)
  all_goals rw [sq_sqrt (by norm_num)]; norm_num

theorem first_target : √12 < (4 : ℝ) := by
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 12 by norm_num)]

theorem smaller : √6 < √12 := by
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem cost_to_L {time d Y : ℕ → ℕ} {P R t δ : ℝ} {p v w : ℕ → ℝ}
    (hop : Optimal (profile P (1/2) R) t t)
    (hd : Tuning d t) (hpos : ∀ᶠ n in atTop, 0 < Y n)
    (hY : Tendsto (fun n => logb 2 (Y n) / scale n) atTop (𝓝 t⁻¹))
    (hp : Tendsto p atTop (𝓝 P)) (hv : Tendsto v atTop (𝓝 (1/2)))
    (hw : Tendsto w atTop (𝓝 R))
    (hcost : ∀ᶠ q in atTop, (time q : ℝ) ≤
      twoCosts (Y (bits q)) (d (bits q)) (bits q)
        (p (bits q)) (v (bits q)) (w (bits q))) (hδ : 0 < δ) :
    ∀ᶠ q in atTop, (time q : ℝ) ≤ exp ((t + δ) * lScale q) := by
  have h := twoCosts_ratio hd hpos hY hp hv hw
  rw [hop.value] at h
  exact transfer h hcost hδ

theorem general_target {time d Y : ℕ → ℕ} {R : ℝ} {p v w : ℕ → ℝ}
    (hR : R ≤ 12) (hd : Tuning d (√12))
    (hpos : ∀ᶠ n in atTop, 0 < Y n)
    (hY : Tendsto (fun n => logb 2 (Y n) / scale n) atTop (𝓝 (√12)⁻¹))
    (hp : Tendsto p atTop (𝓝 6)) (hv : Tendsto v atTop (𝓝 (1/2)))
    (hw : Tendsto w atTop (𝓝 R))
    (hcost : ∀ᶠ q in atTop, (time q : ℝ) ≤
      twoCosts (Y (bits q)) (d (bits q)) (bits q)
        (p (bits q)) (v (bits q)) (w (bits q))) :
    ∀ᶠ q in atTop, (time q : ℝ) ≤ exp (4 * lScale q) := by
  have lim := cost_to_L (general_case hR) hd hpos hY hp hv hw hcost (sub_pos.mpr first_target)
  rwa [add_sub_cancel] at lim

end

#print axioms general_case
#print axioms small_characteristic
#print axioms first_target
#print axioms smaller
#print axioms cost_to_L
#print axioms general_target

end ECIdentity.WindowCost
