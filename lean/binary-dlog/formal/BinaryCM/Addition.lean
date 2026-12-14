import BinaryCM.ODE

/-!
# Addition on a complex period lattice

Keep the sum `c` fixed and move the two parameters as `t` and `c - t`.
The derivative of the secant slope is the difference of the abscissae.
The resulting candidate for the abscissa of the sum is locally constant.
After clearing the denominator and the pole at zero, the identity theorem
allows us to determine this constant by substitution at zero.
-/

noncomputable section
namespace BinaryCM

open Filter PeriodPair
open scoped Topology

variable (L : PeriodPair)

private def secantX (c t : ℂ) : ℂ :=
  ((y L t - y L (c - t)) / (x L t - x L (c - t))) ^ 2 - x L t - x L (c - t)

/-- The equation `secantX L c t = k`, multiplied by
`t^4 * (x L t - x L (c - t))^2` and simplified using the cubic. -/
private def cleared (c k t : ℂ) : ℂ :=
  let u := x L (c - t)
  let v := y L (c - t)
  let p := t ^ 2 * ℘[L - (0 : ℂ)] t + 1
  let q := t ^ 3 * ℘'[L - (0 : ℂ)] t / 2 - 1
  (u - k) * p ^ 2 + t ^ 2 * (u ^ 2 + 2 * k * u + A L) * p -
    2 * t * q * v + t ^ 4 * (A L * u + 2 * B L - k * u ^ 2)

private lemma cleared_eq_zero_aux {X Y U V a b k : ℂ} (t : ℂ)
    (hY : Y ^ 2 = X ^ 3 + a * X + b) (hV : V ^ 2 = U ^ 3 + a * U + b)
    (hne : X ≠ U) (hk : ((Y - V) / (X - U)) ^ 2 - X - U = k) :
    (U - k) * (t ^ 2 * X) ^ 2 + t ^ 2 * (U ^ 2 + 2 * k * U + a) * (t ^ 2 * X) -
      2 * t * (t ^ 3 * Y) * V + t ^ 4 * (a * U + 2 * b - k * U ^ 2) = 0 := by
  have h : (Y - V) ^ 2 = (k + U + X) * (X - U) ^ 2 := by
    rw [← div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne)), ← div_pow]
    linear_combination hk
  linear_combination t ^ 4 * (h - hY - hV)

private lemma cleared_eq_zero {c k t : ℂ} (ht : t ∉ L.lattice) (hu : c - t ∉ L.lattice)
    (hne : x L t ≠ x L (c - t)) (hk : secantX L c t = k) : cleared L c k t = 0 := by
  have ht₀ : t ≠ 0 := fun h ↦ ht (h ▸ zero_mem _)
  have hp : t ^ 2 * ℘[L - (0 : ℂ)] t + 1 = t ^ 2 * x L t := by
    have he := L.weierstrassPExcept_def 0 t
    simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, zero_sub] at he
    rw [he, x]
    field_simp
    ring
  have hq : t ^ 3 * ℘'[L - (0 : ℂ)] t / 2 - 1 = t ^ 3 * y L t := by
    have he := L.derivWeierstrassPExcept_def 0 t
    simp only [ZeroMemClass.coe_zero, sub_zero] at he
    rw [he, y]
    field_simp
    ring
  simp only [cleared, hp, hq]
  exact cleared_eq_zero_aux t (y_sq L ht) (y_sq L hu) hne hk

private def regularSet (c : ℂ) : Set ℂ :=
  ((↑L.lattice \ ({0} : Set ℂ)) ∪ ((c - ·) ⁻¹' (↑L.lattice : Set ℂ)))ᶜ

private lemma regularSet_preconnected (c : ℂ) : IsPreconnected (regularSet L c) := by
  have hct : (↑L.lattice : Set ℂ).Countable := countable_of_Lindelof_of_discrete (X := L.lattice)
  exact (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
    ((hct.mono Set.sdiff_subset).union (hct.preimage sub_right_injective))).isPreconnected

private lemma analyticOnNhd_cleared (c k : ℂ) :
    AnalyticOnNhd ℂ (cleared L c k) (regularSet L c) := by
  intro t ht
  have ht₁ : t ∈ (↑L.lattice \ ({0} : Set ℂ))ᶜ := fun h ↦ ht (.inl h)
  have ht₂ : c - t ∉ L.lattice := fun h ↦ ht (.inr h)
  have hp := L.analyticOnNhd_weierstrassPExcept 0 t ht₁
  have hq := L.analyticOnNhd_derivWeierstrassPExcept 0 t ht₁
  have hu := L.analyticOnNhd_weierstrassP (c - t) ht₂
  have hv := L.analyticOnNhd_derivWeierstrassP (c - t) ht₂
  unfold cleared x y
  dsimp only
  fun_prop (disch := norm_num)

private lemma local_const_of_deriv_zero {f : ℂ → ℂ} {z : ℂ}
    (h : ∀ᶠ t in 𝓝 z, HasDerivAt f 0 t) : f =ᶠ[𝓝 z] fun _ ↦ f z := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds z hr] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
    (fun _ h' ↦ (hball h').differentiableAt.differentiableWithinAt)
    (fun _ h' ↦ (hball h').deriv) ht (Metric.mem_ball_self hr)

private lemma secant_near {c z : ℂ} (hz : z ∉ L.lattice) (hw : c - z ∉ L.lattice)
    (hne : x L z ≠ x L (c - z)) :
    ∀ᶠ t in 𝓝 z, t ∉ L.lattice ∧ c - t ∉ L.lattice ∧ x L t ≠ x L (c - t) := by
  have hz' : ContinuousAt (x L) z := (L.analyticOnNhd_weierstrassP z hz).continuousAt
  have hw' : ContinuousAt (x L) (c - z) :=
    (L.analyticOnNhd_weierstrassP (c - z) hw).continuousAt
  have hsub : ContinuousAt (fun t : ℂ ↦ c - t) z := by fun_prop
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
    hsub.preimage_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hw),
    (hz'.sub (hw'.comp hsub)).eventually_ne (sub_ne_zero.mpr hne)] with t ht hu h
  exact ⟨ht, hu, sub_ne_zero.mp h⟩

private lemma sum_notMem_of_x_ne {z w : ℂ} (hne : x L z ≠ x L w) : z + w ∉ L.lattice := by
  intro h
  apply hne
  have e := L.weierstrassP_add_coe (-w) ⟨z + w, h⟩
  simpa [x, add_comm z w] using e

private lemma moving_slope_derivative {X Y U V a b : ℂ}
    (hY : Y ^ 2 = X ^ 3 + a * X + b) (hV : V ^ 2 = U ^ 3 + a * U + b)
    (hne : X ≠ U) :
    ((3 * X ^ 2 + a - (3 * U ^ 2 + a) * (-1)) * (X - U) -
      (Y - V) * (2 * Y - 2 * V * (-1))) / (X - U) ^ 2 = X - U := by
  rw [div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne))]
  linear_combination -2 * hY + 2 * hV

private lemma fixed_slope_derivative {X Y U V a b : ℂ}
    (hY : Y ^ 2 = X ^ 3 + a * X + b) (hV : V ^ 2 = U ^ 3 + a * U + b)
    (hne : X ≠ U) :
    ((3 * X ^ 2 + a) * (X - U) - (Y - V) * (2 * Y)) / (X - U) ^ 2 =
      X - (((Y - V) / (X - U)) ^ 2 - X - U) := by
  field_simp [sub_ne_zero.mpr hne]
  linear_combination -hY + hV

private lemma hasDerivAt_secantX {c t : ℂ} (ht : t ∉ L.lattice) (hu : c - t ∉ L.lattice)
    (hne : x L t ≠ x L (c - t)) : HasDerivAt (secantX L c) 0 t := by
  have hx := hasDerivAt_x L ht
  have hy := hasDerivAt_y L ht
  have hd : HasDerivAt (fun u : ℂ ↦ c - u) (-1) t := (hasDerivAt_id' t).const_sub c
  have h₁ := (hasDerivAt_x L hu).comp t hd
  have h₂ := (hasDerivAt_y L hu).comp t hd
  have hs : HasDerivAt (fun u ↦ (y L u - y L (c - u)) / (x L u - x L (c - u)))
      (x L t - x L (c - t)) t := by
    convert! (hy.sub h₂).div (hx.sub h₁) (sub_ne_zero.mpr hne) using 1
    exact (moving_slope_derivative (y_sq L ht) (y_sq L hu) hne).symm
  convert! (((hs.pow 2).sub hx).sub h₁) using 1
  norm_num
  field_simp [sub_ne_zero.mpr hne]
  ring

private lemma x_eq_secantX {c z : ℂ} (hc : c ∉ L.lattice) (hz : z ∉ L.lattice)
    (hw : c - z ∉ L.lattice) (hne : x L z ≠ x L (c - z)) : x L c = secantX L c z := by
  have hn := secant_near L hz hw hne
  have hconst := local_const_of_deriv_zero (f := secantX L c)
    (hn.mono fun _ h ↦ hasDerivAt_secantX L h.1 h.2.1 h.2.2)
  have hvanish : cleared L c (secantX L c z) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [hn, hconst] with t ht he
    exact cleared_eq_zero L ht.1 ht.2.1 ht.2.2 he
  have hz' : z ∈ regularSet L c := by simp [regularSet, hz, hw]
  have h₀ : (0 : ℂ) ∈ regularSet L c := by simp [regularSet, hc]
  have he := (analyticOnNhd_cleared L c (secantX L c z)).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (regularSet_preconnected L c) hz' hvanish h₀
  simpa [cleared, sub_eq_zero] using he

/-- The chord formula for the abscissa in the short model. -/
theorem x_add {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hne : x L z ≠ x L w) :
    x L (z + w) = ((y L z - y L w) / (x L z - x L w)) ^ 2 - x L z - x L w := by
  have he : z + w - z = w := by abel
  simpa only [secantX, he] using x_eq_secantX L (sum_notMem_of_x_ne L hne) hz
    (by rwa [he]) (by rwa [he])

/-- The addition formula for the Weierstrass function away from the diagonal. -/
theorem wp_add {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hne : ℘[L] z ≠ ℘[L] w) :
    ℘[L] (z + w) =
      ((℘'[L] z - ℘'[L] w) / (2 * (℘[L] z - ℘[L] w))) ^ 2 - ℘[L] z - ℘[L] w := by
  simpa only [x, y, ← sub_div, div_div] using x_add L hz hw hne

/-- The derivative of the chord slope with the second parameter held fixed. -/
theorem hasDerivAt_slope {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hne : x L z ≠ x L w) :
    HasDerivAt (fun u ↦ (y L u - y L w) / (x L u - x L w)) (x L z - x L (z + w)) z := by
  rw [x_add L hz hw hne, ← fixed_slope_derivative (y_sq L hz) (y_sq L hw) hne]
  exact ((hasDerivAt_y L hz).sub_const (y L w)).div
    ((hasDerivAt_x L hz).sub_const (x L w)) (sub_ne_zero.mpr hne)

end BinaryCM
