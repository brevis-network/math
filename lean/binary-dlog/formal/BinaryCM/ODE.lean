import BinaryCM.Periods

/-!
# Differential equations and fibres of the Weierstrass function

The differential equation for the horizontal coordinate gives an analytic
first-order system for the two coordinates. Their initial values determine
both germs by comparison of orders of vanishing. Equality of the translated
germs then identifies periods by comparing poles.
-/

noncomputable section
namespace BinaryCM

open Filter PeriodPair
open scoped Topology

variable (L : PeriodPair) {z w : ℂ}

lemma y_sq (hz : z ∉ L.lattice) :
    y L z ^ 2 = x L z ^ 3 + A L * x L z + B L := by
  unfold y x A B
  rw [div_pow, L.derivWeierstrassP_sq z hz]
  ring

lemma hasDerivAt_x (hz : z ∉ L.lattice) : HasDerivAt (x L) (2 * y L z) z := by
  have h := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rw [L.deriv_weierstrassP] at h
  unfold x y
  rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]

/-- The pole of order three prevents the derivative from vanishing identically
on any open set. Its zeros off the lattice are therefore isolated. -/
lemma eventually_ne_zero_wp' (hz : z ∉ L.lattice) :
    ∀ᶠ u in 𝓝[≠] z, ℘'[L] u ≠ 0 := by
  have hp := meromorphicOrderAt_deriv_eq_sub_one (f := ℘[L]) (x := 0) (n := -2)
    (by norm_num) (by simpa using L.order_weierstrassP 0 (zero_mem _))
  rw [L.deriv_weierstrassP] at hp
  have hfinite := L.meromorphic_derivWeierstrassP.meromorphicOn
    |>.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ 0) (Set.mem_univ z) (by rw [hp]; simp)
  apply (L.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
  exact fun h ↦ hfinite (meromorphicOrderAt_eq_top_iff.mpr (h.filter_mono nhdsWithin_le_nhds))

private lemma deriv_wp'_of_ne_zero (hz : z ∉ L.lattice) (hne : ℘'[L] z ≠ 0) :
    deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
  have h := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rw [L.deriv_weierstrassP] at h
  have h' := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
  have heq := (h'.pow 2).unique
    (((((h.pow 3).const_mul 4).sub (h.const_mul L.g₂)).sub_const L.g₃).congr_of_eventuallyEq
      (eventuallyEq_of_mem (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
        fun u hu ↦ L.derivWeierstrassP_sq u hu))
  norm_num at heq
  apply mul_left_cancel₀ hne
  linear_combination heq / 2

/-- The second-order equation, including the critical points of ℘. -/
lemma hasDerivAt_wp' (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  have h := L.analyticOnNhd_derivWeierstrassP z hz
  have hcont : ContinuousAt (fun u ↦ 6 * ℘[L] u ^ 2 - L.g₂ / 2) z :=
    (continuousAt_const.mul ((L.analyticOnNhd_weierstrassP z hz).continuousAt.pow 2)).sub
      continuousAt_const
  have heq : deriv ℘'[L] =ᶠ[𝓝[≠] z] fun u ↦ 6 * ℘[L] u ^ 2 - L.g₂ / 2 := by
    filter_upwards [eventually_ne_zero_wp' L hz, mem_nhdsWithin_of_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds hz)] with u hu hu'
    exact deriv_wp'_of_ne_zero L hu' hu
  have he := (h.deriv.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont).mp heq
  exact he.eq_of_nhds ▸ h.differentiableAt.hasDerivAt

lemma hasDerivAt_y (hz : z ∉ L.lattice) :
    HasDerivAt (y L) (3 * x L z ^ 2 + A L) z := by
  unfold y x A
  rw [show 3 * ℘[L] z ^ 2 + -L.g₂ / 4 = (6 * ℘[L] z ^ 2 - L.g₂ / 2) / 2 by ring]
  exact (hasDerivAt_wp' L hz).div_const 2

/-- Every punctured neighbourhood of zero sees infinitely many values of ℘. -/
lemma infinite_image_x_of_mem_nhdsNE {s : Set ℂ} (hs : s ∈ 𝓝[≠] (0 : ℂ)) :
    Set.Infinite (x L '' s) := by
  have h : Tendsto (x L) (𝓝[≠] (0 : ℂ)) (Bornology.cobounded ℂ) := by
    apply tendsto_cobounded_of_meromorphicOrderAt_neg
    unfold x
    rw [L.order_weierstrassP 0 (zero_mem _)]
    exact WithTop.coe_lt_coe.mpr (show (-2 : ℤ) < 0 by norm_num)
  intro hfin
  obtain ⟨u, hu, hnu⟩ := ((eventually_mem_set.mpr hs).and
    (h.eventually (eventually_mem_set.mpr (Bornology.isBounded_def.mp hfin.isBounded)))).exists
  exact hnu ⟨u, hu, rfl⟩

lemma infinite_image_x : Set.Infinite (x L '' (↑L.lattice : Set ℂ)ᶜ) := by
  apply infinite_image_x_of_mem_nhdsNE
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with u hu h
  exact fun hmem ↦ h ⟨hmem, hu⟩

/-- If `f` vanishes at the centre and `f' = a * g`, it vanishes to order
at least one more than `g`. The statement includes germs identically zero. -/
private lemma order_ge_succ {f g a : ℂ → ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) (ha : AnalyticAt ℂ a z) (hf₀ : f z = 0)
    (hd : deriv f =ᶠ[𝓝 z] a * g) :
    analyticOrderAt g z + 1 ≤ analyticOrderAt f z := by
  have he : analyticOrderAt (deriv f) z + 1 = analyticOrderAt f z := by
    simpa only [hf₀, sub_zero] using hf.analyticOrderAt_deriv_add_one
  rw [← he, analyticOrderAt_congr hd, analyticOrderAt_mul ha hg]
  exact add_le_add_left le_add_self _

/-- Local uniqueness for the two-coordinate Weierstrass system. The
differences of two solutions satisfy a linear system. Each difference must
vanish to higher order than the other, forcing both germs to vanish. -/
lemma ode_unique {a : ℂ} {f g F G : ℂ → ℂ}
    (h : ∀ᶠ u in 𝓝 z, HasDerivAt f (2 * g u) u ∧ HasDerivAt g (3 * f u ^ 2 + a) u)
    (H : ∀ᶠ u in 𝓝 z, HasDerivAt F (2 * G u) u ∧ HasDerivAt G (3 * F u ^ 2 + a) u)
    (hf : f z = F z) (hg : g z = G z) :
    f =ᶠ[𝓝 z] F ∧ g =ᶠ[𝓝 z] G := by
  have af : AnalyticAt ℂ f z := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (h.mono fun _ hu ↦ hu.1.differentiableAt)
  have ag : AnalyticAt ℂ g z := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (h.mono fun _ hu ↦ hu.2.differentiableAt)
  have aF : AnalyticAt ℂ F z := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (H.mono fun _ hu ↦ hu.1.differentiableAt)
  have aG : AnalyticAt ℂ G z := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (H.mono fun _ hu ↦ hu.2.differentiableAt)
  have df : deriv (f - F) =ᶠ[𝓝 z] (fun _ ↦ 2) * (g - G) := by
    filter_upwards [h, H] with u hu Hu
    rw [(hu.1.sub Hu.1).deriv, Pi.mul_apply, Pi.sub_apply, mul_sub]
  have dg : deriv (g - G) =ᶠ[𝓝 z] (fun u ↦ 3 * (f u + F u)) * (f - F) := by
    filter_upwards [h, H] with u hu Hu
    rw [(hu.2.sub Hu.2).deriv, Pi.mul_apply, Pi.sub_apply]
    ring
  have hx := order_ge_succ (af.sub aF) (ag.sub aG) analyticAt_const (sub_eq_zero.mpr hf) df
  have hy := order_ge_succ (ag.sub aG) (af.sub aF) (analyticAt_const.fun_mul (af.fun_add aF))
    (sub_eq_zero.mpr hg) dg
  have htop : analyticOrderAt (f - F) z = ⊤ := by
    by_contra ht
    exact ((ENat.add_one_le_iff ht).mp hy).not_ge (le_self_add.trans hx)
  have htop' : analyticOrderAt (g - G) z = ⊤ := top_unique (htop ▸ le_self_add.trans hy)
  constructor
  · exact (analyticOrderAt_eq_top.mp htop).mono fun _ hu ↦ sub_eq_zero.mp hu
  · exact (analyticOrderAt_eq_top.mp htop').mono fun _ hu ↦ sub_eq_zero.mp hu

/-- Uniqueness for the scalar equation `f'' = 6 f² + c` with prescribed
value and first derivative. The second coordinate is half the derivative. -/
lemma second_order_ode_unique {c : ℂ} {f F : ℂ → ℂ}
    (h : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ f u ∧
      HasDerivAt (deriv f) (6 * f u ^ 2 + c) u)
    (H : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ F u ∧
      HasDerivAt (deriv F) (6 * F u ^ 2 + c) u)
    (hf : f z = F z) (hd : deriv f z = deriv F z) : f =ᶠ[𝓝 z] F := by
  have system (g : ℂ → ℂ) (hg : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ g u ∧
      HasDerivAt (deriv g) (6 * g u ^ 2 + c) u) :
      ∀ᶠ u in 𝓝 z, HasDerivAt g (2 * (deriv g u / 2)) u ∧
        HasDerivAt (fun v ↦ deriv g v / 2) (3 * g u ^ 2 + c / 2) u := by
    filter_upwards [hg] with u hu
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0),
      show 3 * g u ^ 2 + c / 2 = (6 * g u ^ 2 + c) / 2 by ring]
    exact ⟨hu.1.hasDerivAt, hu.2.div_const 2⟩
  exact (ode_unique (system f h) (system F H) hf (by rw [hd])).1

/-- The coordinate equations hold on a whole neighbourhood of a regular parameter. -/
lemma eventually_ode (hz : z ∉ L.lattice) :
    ∀ᶠ u in 𝓝 z, HasDerivAt (x L) (2 * y L u) u ∧
      HasDerivAt (y L) (3 * x L u ^ 2 + A L) u := by
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
  exact ⟨hasDerivAt_x L hu, hasDerivAt_y L hu⟩

/-- Continuation of a meromorphic identity across the plane. -/
lemma meromorphic_eventuallyEq {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (heq : f =ᶠ[𝓝[≠] z] g) (u : ℂ) : f =ᶠ[𝓝[≠] u] g := by
  have htop : meromorphicOrderAt (f - g) z = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (heq.mono fun _ h ↦ sub_eq_zero.mpr h)
  have hu : meromorphicOrderAt (f - g) u = ⊤ := by
    by_contra hne
    exact (hf.sub hg).meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (Set.mem_univ u) (Set.mem_univ z) hne htop
  exact (meromorphicOrderAt_eq_top_iff.mp hu).mono fun _ h ↦ sub_eq_zero.mp h

/-- A translation preserving even one germ of ℘ is a period, since it
must carry the pole at zero to another pole. -/
lemma mem_lattice_of_x_add_eventuallyEq {t : ℂ}
    (heq : (fun u ↦ x L (u + t)) =ᶠ[𝓝 z] x L) : t ∈ L.lattice := by
  have hm : Meromorphic (fun u ↦ ℘[L] (u + t)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr L.meromorphic_weierstrassP
  have heq₀ := meromorphic_eventuallyEq hm L.meromorphic_weierstrassP
    (heq.filter_mono nhdsWithin_le_nhds) 0
  by_contra ht
  have ha : AnalyticAt ℂ (fun u ↦ ℘[L] (u + t)) 0 :=
    (L.analyticOnNhd_weierstrassP (0 + t) (by simpa using ht)).comp
      (f := fun u ↦ u + t) (by fun_prop)
  have hn := ha.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_congr heq₀, L.order_weierstrassP 0 (zero_mem _)] at hn
  exact (WithTop.coe_lt_coe.mpr (show (-2 : ℤ) < 0 by norm_num)).not_ge hn

/-- Coincidence of both coordinates forces equality modulo the lattice. -/
lemma sub_mem_lattice_of_xy_eq (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hx : x L z = x L w) (hy : y L z = y L w) : z - w ∈ L.lattice := by
  have hshift : ∀ᶠ u in 𝓝 w,
      HasDerivAt (fun v ↦ x L (v + (z - w))) (2 * y L (u + (z - w))) u ∧
      HasDerivAt (fun v ↦ y L (v + (z - w))) (3 * x L (u + (z - w)) ^ 2 + A L) u := by
    have ht : Tendsto (fun u ↦ u + (z - w)) (𝓝 w) (𝓝 z) := by
      simpa using! (continuousAt_id.add (continuousAt_const (y := z - w)) (x := w)).tendsto
    filter_upwards [ht.eventually (eventually_ode L hz)] with u hu
    exact ⟨hu.1.comp_add_const u _, hu.2.comp_add_const u _⟩
  apply mem_lattice_of_x_add_eventuallyEq L (z := w)
  exact (ode_unique hshift (eventually_ode L hw) (by simpa using hx) (by simpa using hy)).1

lemma x_eq_of_sub_mem_lattice (h : z - w ∈ L.lattice) : x L z = x L w := by
  simpa [x] using L.weierstrassP_add_coe w ⟨z - w, h⟩

lemma y_eq_of_sub_mem_lattice (h : z - w ∈ L.lattice) : y L z = y L w := by
  unfold y
  rw [show ℘'[L] z = ℘'[L] w by simpa using L.derivWeierstrassP_add_coe w ⟨z - w, h⟩]

/-- The two sheets over a given horizontal coordinate are exchanged by negation. -/
lemma x_eq_iff (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) :
    x L z = x L w ↔ z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
  constructor
  · intro hx
    have hsq : y L z ^ 2 = y L w ^ 2 := by rw [y_sq L hz, y_sq L hw, hx]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hy | hy
    · exact .inl (sub_mem_lattice_of_xy_eq L hz hw hx hy)
    · right
      rw [← sub_neg_eq_add]
      exact sub_mem_lattice_of_xy_eq L hz (by simpa using hw)
        (by simpa [x] using hx) (by simpa [y, neg_div] using hy)
  · rintro (h | h)
    · exact x_eq_of_sub_mem_lattice L h
    · rw [← sub_neg_eq_add] at h
      simpa [x] using x_eq_of_sub_mem_lattice L h

/-- The critical points are precisely the nonzero half-periods modulo the lattice. -/
lemma y_eq_zero_iff (hz : z ∉ L.lattice) : y L z = 0 ↔ 2 * z ∈ L.lattice := by
  have hy : y L (-z) = -y L z := by simp [y, neg_div]
  rw [two_mul, ← sub_neg_eq_add, ← CharZero.eq_neg_self_iff, ← hy]
  exact ⟨sub_mem_lattice_of_xy_eq L hz (by simpa using hz) (by simp [x]),
    y_eq_of_sub_mem_lattice L⟩

end BinaryCM
