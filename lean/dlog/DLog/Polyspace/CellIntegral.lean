import DLog.Polyspace.ContinuousWindow
import DLog.Polyspace.Subdivision

/-!
# Equal-width grid cells and integrals on the unit cube

We encode each coarse choice by a pair of zeros and each correction by
two positive integer indices. A coarse axis introduces a dummy second
coordinate of unit length. Its image is zero, yielding the point mass
in the law of that axis.
-/

noncomputable section
namespace DLog.CellIntegral

open MeasureTheory Set
open DLog.ContinuousWindow

variable {b d l : ℕ} {L : Fin d → ℕ}

abbrev Index (d : ℕ) := Fin d → ℕ × ℕ
abbrev Cube (d : ℕ) := Fin (d + d) → ℝ

/-- Coarse terms carry no grid indices. -/
def Allowed : Choice b l → ℕ × ℕ → Prop
  | none, j => j = (0, 0)
  | some _, j => 0 < j.1 ∧ 0 < j.2

/-- The squared upper endpoints, including the coarse charge of one. -/
def charge (δ : ℕ) : Choice b l → ℕ × ℕ → ℕ
  | none, _ => 1
  | some _, j => (j.1 * δ)^2 + (j.2 * δ)^2

def Fits (g : Group b L) (j : Index d) : Prop :=
  (∀ i, Allowed (g i) (j i)) ∧
  ∑ i, charge (gridWidth b d) (g i) (j i) ≤ 1024 * Precision.bits b d

open scoped Classical in
def cells (g : Group b L) : Finset (Index d) :=
  let s := Finset.range (1024 * Precision.bits b d + 1)
  (Fintype.piFinset (fun _ : Fin d => s ×ˢ s)).filter (Fits g)

def axisParam (δ : ℝ) : Choice b l → ℕ × ℕ → Parameter → Parameter
  | none, _, x => (x.1, 0)
  | some _, j, x => (((j.1 : ℝ) - 1 + x.1) * δ, ((j.2 : ℝ) - 1 + x.2) * δ)

/-- A rational affine parameterization of any retained cell. -/
def param (g : Group b L) (j : Index d) (x : Cube d) (i : Fin d) : Parameter :=
  axisParam (gridWidth b d) (g i) (j i) (x (Fin.castAdd d i), x (Fin.natAdd d i))

def axisVolume (δ : ℕ) : Choice b l → ℕ
  | none => 1
  | some _ => δ^2

def jacobian (g : Group b L) : ℕ :=
  ∏ i, axisVolume (gridWidth b d) (g i)


private theorem grid_pos (b : ℕ) (hd : 0 < d) : 0 < gridWidth b d := by
  have h : 1 ≤ gridWidth b d := by exact_mod_cast (gridWidth_spec b hd).1
  exact h

theorem jacobian_pos (hd : 0 < d) (g : Group b L) : 0 < jacobian g := by
  unfold jacobian
  apply Finset.prod_pos
  intro i _
  have hp := grid_pos b hd
  cases g i <;> simp only [axisVolume] <;> positivity

theorem mem_cells (hd : 0 < d) {g : Group b L} {j : Index d} :
    j ∈ cells g ↔ Fits g j := by
  unfold cells
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product, Finset.mem_range]
  refine ⟨And.right, fun hj => ⟨?_, hj⟩⟩
  intro i
  have h0 := hj.1 i
  have h1 := (Finset.single_le_sum (f := fun r => charge (gridWidth b d) (g r) (j r))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hj.2
  cases he : g i with
  | none =>
    rw [he, Allowed] at h0
    simp [h0]
  | some a =>
    rw [he, charge] at h1
    have ha (n : ℕ) : n ≤ (n * gridWidth b d)^2 :=
      (Nat.le_mul_of_pos_right n (grid_pos b hd)).trans (Nat.le_self_pow (by decide) _)
    have hx := ha (j i).1
    have := ha (j i).2
    omega


/-! ## Pointwise bounds, including the closed faces of the unit cube -/

private theorem endpoint_le {δ u : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hk : 0 < k) (hu : u ∈ Icc (0 : ℝ) 1) :
    ceilingPoint δ (((k : ℝ) - 1 + u) * δ) ^ 2 ≤ (k * δ) ^ 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ ((k : ℝ) - 1 + u) * δ := mul_nonneg (by linarith [hu.1]) hδ.le
  have hc : ⌈|((k : ℝ) - 1 + u) * δ| / δ⌉₊ ≤ k := by
    rw [abs_of_nonneg h0, mul_div_cancel_right₀ _ hδ.ne', Nat.ceil_le]
    linarith [hu.2]
  unfold ceilingPoint
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_comm (k : ℝ)]
  exact mul_le_mul_of_nonneg_left (max_le hk' (by exact_mod_cast hc)) hδ.le

private theorem axis_param_bound {δ : ℕ} (hδ : 0 < δ) {a : Choice b l}
    {j : ℕ × ℕ} (ha : Allowed a j) {x : Parameter} (hx : x ∈ Icc 0 1) :
    cellEnergy δ a (axisParam δ a j x) ≤ (charge δ a j : ℝ) := by
  cases a with
  | none => simp [cellEnergy, charge]
  | some _ =>
    simp only [cellEnergy, axisParam, charge, Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
    have hp : 0 < (δ : ℝ) := by exact_mod_cast hδ
    exact add_le_add (endpoint_le hp ha.1 ⟨hx.1.1, hx.2.1⟩) (endpoint_le hp ha.2 ⟨hx.1.2, hx.2.2⟩)

/-- Every point of the closed parameter cube maps into the retained set,
even when it lies on the left face of a half-open integration interval. -/
theorem param_mem (hd : 0 < d) {g : Group b L} {j : Index d} (hj : j ∈ cells g)
    {x : Cube d} (hx : x ∈ Icc 0 1) : param g j x ∈ retained (gridWidth b d) g := by
  obtain ⟨ha, he⟩ := (mem_cells hd).mp hj
  have hbound (i : Fin d) :
      cellEnergy (gridWidth b d) (g i) (param g j x i) ≤
        (charge (gridWidth b d) (g i) (j i) : ℝ) := by
    refine axis_param_bound (grid_pos b hd) (ha i) ?_
    exact ⟨⟨hx.1 _, hx.1 _⟩, ⟨hx.2 _, hx.2 _⟩⟩
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hbound i).trans ?_
  exact_mod_cast he

theorem param_coarse {g : Group b L} (j : Index d)
    {x : Cube d} (hx : x ∈ Icc 0 1) (i : Fin d) (hi : g i = none) :
    |(param g j x i).1| ≤ 1 := by
  simp only [param, hi, axisParam]
  rw [abs_of_nonneg (show 0 ≤ x (Fin.castAdd d i) from hx.1 _)]
  exact hx.2 _


/-! ## Disjoint rectangles under the product law -/

/-- The positive interval with upper index j and width δ. -/
def slab (δ : ℝ) (j : ℕ) : Set ℝ :=
  Ioc (((j : ℝ) - 1) * δ) (j * δ)

theorem slab_pos {δ : ℝ} (hδ : 0 < δ) {j : ℕ} (hj : 0 < j) :
    slab δ j ⊆ Ioi 0 := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  exact fun _ hx => lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hj') hδ.le) hx.1

theorem mem_slab {δ u : ℝ} {j : ℕ} (hδ : 0 < δ) (hj : 0 < j) :
    u ∈ slab δ j ↔ ⌈u / δ⌉₊ = j := by
  rw [slab, mem_Ioc, Nat.ceil_eq_iff hj.ne', Nat.cast_sub (show 1 ≤ j from hj), Nat.cast_one,
    lt_div_iff₀ hδ, div_le_iff₀ hδ]

theorem ceilingPoint_eq {δ u : ℝ} {j : ℕ} (hδ : 0 < δ) (hj : 0 < j) (hu : u ∈ slab δ j) :
    ceilingPoint δ u = j * δ := by
  have hu' : 0 < u := slab_pos hδ hj hu
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rw [ceilingPoint, abs_of_pos hu', (mem_slab hδ hj).mp hu, max_eq_right hj', mul_comm]

/-- Coarse coordinates are already restricted in their one-axis measures. -/
def axisRect (δ : ℝ) : Choice b l → ℕ × ℕ → Set Parameter
  | none, _ => univ
  | some _, j => slab δ j.1 ×ˢ slab δ j.2

def rect (g : Group b L) (j : Index d) : Set (Fin d → Parameter) :=
  univ.pi fun i => axisRect (gridWidth b d) (g i) (j i)

theorem rect_measurable (g : Group b L) (j : Index d) : MeasurableSet (rect g j) := by
  unfold rect
  apply MeasurableSet.univ_pi
  intro i
  cases g i with
  | none => exact MeasurableSet.univ
  | some _ => exact measurableSet_Ioc.prod measurableSet_Ioc

private def label (δ : ℝ) : Choice b l → Parameter → ℕ × ℕ
  | none, _ => (0, 0)
  | some _, p => (⌈p.1 / δ⌉₊, ⌈p.2 / δ⌉₊)

private theorem label_of_mem {δ : ℝ} (hδ : 0 < δ) {a : Choice b l} {j : ℕ × ℕ}
    (ha : Allowed a j) {p : Parameter} (hp : p ∈ axisRect δ a j) :
    label δ a p = j := by
  cases a with
  | none => exact Eq.symm ha
  | some _ => exact Prod.ext ((mem_slab hδ ha.1).mp hp.1) ((mem_slab hδ ha.2).mp hp.2)

private theorem label_ae {δ : ℝ} (hδ : 0 < δ) (a : Choice b l) :
    ∀ᵐ p ∂law a, Allowed a (label δ a p) ∧ p ∈ axisRect δ a (label δ a p) := by
  cases a with
  | none => exact Filter.Eventually.of_forall fun p => ⟨rfl, mem_univ _⟩
  | some _ =>
    rw [law, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    have h₁ : 0 < ⌈p.1 / δ⌉₊ := Nat.ceil_pos.mpr (div_pos hp.1 hδ)
    have h₂ : 0 < ⌈p.2 / δ⌉₊ := Nat.ceil_pos.mpr (div_pos hp.2 hδ)
    exact ⟨⟨h₁,h₂⟩, (mem_slab hδ h₁).mpr rfl, (mem_slab hδ h₂).mpr rfl⟩


private theorem charge_eq {δ : ℕ} (hδ : 0 < δ) {a : Choice b l} {j : ℕ × ℕ}
    (ha : Allowed a j) {p : Parameter} (hp : p ∈ axisRect δ a j) :
    cellEnergy δ a p = (charge δ a j : ℝ) := by
  cases a with
  | none => simp [cellEnergy, charge]
  | some _ =>
    have hδ' : 0 < (δ : ℝ) := by exact_mod_cast hδ
    rw [cellEnergy, ceilingPoint_eq hδ' ha.1 hp.1, ceilingPoint_eq hδ' ha.2 hp.2, charge]
    push_cast
    rfl

theorem fits_of_mem (hd : 0 < d) {g : Group b L} {j : Index d} (ha : ∀ i, Allowed (g i) (j i))
    {p : Fin d → Parameter} (hp : p ∈ rect g j) :
    p ∈ retained (gridWidth b d) g ↔ j ∈ cells g := by
  have he (i : Fin d) := charge_eq (grid_pos b hd) (ha i) (hp i (mem_univ i))
  rw [mem_cells hd, Fits, and_iff_right ha, retained, mem_ofPred_eq]
  simp only [he]
  exact_mod_cast Iff.rfl

theorem rect_disjoint (hd : 0 < d) (g : Group b L) :
    (↑(cells g) : Set (Index d)).Pairwise (Function.onFun Disjoint (rect g)) := by
  intro j hj k hk hne
  apply Set.disjoint_left.mpr
  intro p hp hq
  apply hne
  funext i
  have hδ : 0 < (gridWidth b d : ℝ) := by exact_mod_cast grid_pos b hd
  exact (label_of_mem hδ (((mem_cells hd).mp hj).1 i) (hp i (mem_univ i))).symm.trans
    (label_of_mem hδ (((mem_cells hd).mp hk).1 i) (hq i (mem_univ i)))


theorem rect_cover (hd : 0 < d) (g : Group b L) :
    retained (gridWidth b d) g =ᵐ[productLaw g] ⋃ j ∈ cells g, rect g j := by
  have hδ : 0 < (gridWidth b d : ℝ) := by exact_mod_cast grid_pos b hd
  have h : ∀ᵐ p ∂productLaw g, ∀ i, Allowed (g i) (label (gridWidth b d) (g i) (p i)) ∧
      p i ∈ axisRect (gridWidth b d) (g i) (label (gridWidth b d) (g i) (p i)) := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun i => law (g i)) i).ae (label_ae hδ (g i))
  filter_upwards [h] with p hp
  apply propext
  change p ∈ retained (gridWidth b d) g ↔ p ∈ ⋃ j ∈ cells g, rect g j
  simp only [Set.mem_iUnion]
  constructor
  · intro hret
    let j i := label (gridWidth b d) (g i) (p i)
    have hm : p ∈ rect g j := fun i _ => (hp i).2
    exact ⟨j, (fits_of_mem hd (fun i => (hp i).1) hm).mp hret, hm⟩
  · rintro ⟨j,hj,hmem⟩
    exact (fits_of_mem hd ((mem_cells hd).mp hj).1 hmem).mpr hj

theorem integral_rects (hd : 0 < d) (g : Group b L) (F : (Fin d → Parameter) → ℂ)
    (hF : Integrable F (productLaw g)) :
    (∫ p in retained (gridWidth b d) g, F p ∂productLaw g) =
      ∑ j ∈ cells g, ∫ p in rect g j, F p ∂productLaw g := by
  rw [setIntegral_congr_set (rect_cover hd g)]
  exact integral_biUnion_finset _ (fun i _ => rect_measurable _ i)
    (rect_disjoint hd g) (fun _ _ => hF.integrableOn)


/-! ## The change of variables on one real axis -/

open scoped ENNReal

private abbrev unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

private theorem unitLaw_eq : unitLaw = volume.restrict (Ioc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

private def affine (δ : ℝ) (k : ℕ) (x : ℝ) := ((k : ℝ) - 1 + x) * δ

private theorem affine_measurable (δ : ℝ) (k : ℕ) : Measurable (affine δ k) := by
  unfold affine
  fun_prop

private theorem preimage_slab {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    affine δ k ⁻¹' slab δ k = Ioc 0 1 := by
  ext x
  simp only [mem_preimage, affine, slab, mem_Ioc, mul_lt_mul_iff_left₀ hδ, mul_le_mul_iff_left₀ hδ]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

private theorem affine_map {δ : ℕ} (hδ : 0 < δ) (k : ℕ) :
    (δ : ℝ≥0∞) • unitLaw.map (affine δ k) = volume.restrict (slab δ k) := by
  have hp : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have he : (δ : ℝ≥0∞) • volume.map (affine δ k) = volume := by
    change (δ : ℝ≥0∞) • volume.map ((fun t : ℝ => t * (δ : ℝ)) ∘
      fun x : ℝ => (k : ℝ) - 1 + x) = volume
    rw [← Measure.map_map (by fun_prop) (by fun_prop), map_add_left_eq_self]
    simpa only [abs_of_pos hp, ENNReal.ofReal_natCast] using Real.smul_map_volume_mul_right hp.ne'
  have hh := congrArg (fun μ : Measure ℝ => μ.restrict (slab δ k)) he
  rwa [Measure.restrict_smul, Measure.restrict_map (affine_measurable _ _) (s := slab δ k) measurableSet_Ioc,
    preimage_slab hp, ← unitLaw_eq] at hh


private theorem axisParam_measurable (δ : ℝ) (a : Choice b l) (j : ℕ × ℕ) :
    Measurable (axisParam δ a j) := by
  cases a with
  | none =>
    change Measurable (fun x : Parameter => (x.1, (0 : ℝ)))
    fun_prop
  | some _ =>
    change Measurable (fun x : Parameter => (affine δ j.1 x.1, affine δ j.2 x.2))
    unfold affine
    fun_prop

private theorem axis_map {δ : ℕ} (hδ : 0 < δ) {a : Choice b l} {j : ℕ × ℕ}
    (ha : Allowed a j) :
    (axisVolume δ a : ℝ≥0∞) • (unitLaw.prod unitLaw).map (axisParam δ a j) =
      (law a).restrict (axisRect δ a j) := by
  cases a with
  | none =>
    change ((1 : ℕ) : ℝ≥0∞) • (unitLaw.prod unitLaw).map
      (Prod.map id (fun _ : ℝ => (0 : ℝ))) = _
    have hunit : unitLaw Set.univ = 1 := by simp [unitLaw]
    rw [Nat.cast_one, one_smul, ← Measure.map_prod_map _ _ measurable_id measurable_const,
      Measure.map_id, Measure.map_const, hunit, one_smul, unitLaw_eq, law, axisRect,
      Measure.restrict_univ]
  | some a =>
    have hp : 0 < (δ : ℝ) := by exact_mod_cast hδ
    change ((δ^2 : ℕ) : ℝ≥0∞) • (unitLaw.prod unitLaw).map
      (Prod.map (affine δ j.1) (affine δ j.2)) = _
    rw [law, axisRect, Measure.prod_restrict (Ioi (0 : ℝ)) (Ioi (0 : ℝ)),
      Measure.restrict_restrict_of_subset (Set.prod_mono (slab_pos hp ha.1) (slab_pos hp ha.2)),
      ← Measure.prod_restrict, ← affine_map hδ, ← affine_map hδ,
      Measure.prod_smul_right, Measure.prod_smul_left, smul_smul, Nat.cast_pow, sq,
      Measure.map_prod_map _ _ (affine_measurable _ _) (affine_measurable _ _)]


/-! ## Reindexing the unit cube as a product of two-dimensional factors -/

private def split (x : Cube d) (i : Fin d) : Parameter :=
  (x (Fin.castAdd d i), x (Fin.natAdd d i))

private theorem split_preserving :
    MeasurePreserving (split (d := d)) (volume.restrict (Icc (0 : Cube d) 1))
      (Measure.pi (fun _ => unitLaw.prod unitLaw)) := by
  have h1 := measurePreserving_arrowCongr'
    (fun _ : Fin (d+d) => unitLaw) (fun _ : Fin d ⊕ Fin d => unitLaw)
    finSumFinEquiv.symm (MeasurableEquiv.refl ℝ)
    (fun _ => MeasurePreserving.id unitLaw)
  have h2 := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin d ⊕ Fin d => ℝ)
    (fun _ => unitLaw)
  have h3 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun _ => unitLaw) (fun _ => unitLaw)).symm
  have hv : volume.restrict (Icc (0 : Cube d) 1) = Measure.pi (fun _ => unitLaw) := by
    rw [← Set.pi_univ_Icc]
    exact Measure.restrict_pi_pi (fun _ => volume) _
  rw [hv]
  exact h3.comp (h2.comp h1)


private def transform (g : Group b L) (j : Index d) (p : Fin d → Parameter) (i : Fin d) :
    Parameter := axisParam (gridWidth b d) (g i) (j i) (p i)

private theorem transform_measurable (g : Group b L) (j : Index d) :
    Measurable (transform g j) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (axisParam_measurable _ _ _).comp (measurable_pi_apply i)

theorem param_measurable (g : Group b L) (j : Index d) : Measurable (param g j) :=
  (transform_measurable g j).comp split_preserving.measurable

/-- The pushforward of the scaled uniform measure on the closed cube is
the product law restricted to the cell. Endpoints have zero measure on
each integrated coordinate. -/
theorem param_map (hd : 0 < d) {g : Group b L} {j : Index d} (hj : j ∈ cells g) :
    (productLaw g).restrict (rect g j) =
      ((jacobian g : ℝ≥0∞) • volume.restrict (Icc (0 : Cube d) 1)).map (param g j) := by
  have hδ := grid_pos b hd
  have ha := ((mem_cells hd).mp hj).1
  rw [Measure.map_smul]
  change _ = _ • (volume.restrict (Icc (0 : Cube d) 1)).map (transform g j ∘ split)
  rw [← Measure.map_map (transform_measurable g j) split_preserving.measurable,
    split_preserving.map_eq, productLaw, rect, Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s hs
  have hpre : transform g j ⁻¹' univ.pi s =
      univ.pi (fun i => axisParam (gridWidth b d) (g i) (j i) ⁻¹' s i) := by
    ext p
    simp [Set.mem_pi, transform]
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (transform_measurable _ _)
    (.univ_pi hs), hpre, Measure.pi_pi, jacobian, Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← axis_map hδ (ha i), Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (axisParam_measurable _ _ _) (hs i)]

theorem integral_rect (hd : 0 < d) {g : Group b L} {j : Index d} (hj : j ∈ cells g)
    (F : (Fin d → Parameter) → ℂ) (hF : Integrable F (productLaw g)) :
    (∫ p in rect g j, F p ∂productLaw g) =
      (jacobian g : ℂ) * ∫ x in Icc (0 : Cube d) 1, F (param g j x) := by
  have h : IntegrableOn F (rect g j) (productLaw g) := hF.integrableOn
  unfold IntegrableOn at h
  rw [param_map hd hj] at h ⊢
  rw [integral_map (param_measurable g j).aemeasurable h.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_natCast]

/-- The retained parameter integral is the finite sum of the exact
unit-cube integrals used by the leaf computation. -/
theorem integral_eq (hd : 0 < d) (g : Group b L) (F : (Fin d → Parameter) → ℂ)
    (hF : Integrable F (productLaw g)) :
    (∫ p in retained (gridWidth b d) g, F p ∂productLaw g) =
      ∑ j ∈ cells g, (jacobian g : ℂ) * ∫ x in Icc (0 : Cube d) 1, F (param g j x) := by
  rw [integral_rects hd g F hF]
  exact Finset.sum_congr rfl fun _ hj => integral_rect hd hj F hF

end DLog.CellIntegral
end
