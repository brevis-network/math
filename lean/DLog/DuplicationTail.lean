import DLog.Duplication
import DLog.ShiftShell

/-!
# Uniform bounds for the initial duplication table

After clearing the entries of the half-basis and the shift, all squared
distances above the minimum are integer multiples of the same step. The
count on each shell gives a summable majorant at scale one. At larger
scales every omitted point gains at least one further exponential factor.
-/

namespace DLog.DuplicationTail

open Matrix Real Duplication
open Triangular (Mat V point)

variable {d Q : ℕ} {F : Mat d} {s : V d} {a : Tags d} {δ : Minima d} {t : ℝ}

/-- The same denominator works for both base shifts and all binary labels. -/
structure Cleared (F : Mat d) (s : V d) (Q : ℕ) : Prop where
  pos : 0 < Q
  basis : ∀ i j, ∃ b : ℤ, (b : ℝ) = Q * F i j / 2
  shift : ∀ i, ∃ v : ℤ, (v : ℝ) = Q * s i

theorem Cleared.zero (hc : Cleared F s Q) : Cleared F 0 Q :=
  ⟨hc.pos, hc.basis, fun _ => ⟨0, by simp⟩⟩

/-- One possible common denominator for rational input. -/
def denominator (A : Matrix (Fin d) (Fin d) ℚ) (c : Fin d → ℚ) : ℕ :=
  (∏ i, ∏ j, (A i j / 2).den) * ∏ i, (c i).den

private theorem clear_rat {r : ℚ} (h : r.den ∣ Q) :
    ∃ z : ℤ, (z : ℝ) = Q * (r : ℝ) := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨m * r.num, ?_⟩
  have he : (r.num : ℚ) = r * r.den :=
    (div_eq_iff (by exact_mod_cast r.den_pos.ne' : (r.den : ℚ) ≠ 0)).mp (Rat.num_div_den r)
  have he' := congrArg (Rat.cast : ℚ → ℝ) he
  push_cast at he' ⊢
  rw [he']
  ring

theorem cleared_denominator (A : Matrix (Fin d) (Fin d) ℚ) (c : Fin d → ℚ) :
    Cleared (A.map (Rat.cast : ℚ → ℝ)) (fun i => (c i : ℝ)) (denominator A c) := by
  refine ⟨mul_pos (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _)
    (Finset.prod_pos fun _ _ => Rat.den_pos _), ?_, ?_⟩
  · intro i j
    have hd : (A i j / 2).den ∣ denominator A c := by
      apply dvd_mul_of_dvd_left
      exact dvd_trans (Finset.dvd_prod_of_mem (fun j => (A i j / 2).den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (A i j / 2).den) (Finset.mem_univ i))
    simpa only [Matrix.map_apply, Rat.cast_div, Rat.cast_ofNat, mul_div_assoc] using clear_rat hd
  · intro i
    exact clear_rat (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _)

noncomputable section

/-- An explicit uniform bound, before rounding up to a power of two. -/
def bound (d Q : ℕ) : ℝ := 10 ^ d * d.factorial * (1 + (Q : ℝ) ^ 2) ^ (d + 1)

theorem one_le_bound (d Q : ℕ) : 1 ≤ bound d Q := by
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by exact_mod_cast Nat.factorial_pos d)
  · exact one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))

section Nearest

/-- All coefficients at the prescribed distance, including ties. -/
def nearest (hF : F.det ≠ 0) (δ : Minima d) (s : V d) (a : Tags d) :
    Finset (Triangular.Z d) :=
  (show {z | distSq F s a z = δ s a}.Finite from
    (finite_sublevel hF s a (δ s a)).subset (fun _ h => le_of_eq h)).toFinset

@[simp] theorem mem_nearest {hF : F.det ≠ 0} {z : Triangular.Z d} :
    z ∈ nearest hF δ s a ↔ distSq F s a z = δ s a :=
  Set.Finite.mem_toFinset _

theorem nearest_nonempty (hF : F.det ≠ 0) (hd : IsMinimum F s a (δ s a)) :
    (nearest hF δ s a).Nonempty := by
  obtain ⟨z, hz⟩ := hd.attained
  exact ⟨z, mem_nearest.mpr hz⟩

/-- The midpoint argument bounds the number of ties for real lattices too. -/
theorem nearest_card_le (hF : F.det ≠ 0) (hd : IsMinimum F s a (δ s a)) :
    (nearest hF δ s a).card ≤ 2 ^ d := by
  have hcard : (Finset.univ : Finset (Fin d → ZMod 2)).card = 2 ^ d := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn ShiftShell.parity (fun _ _ => Finset.mem_univ _)
  intro z hz w hw hp
  obtain ⟨u, hu, _⟩ := ShiftShell.midpoint 0 0 hp
  let X := fun y => point F y + (s + halfShift F a)
  have hmid : X z + X w = X u + X u := by
    unfold X
    rw [add_add_add_comm, ← point_add, hu, point_add, add_add_add_comm (point F u) (point F u)]
  have hsum : (X z - X w) ⬝ᵥ (X z - X w) + (X z + X w) ⬝ᵥ (X z + X w) =
      2 * (distSq F s a z + distSq F s a w) := by
    change _ = 2 * (X z ⬝ᵥ X z + X w ⬝ᵥ X w)
    simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
    ring
  have hdbl : (X u + X u) ⬝ᵥ (X u + X u) = 4 * distSq F s a u := by
    change _ = 4 * (X u ⬝ᵥ X u)
    simp only [add_dotProduct, dotProduct_add]
    ring
  rw [hmid, hdbl, mem_nearest.mp hz, mem_nearest.mp hw] at hsum
  apply Poisson.latticePoint_injective hF (s + halfShift F a)
  change X z = X w
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  exact le_antisymm (by linarith only [hsum, hd.lower u])
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-- The phase is evaluated on the actual shifted point, before rescaling. -/
def phase (F : Mat d) (s : V d) (a : Tags d) (ξ : V d) (z : Triangular.Z d) : ℂ :=
  Poisson.e (ξ ⬝ᵥ (point F z + (s + halfShift F a)))

def phaseSum (hF : F.det ≠ 0) (δ : Minima d) (s : V d) (a : Tags d) (ξ : V d) : ℂ :=
  ∑ z ∈ nearest hF δ s a, phase F s a ξ z

@[simp] theorem phaseSum_zero (hF : F.det ≠ 0) (δ : Minima d) (s : V d) (a : Tags d) :
    phaseSum hF δ s a 0 = ((nearest hF δ s a).card : ℂ) := by
  simp [phaseSum, phase, Poisson.e_zero]

end Nearest

section Integer

/-- Clear the half-basis first. The full basis becomes twice that integer
matrix and the half-shift contributes one integer matrix-vector product. -/
theorem Cleared.integer_lattice (hc : Cleared F s Q) (hF : F.det ≠ 0) (a : Tags d) :
    ∃ (B : ShiftShell.Mat d) (v : ShiftShell.Vec d), B.det ≠ 0 ∧
      ∀ z, (ShiftShell.normSq (ShiftShell.point B v z) : ℝ) =
        (Q : ℝ) ^ 2 * distSq F s a z := by
  choose b hb using hc.basis
  choose u hu using hc.shift
  let B : ShiftShell.Mat d := Matrix.of fun i j => 2 * b i j
  let v : ShiftShell.Vec d := fun i => u i + ∑ j, b i j * lift a j
  have hB (i j : Fin d) : (B i j : ℝ) = Q * F i j := by
    simp only [B, Matrix.of_apply, Int.cast_mul, Int.cast_ofNat, hb]
    ring
  refine ⟨B, v, ?_, fun z => ?_⟩
  · have he : (Int.castRingHom ℝ).mapMatrix B = (Q : ℝ) • F := by
      ext i j
      exact hB i j
    have hn : (B.det : ℝ) ≠ 0 := by
      change (Int.castRingHom ℝ) B.det ≠ 0
      rw [RingHom.map_det, he, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc.pos.ne')) hF
    exact fun h => hn (by rw [h, Int.cast_zero])
  · have hx (i : Fin d) : (ShiftShell.point B v z i : ℝ) =
        Q * (point F z + (s + halfShift F a)) i := by
      simp only [ShiftShell.point, v, Pi.add_apply, halfShift, point, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, Int.cast_add, Int.cast_sum, Int.cast_mul,
        hB, hb, hu, mul_add, Finset.mul_sum]
      ring_nf
    simp only [ShiftShell.normSq, Int.cast_sum, Int.cast_pow, hx, distSq, dotProduct,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- The excess squared distances have a natural-number grading. Every fiber
is finite, with a count independent of the shift and minimum value. -/
theorem Cleared.grading (hc : Cleared F s Q) (hF : F.det ≠ 0)
    (hd : IsMinimum F s a (δ s a)) :
    ∃ g : Triangular.Z d → ℕ,
      (∀ z, distSq F s a z - δ s a = (g z : ℝ) / (Q : ℝ) ^ 2) ∧
      ∀ k : ℕ, {z | g z = k}.Finite ∧
        {z | g z = k}.ncard ≤ 2 ^ d * (Nat.sqrt k + 1) ^ d := by
  obtain ⟨B, v, hB, he⟩ := hc.integer_lattice hF a
  obtain ⟨m, hm, ⟨z, hz⟩, hs⟩ := ShiftShell.counted_shells hB v
  have hm' : (m : ℝ) = (Q : ℝ) ^ 2 * δ s a := by
    obtain ⟨w, hw⟩ := hd.attained
    apply le_antisymm
    · rw [← hw, ← he]
      exact_mod_cast hm w
    · have hz' : ShiftShell.normSq (ShiftShell.point B v z) = m := by
        simpa only [ShiftShell.shell, Set.mem_ofPred_eq, Nat.cast_zero, add_zero] using hz
      rw [← hz', he]
      exact mul_le_mul_of_nonneg_left (hd.lower z) (sq_nonneg _)
  let g (z : Triangular.Z d) := (ShiftShell.normSq (ShiftShell.point B v z) - m).toNat
  have hg (z : Triangular.Z d) : (g z : ℤ) = ShiftShell.normSq (ShiftShell.point B v z) - m :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hm z))
  refine ⟨g, fun z => ?_, fun k => ?_⟩
  · have hr := congrArg (Int.cast : ℤ → ℝ) (hg z)
    rw [Int.cast_natCast, Int.cast_sub, he, hm'] at hr
    rw [eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc.pos.ne')), hr]
    ring
  · have heq : {z | g z = k} = ShiftShell.shell B v m k := by
      ext z
      change g z = k ↔ ShiftShell.normSq (ShiftShell.point B v z) = m + k
      have := hg z
      omega
    rw [heq]
    exact hs k

end Integer

section Series

/-- Gaussian weight after removing the shortest-point exponent. -/
def weight (F : Mat d) (t : ℝ) (δ : Minima d) (s : V d) (a : Tags d)
    (z : Triangular.Z d) : ℝ :=
  exp (-π * t * (distSq F s a z - δ s a))

private theorem weight_eq (F : Mat d) (t : ℝ) (δ : Minima d) (s : V d)
    (a : Tags d) (z : Triangular.Z d) :
    weight F t δ s a z = scale t (δ s a) * exp (-π * t * distSq F s a z) := by
  rw [weight, scale, ← exp_add]
  congr 1
  ring

theorem summable_weight (hF : F.det ≠ 0) (ht : 0 < t) (δ : Minima d) (s : V d)
    (a : Tags d) : Summable (weight F t δ s a) := by
  refine ((mass_summable hF ht (s + halfShift F a)).mul_left (scale t (δ s a))).congr ?_
  exact fun z => (weight_eq F t δ s a z).symm

theorem M_eq_tsum (F : Mat d) (t : ℝ) (δ : Minima d) (s : V d) (a : Tags d) :
    M F t δ s a = ∑' z, weight F t δ s a z := by
  rw [M, mass, ← tsum_mul_left]
  exact tsum_congr fun z => (weight_eq F t δ s a z).symm

theorem Z_eq_tsum (F : Mat d) (t : ℝ) (δ : Minima d) (s : V d) (a : Tags d) (ξ : V d) :
    Z F t δ s a ξ = ∑' z, (weight F t δ s a z : ℂ) * phase F s a ξ z := by
  rw [Z, tagged, theta, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [weight_eq, Complex.ofReal_mul, mul_assoc]
  rfl

private theorem geometric_factor {q : ℝ} (hq : 0 < q) :
    (1 - exp (-π / q))⁻¹ ≤ 1 + q := by
  have hr : exp (-π / q) < 1 :=
    exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) hq)
  have he : 1 + q ≤ q * exp (π / q) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (π / q)) hq.le)
    rw [mul_add, mul_div_cancel₀ _ hq.ne', mul_one]
    linarith only [pi_gt_three]
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hr), neg_div, exp_neg, mul_sub, mul_one,
    ← div_eq_mul_inv]
  linarith only [(div_le_iff₀ (exp_pos _)).mpr he]

/-- The count at index k is dominated by a binomial coefficient, chosen
so that the resulting power series has a closed form. -/
private theorem shell_majorant {g : Triangular.Z d → ℕ} {k : ℕ}
    (hs : {z | g z = k}.Finite ∧ {z | g z = k}.ncard ≤ 2 ^ d * (Nat.sqrt k + 1) ^ d)
    {r : ℝ} (hr : 0 ≤ r) (S : Finset (Triangular.Z d)) :
    (∑ z ∈ S with g z = k, r ^ g z) ≤
      10 ^ d * (d.factorial : ℝ) * (↑((k + d).choose d) * r ^ k) := by
  let T := S.filter (fun z => g z = k)
  have hT : T.card ≤ 10 ^ d * d.factorial * (k + d).choose d := by
    have hsub : (T : Set (Triangular.Z d)) ⊆ {z | g z = k} :=
      fun _ h => (Finset.mem_filter.mp h).2
    rw [← Set.ncard_coe_finset, Nat.mul_assoc, ← Nat.ascFactorial_eq_factorial_mul_choose]
    refine (Set.ncard_le_ncard hsub hs.1).trans (hs.2.trans ?_)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
      ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.sqrt_le_self k)) d).trans
        (Nat.pow_succ_le_ascFactorial _ _))
  have hsum : (∑ z ∈ T, r ^ g z) ≤ T.card • (r ^ k) := by
    apply Finset.sum_le_card_nsmul
    intro z hz
    rw [(Finset.mem_filter.mp hz).2]
  rw [nsmul_eq_mul] at hsum
  rw [← mul_assoc]
  exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (pow_nonneg hr _))

/-- Uniform bound on every normalized mass at scale at least one. -/
theorem M_le (hF : F.det ≠ 0) (hc : Cleared F s Q) (hd : IsMinimum F s a (δ s a))
    (ht : 1 ≤ t) : M F t δ s a ≤ bound d Q := by
  obtain ⟨g, hg, hs⟩ := hc.grading hF hd
  have hq : 0 < (Q : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hc.pos) _
  let r := exp (-π / (Q : ℝ) ^ 2)
  have hr : 0 < r := exp_pos _
  have hr' : r < 1 :=
    exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) hq)
  have hwt (z : Triangular.Z d) : weight F t δ s a z ≤ r ^ g z := by
    unfold r
    rw [weight, hg, ← exp_nat_mul, exp_le_exp]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr pi_pos.le)) (by positivity)) ?_
    exact le_of_eq (by ring)
  let C : ℝ := 10 ^ d * d.factorial
  have hC : 0 ≤ C := by unfold C; positivity
  have hser := (hasSum_choose_mul_geometric_of_norm_lt_one d
    (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hr]; exact hr')).mul_left C
  calc
    M F t δ s a ≤ C * (1 / (1 - r) ^ (d + 1)) := by
      rw [M_eq_tsum]
      apply (summable_weight hF (zero_lt_one.trans_le ht) δ s a).tsum_le_of_sum_le
      intro S
      refine (Finset.sum_le_sum fun z _ => hwt z).trans ?_
      have him : ∀ z ∈ S, g z ∈ S.image g := fun _ hz => Finset.mem_image_of_mem g hz
      rw [← Finset.sum_fiberwise_of_maps_to him]
      refine (Finset.sum_le_sum fun k _ => shell_majorant (hs k) hr.le S).trans ?_
      exact (hser.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq hser.tsum_eq
    _ ≤ bound d Q := by
      rw [one_div, ← inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (inv_nonneg.mpr (sub_nonneg.mpr hr'.le)) (geometric_factor hq) _) hC

theorem norm_Z_le_bound (hF : F.det ≠ 0) (hc : Cleared F s Q)
    (hd : IsMinimum F s a (δ s a)) (ht : 1 ≤ t) (ξ : V d) :
    ‖Z F t δ s a ξ‖ ≤ bound d Q :=
  (norm_Z_le hF (zero_lt_one.trans_le ht) δ s a ξ).trans (M_le hF hc hd ht)

end Series

section Tail

/-- Every discarded coefficient has squared excess at least one grid step. -/
theorem Cleared.gap (hc : Cleared F s Q) (hF : F.det ≠ 0)
    (hd : IsMinimum F s a (δ s a)) {z : Triangular.Z d} (hz : z ∉ nearest hF δ s a) :
    1 / (Q : ℝ) ^ 2 ≤ distSq F s a z - δ s a := by
  obtain ⟨g, hg, _⟩ := hc.grading hF hd
  have hn : g z ≠ 0 := by
    intro h
    apply hz
    rw [mem_nearest, ← sub_eq_zero, hg, h, Nat.cast_zero, zero_div]
  rw [hg]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    (sq_nonneg _)

private theorem weight_nearest {hF : F.det ≠ 0} {z : Triangular.Z d}
    (hz : z ∈ nearest hF δ s a) : weight F t δ s a z = 1 := by
  rw [weight, mem_nearest.mp hz, sub_self, mul_zero, exp_zero]

theorem M_sub_card (hF : F.det ≠ 0) (ht : 0 < t) (δ : Minima d) (s : V d) (a : Tags d) :
    M F t δ s a - (nearest hF δ s a).card =
      ∑' z : {z // z ∉ nearest hF δ s a}, weight F t δ s a z := by
  have hsum : ∑ z ∈ nearest hF δ s a, weight F t δ s a z = ((nearest hF δ s a).card : ℝ) := by
    rw [Finset.sum_congr rfl (fun _ hz => weight_nearest hz), Finset.sum_const, nsmul_eq_mul,
      mul_one]
  rw [M_eq_tsum, ← (summable_weight hF ht δ s a).sum_add_tsum_compl (s := nearest hF δ s a),
    hsum, add_sub_cancel_left]
  rfl

theorem nearest_card_le_M (hF : F.det ≠ 0) (ht : 0 < t) (δ : Minima d) (s : V d) (a : Tags d) :
    ((nearest hF δ s a).card : ℝ) ≤ M F t δ s a := by
  rw [← sub_nonneg, M_sub_card hF ht]
  exact tsum_nonneg fun _ => (exp_pos _).le

/-- Dropping all but the nearest points costs at most their omitted mass,
even for an arbitrary real frequency. -/
theorem norm_Z_sub_phaseSum_le (hF : F.det ≠ 0) (ht : 0 < t)
    (δ : Minima d) (s : V d) (a : Tags d) (ξ : V d) :
    ‖Z F t δ s a ξ - phaseSum hF δ s a ξ‖ ≤ M F t δ s a - (nearest hF δ s a).card := by
  let f (z : Triangular.Z d) := (weight F t δ s a z : ℂ) * phase F s a ξ z
  have hf (z : Triangular.Z d) : ‖f z‖ = weight F t δ s a z := by
    unfold f
    rw [norm_mul, phase, Poisson.norm_e, mul_one, weight,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have hs : Summable (fun z => ‖f z‖) :=
    (summable_weight hF ht δ s a).congr fun z => (hf z).symm
  have hsum : ∑ z ∈ nearest hF δ s a, f z = phaseSum hF δ s a ξ := by
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [f, weight_nearest hz, Complex.ofReal_one, one_mul]
  rw [Z_eq_tsum, M_sub_card hF ht]
  change ‖(∑' z, f z) - phaseSum hF δ s a ξ‖ ≤ _
  rw [← hs.of_norm.sum_add_tsum_compl (s := nearest hF δ s a), hsum, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm (f := fun z : {z // z ∉ nearest hF δ s a} => f z)
    (hs.subtype _)).trans ?_
  exact le_of_eq (tsum_congr fun z => hf z.val)

/-- At scale at least one, each omitted point pays the same extra factor
relative to its weight at scale one. -/
theorem M_tail (hF : F.det ≠ 0) (hc : Cleared F s Q) (hd : IsMinimum F s a (δ s a))
    (ht : 1 ≤ t) :
    |M F t δ s a - (nearest hF δ s a).card| ≤
      bound d Q * exp (-π * (t - 1) / (Q : ℝ) ^ 2) := by
  have ht' := zero_lt_one.trans_le ht
  rw [abs_of_nonneg (sub_nonneg.mpr (nearest_card_le_M hF ht' δ s a)), M_sub_card hF ht']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (M_le hF hc hd (le_refl 1)) (exp_pos _).le)
  rw [M_eq_tsum, ← tsum_mul_right]
  refine Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun _ _ => mul_nonneg (exp_pos _).le (exp_pos _).le) ?_
    ((summable_weight hF ht' δ s a).subtype _)
    ((summable_weight hF zero_lt_one δ s a).mul_right _)
  intro z
  have hgap := hc.gap hF hd (z := z.val) z.property
  have hs := mul_le_mul_of_nonpos_left hgap
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (sub_nonneg.mpr ht))
  simp only [weight, ← exp_add, exp_le_exp]
  rw [← mul_div_assoc, mul_one] at hs
  linarith only [hs]

/-- Nearest-point initialization of the complex table has the same error
bound as the mass table, uniformly in the phase. -/
theorem Z_tail (hF : F.det ≠ 0) (hc : Cleared F s Q) (hd : IsMinimum F s a (δ s a))
    (ht : 1 ≤ t) (ξ : V d) :
    ‖Z F t δ s a ξ - phaseSum hF δ s a ξ‖ ≤
      bound d Q * exp (-π * (t - 1) / (Q : ℝ) ^ 2) :=
  (norm_Z_sub_phaseSum_le hF (zero_lt_one.trans_le ht) δ s a ξ).trans
    ((le_abs_self _).trans (M_tail hF hc hd ht))

end Tail

end

end DLog.DuplicationTail
