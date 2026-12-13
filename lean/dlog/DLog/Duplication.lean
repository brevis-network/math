import DLog.Triangular

/-!
# Duplication of shifted Gaussian theta sums with a linear phase

For two points in the same translate of a lattice, their half-sum and
half-difference have one common binary label in integer coordinates.
The parallelogram identity doubles the real Gaussian exponent. The
frequency of each new factor is determined by the two linear phases.
-/

namespace DLog.Duplication

open Matrix Real
open Triangular (Mat V point)

variable {d : ℕ}

/-- Binary labels with coordinatewise addition modulo two. -/
abbrev Tags (d : ℕ) := Fin d → Fin 2

/-- Take the representatives zero and one as ordinary integers. -/
def lift (b : Tags d) : Triangular.Z d := fun i => (b i).val

/-- The common parity of the sum and difference in each coordinate. -/
def parity (x y : Triangular.Z d) : Tags d :=
  fun i => ⟨((x i + y i) % 2).toNat, by omega⟩

/-- The two integer points recovered from the parity and the integer parts
of the half-sum and half-difference. -/
def join (b : Tags d) (u v : Triangular.Z d) : Triangular.Z d × Triangular.Z d := (u + v + lift b, u - v)

/-- Explicit bijection, including negative odd coordinates.
No square root or choice of lattice representatives is needed. -/
def coeffEquiv (d : ℕ) : Tags d × (Triangular.Z d × Triangular.Z d) ≃ Triangular.Z d × Triangular.Z d where
  toFun p := join p.1 p.2.1 p.2.2
  invFun p := (parity p.1 p.2, (fun i => (p.1 i + p.2 i) / 2),
    fun i => (p.1 i - p.2 i) / 2)
  left_inv := by
    rintro ⟨b, u, v⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      apply Fin.ext
      simp only [parity, join, lift, Pi.add_apply, Pi.sub_apply]
      omega
    · funext i
      simp only [join, lift, Pi.add_apply, Pi.sub_apply]
      omega
    · funext i
      simp only [join, lift, Pi.add_apply, Pi.sub_apply]
      omega
  right_inv := by
    rintro ⟨x, y⟩
    apply Prod.ext <;> funext i <;>
      simp only [parity, join, lift, Pi.add_apply, Pi.sub_apply] <;> omega

theorem coeffEquiv_apply (b : Tags d) (u v : Triangular.Z d) :
    coeffEquiv d (b, u, v) = (u + v + lift b, u - v) := rfl

/-- An ordinary integer carry when two binary labels are added. -/
def carry (a b : Tags d) : Triangular.Z d := fun i => ((a i).val + (b i).val : ℕ) / 2

theorem lift_add (a b : Tags d) :
    lift a + lift b = lift (a + b) + (carry a b + carry a b) := by
  funext i
  simp only [lift, carry, Pi.add_apply, Fin.val_add]
  omega

noncomputable section

/-- Half of the lattice vector represented by a binary label. -/
def halfShift (F : Mat d) (b : Tags d) : V d := (1 / 2 : ℝ) • point F (lift b)

theorem point_add (F : Mat d) (x y : Triangular.Z d) : point F (x + y) = point F x + point F y := by
  rw [point, point, point, ← mulVec_add]
  simp only [Pi.add_apply, Int.cast_add]
  rfl

theorem point_sub (F : Mat d) (x y : Triangular.Z d) : point F (x - y) = point F x - point F y := by
  rw [point, point, point, ← mulVec_sub]
  simp only [Pi.sub_apply, Int.cast_sub]
  rfl

theorem halfShift_add (F : Mat d) (a b : Tags d) :
    halfShift F a + halfShift F b = halfShift F (a + b) + point F (carry a b) := by
  unfold halfShift
  rw [← smul_add, ← point_add, lift_add, point_add, point_add, smul_add, ← two_smul ℝ,
    smul_smul]
  norm_num

/-- Given the new pair of coordinates, the old points are the sum and
difference of the corresponding two new points. -/
theorem join_points (F : Mat d) (c : V d) (b : Tags d) (u v : Triangular.Z d) :
    let a := point F u + (c + halfShift F b)
    let h := point F v + halfShift F b
    point F (join b u v).1 + c = a + h ∧ point F (join b u v).2 + c = a - h := by
  simp only [join, point_add, point_sub, halfShift]
  constructor <;> funext i <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- A real Gaussian exponent and a separate linear character. -/
def kernel (t : ℝ) (ξ x : V d) : ℂ :=
  (exp (-π * t * (x ⬝ᵥ x)) : ℂ) * Poisson.e (ξ ⬝ᵥ x)

def term (F : Mat d) (t : ℝ) (c ξ : V d) (z : Triangular.Z d) : ℂ :=
  kernel t ξ (point F z + c)

/-- Unnormalized theta series indexed by the integer lattice coordinates. -/
def theta (F : Mat d) (t : ℝ) (c ξ : V d) : ℂ := ∑' z, term F t c ξ z

/-- A translate indexed by a base shift and a binary vector. -/
def tagged (F : Mat d) (t : ℝ) (s : V d) (a : Tags d) (ξ : V d) : ℂ :=
  theta F t (s + halfShift F a) ξ

@[simp] theorem norm_kernel (t : ℝ) (ξ x : V d) :
    ‖kernel t ξ x‖ = exp (-π * t * (x ⬝ᵥ x)) := by
  rw [kernel, norm_mul, Poisson.norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (exp_pos _)]

/-- The exponent identity holds without a sign assumption on the scale. -/
theorem kernel_product (t : ℝ) (ξ η x y : V d) :
    kernel t ξ (x + y) * kernel t η (x - y) =
      kernel (2 * t) (ξ + η) x * kernel (2 * t) (ξ - η) y := by
  have hq : -π * t * ((x + y) ⬝ᵥ (x + y)) + -π * t * ((x - y) ⬝ᵥ (x - y)) =
      -π * (2 * t) * (x ⬝ᵥ x) + -π * (2 * t) * (y ⬝ᵥ y) := by
    simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
    ring
  have hp : ξ ⬝ᵥ (x + y) + η ⬝ᵥ (x - y) = (ξ + η) ⬝ᵥ x + (ξ - η) ⬝ᵥ y := by
    rw [dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]
    ring
  unfold kernel
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add, ← Poisson.e_add,
    hq, hp, Real.exp_add, Complex.ofReal_mul, Poisson.e_add, mul_mul_mul_comm]

/-- The equality used for the change of variables on the two series. -/
theorem term_product (F : Mat d) (t : ℝ) (c ξ η : V d) (b : Tags d) (p : Triangular.Z d × Triangular.Z d) :
    term F t c ξ (coeffEquiv d (b, p)).1 * term F t c η (coeffEquiv d (b, p)).2 =
      term F (2 * t) (c + halfShift F b) (ξ + η) p.1 *
        term F (2 * t) (halfShift F b) (ξ - η) p.2 := by
  obtain ⟨u, v⟩ := p
  have hp := join_points F c b u v
  change kernel t ξ (point F (join b u v).1 + c) *
    kernel t η (point F (join b u v).2 + c) = _
  rw [hp.1, hp.2, kernel_product]
  rfl

section Summation

variable {F : Mat d} {t : ℝ}

/-- Absolute convergence for all shifts and frequencies follows by applying
the unscaled mass estimate to the basis and shift multiplied by `√t`. -/
theorem summable_term (hF : F.det ≠ 0) (ht : 0 < t) (c ξ : V d) :
    Summable (fun z => ‖term F t c ξ z‖) := by
  have hr : (√t • F).det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.sqrt_pos.mpr ht).ne') hF
  obtain ⟨_, _, hm, _⟩ := Triangular.mass_lattice hr
  refine (hm (√t • c)).summable.congr ?_
  intro z
  rw [term, norm_kernel, Triangular.weight, point, point, smul_mulVec,
    ← smul_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc (√t), Real.mul_self_sqrt ht.le, mul_assoc]

/-- At scale one this is exactly the shifted-lattice sum of the first
Poisson formula, with no multiplicity from integer coordinates. -/
theorem theta_one (hF : F.det ≠ 0) (c ξ : V d) :
    theta F 1 c ξ = Poisson.theta F c ξ := by
  have h : term F 1 c ξ = fun z => Poisson.thetaTerm ξ (Poisson.latticePoint F c z) := by
    funext z
    simp only [term, kernel, mul_one, Poisson.thetaTerm, Poisson.latticePoint, point]
  have hs := summable_term hF zero_lt_one c ξ
  rw [h] at hs
  rw [theta, h]
  exact (Poisson.theta_reindex hF c ξ hs).2

/-- Translating the whole coset by a lattice vector does not change its value. -/
theorem theta_periodic (F : Mat d) (t : ℝ) (c ξ : V d) (u : Triangular.Z d) :
    theta F t (c + point F u) ξ = theta F t c ξ := by
  rw [theta, theta, ← (Equiv.addRight u).tsum_eq (term F t c ξ)]
  apply tsum_congr
  intro z
  change kernel t ξ (point F z + (c + point F u)) = kernel t ξ (point F (z + u) + c)
  rw [point_add, add_assoc, add_comm c]

private theorem product_hasSum (hF : F.det ≠ 0) (ht : 0 < t) (c e ξ η : V d) :
    HasSum (fun p : Triangular.Z d × Triangular.Z d => term F t c ξ p.1 * term F t e η p.2)
      (theta F t c ξ * theta F t e η) := by
  have hx := summable_term hF ht c ξ
  have hy := summable_term hF ht e η
  exact hx.of_norm.hasSum.mul hy.of_norm.hasSum (hx.mul_norm hy).of_norm

/-- Two linear frequencies split into their sum and difference. We reindex
one absolutely convergent product and then sum its fibers over binary labels. -/
theorem duplicate_general (hF : F.det ≠ 0) (ht : 0 < t) (c ξ η : V d) :
    theta F t c ξ * theta F t c η =
      ∑ b : Tags d, theta F (2 * t) (c + halfShift F b) (ξ + η) *
        theta F (2 * t) (halfShift F b) (ξ - η) := by
  let f := fun b : Tags d => theta F (2 * t) (c + halfShift F b) (ξ + η) *
    theta F (2 * t) (halfShift F b) (ξ - η)
  have he := (coeffEquiv d).hasSum_iff.mpr (product_hasSum hF ht c c ξ η)
  have hs : HasSum f (theta F t c ξ * theta F t c η) := by
    apply he.prod_fiberwise
    intro b
    simp only [Function.comp_apply, term_product]
    exact product_hasSum hF (by positivity) (c + halfShift F b) (halfShift F b) (ξ + η) (ξ - η)
  exact hs.tsum_eq.symm.trans (tsum_fintype f)

/-- The unnormalized duplication identity for a single modulation. -/
theorem duplicate (hF : F.det ≠ 0) (ht : 0 < t) (c ξ : V d) :
    theta F t c ξ * theta F t c 0 =
      ∑ b : Tags d, theta F (2 * t) (c + halfShift F b) ξ *
        theta F (2 * t) (halfShift F b) ξ := by
  simpa only [add_zero, sub_zero] using duplicate_general hF ht c ξ 0

/-- The carry in a sum of binary labels only changes the representative. -/
theorem tagged_add (F : Mat d) (t : ℝ) (s : V d) (a b : Tags d) (ξ : V d) :
    theta F t (s + halfShift F a + halfShift F b) ξ = tagged F t s (a + b) ξ := by
  rw [tagged, add_assoc, halfShift_add, ← add_assoc, theta_periodic]

/-- Binary-indexed duplication. Addition in `Tags d` is coordinatewise xor. -/
theorem tagged_duplication (hF : F.det ≠ 0) (ht : 0 < t) (s : V d) (a : Tags d) (ξ : V d) :
    tagged F t s a ξ * tagged F t s a 0 =
      ∑ b : Tags d, tagged F (2 * t) s (a + b) ξ * tagged F (2 * t) 0 b ξ := by
  rw [tagged, tagged, duplicate hF ht]
  apply Finset.sum_congr rfl
  intro b _
  rw [tagged_add]
  simp only [tagged, zero_add]

end Summation

section Mass

variable {F : Mat d} {t : ℝ}

/-- Positive real Gaussian mass of a coset. -/
def mass (F : Mat d) (t : ℝ) (c : V d) : ℝ :=
  ∑' z, exp (-π * t * ((point F z + c) ⬝ᵥ (point F z + c)))

theorem mass_summable (hF : F.det ≠ 0) (ht : 0 < t) (c : V d) :
    Summable (fun z => exp (-π * t * ((point F z + c) ⬝ᵥ (point F z + c)))) := by
  simpa only [term, norm_kernel] using summable_term hF ht c 0

theorem mass_pos (hF : F.det ≠ 0) (ht : 0 < t) (c : V d) : 0 < mass F t c :=
  (mass_summable hF ht c).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)

theorem theta_zero (F : Mat d) (t : ℝ) (c : V d) : theta F t c 0 = (mass F t c : ℂ) := by
  simp only [theta, term, kernel, zero_dotProduct, Poisson.e_zero, mul_one,
    mass, Complex.ofReal_tsum]

theorem theta_zero_pos (hF : F.det ≠ 0) (ht : 0 < t) (c : V d) :
    0 < (theta F t c 0).re := by
  rw [theta_zero, Complex.ofReal_re]
  exact mass_pos hF ht c

theorem norm_theta_le (hF : F.det ≠ 0) (ht : 0 < t) (c ξ : V d) :
    ‖theta F t c ξ‖ ≤ mass F t c := by
  simpa only [theta, mass, term, norm_kernel] using
    norm_tsum_le_tsum_norm (summable_term hF ht c ξ)

end Mass

section Normalization

/-- Squared length in the coset represented by `s + F a / 2`. -/
def distSq (F : Mat d) (s : V d) (a : Tags d) (z : Triangular.Z d) : ℝ :=
  let x := point F z + (s + halfShift F a)
  x ⬝ᵥ x

/-- A lower bound on all squared lengths, attained by an integer coordinate vector. -/
structure IsMinimum (F : Mat d) (s : V d) (a : Tags d) (r : ℝ) : Prop where
  lower : ∀ z, r ≤ distSq F s a z
  attained : ∃ z, distSq F s a z = r

/-- The sum of the two child minima bounds the parent minimum from above.
Take a minimizing pair in the children and add and subtract the two points. -/
theorem minimum_le_add {F : Mat d} {s : V d} {a b : Tags d} {r p q : ℝ}
    (hr : IsMinimum F s a r) (hp : IsMinimum F s (a + b) p) (hq : IsMinimum F 0 b q) :
    r ≤ p + q := by
  obtain ⟨u, hu⟩ := hp.attained
  obtain ⟨v, hv⟩ := hq.attained
  let j := join b (u - carry a b) v
  have he : point F (u - carry a b) + (s + halfShift F a + halfShift F b) =
      point F u + (s + halfShift F (a + b)) := by
    rw [point_sub, add_assoc s, halfShift_add]
    abel
  obtain ⟨hx, hy⟩ := join_points F (s + halfShift F a) b (u - carry a b) v
  rw [he] at hx hy
  have hsum : distSq F s a j.1 + distSq F s a j.2 =
      2 * (distSq F s (a + b) u + distSq F 0 b v) := by
    unfold distSq j
    simp only [zero_add, hx, hy, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
    ring
  rw [hu, hv] at hsum
  linarith [hr.lower j.1, hr.lower j.2]

/-- One proposed minimum per coset. All algebraic recurrences work for
any choice of this function. Bounds use the stated minimum conditions. -/
abbrev Minima (d : ℕ) := V d → Tags d → ℝ

def scale (t r : ℝ) : ℝ := exp (π * t * r)

/-- Mass after factoring out the contribution of a shortest point. -/
def M (F : Mat d) (t : ℝ) (δ : Minima d) (s : V d) (a : Tags d) : ℝ :=
  scale t (δ s a) * mass F t (s + halfShift F a)

/-- The modulated sum scaled by the very same real factor. -/
def Z (F : Mat d) (t : ℝ) (δ : Minima d) (s : V d) (a : Tags d) (ξ : V d) : ℂ :=
  (scale t (δ s a) : ℂ) * tagged F t s a ξ

/-- Real coefficient of a child pair in the normalized recurrences. -/
def w (t : ℝ) (δ : Minima d) (s : V d) (a b : Tags d) : ℝ :=
  exp (-2 * π * t * (δ s (a + b) + δ 0 b - δ s a))

theorem w_pos (t : ℝ) (δ : Minima d) (s : V d) (a b : Tags d) : 0 < w t δ s a b :=
  exp_pos _

theorem w_le_one {F : Mat d} {t : ℝ} (ht : 0 ≤ t) {δ : Minima d} {s : V d} {a b : Tags d}
    (hr : IsMinimum F s a (δ s a)) (hp : IsMinimum F s (a + b) (δ s (a + b)))
    (hq : IsMinimum F 0 b (δ 0 b)) : w t δ s a b ≤ 1 := by
  rw [w, exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) pi_pos.le) ht)
    (sub_nonneg.mpr (minimum_le_add hr hp hq))

theorem Z_zero (F : Mat d) (t : ℝ) (δ : Minima d) (s : V d) (a : Tags d) :
    Z F t δ s a 0 = (M F t δ s a : ℂ) := by
  rw [Z, tagged, theta_zero, M, Complex.ofReal_mul]

variable {F : Mat d} {t : ℝ}

theorem M_pos (hF : F.det ≠ 0) (ht : 0 < t) (δ : Minima d) (s : V d) (a : Tags d) :
    0 < M F t δ s a := mul_pos (exp_pos _) (mass_pos hF ht _)

/-- A point attaining the minimum contributes exactly one by itself. -/
theorem one_le_M (hF : F.det ≠ 0) (ht : 0 < t) {δ : Minima d} {s : V d} {a : Tags d}
    (hd : IsMinimum F s a (δ s a)) : 1 ≤ M F t δ s a := by
  obtain ⟨z, hz⟩ := hd.attained
  have h := (mass_summable hF ht (s + halfShift F a)).le_tsum z
    (fun _ _ => (exp_pos _).le)
  change exp (-π * t * distSq F s a z) ≤ mass F t (s + halfShift F a) at h
  rw [hz] at h
  rw [M]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (show 0 ≤ scale t (δ s a) from (exp_pos _).le))
  rw [scale, ← Real.exp_add, show π * t * δ s a + -π * t * δ s a = 0 by ring, exp_zero]

theorem norm_Z_le (hF : F.det ≠ 0) (ht : 0 < t) (δ : Minima d) (s : V d)
    (a : Tags d) (ξ : V d) : ‖Z F t δ s a ξ‖ ≤ M F t δ s a := by
  rw [Z, tagged, norm_mul, Complex.norm_real, Real.norm_eq_abs, M, scale,
    abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (norm_theta_le hF ht _ _) (exp_pos _).le

private theorem scale_split (t : ℝ) (δ : Minima d) (s : V d) (a b : Tags d) :
    scale t (δ s a) * scale t (δ s a) =
      w t δ s a b * scale (2 * t) (δ s (a + b)) * scale (2 * t) (δ 0 b) := by
  simp only [scale, w, ← Real.exp_add]
  congr 1
  ring

/-- The normalized complex recurrence with an explicit real coefficient
for each binary label. No division by a modulated sum is involved. -/
theorem M_mul_Z (hF : F.det ≠ 0) (ht : 0 < t) (δ : Minima d) (s : V d)
    (a : Tags d) (ξ : V d) :
    (M F t δ s a : ℂ) * Z F t δ s a ξ =
      ∑ b : Tags d, (w t δ s a b : ℂ) * Z F (2 * t) δ s (a + b) ξ *
        Z F (2 * t) δ 0 b ξ := by
  rw [← Z_zero, mul_comm, Z, Z, mul_mul_mul_comm, ← Complex.ofReal_mul,
    tagged_duplication hF ht, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [scale_split t δ s a b]
  simp only [Complex.ofReal_mul, Z]
  ring

/-- The normalized positive recurrence obtained by taking zero frequency. -/
theorem M_sq (hF : F.det ≠ 0) (ht : 0 < t) (δ : Minima d) (s : V d) (a : Tags d) :
    M F t δ s a ^ 2 =
      ∑ b : Tags d, w t δ s a b * M F (2 * t) δ s (a + b) * M F (2 * t) δ 0 b := by
  apply Complex.ofReal_injective
  simpa only [sq, Complex.ofReal_mul, Complex.ofReal_sum, Z_zero] using M_mul_Z hF ht δ s a 0

end Normalization

section Minimum

variable {F : Mat d} {s : V d} {a : Tags d} {r q : ℝ}

theorem distSq_nonneg (F : Mat d) (s : V d) (a : Tags d) (z : Triangular.Z d) :
    0 ≤ distSq F s a z := by
  simp only [distSq, dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem IsMinimum.nonneg (h : IsMinimum F s a r) : 0 ≤ r := by
  obtain ⟨z, rfl⟩ := h.attained
  exact distSq_nonneg F s a z

/-- Uniqueness is for the squared value. Several lattice points may attain it. -/
theorem IsMinimum.unique (h : IsMinimum F s a r) (h' : IsMinimum F s a q) : r = q := by
  obtain ⟨x, rfl⟩ := h.attained
  obtain ⟨y, rfl⟩ := h'.attained
  exact le_antisymm (h.lower y) (h'.lower x)

/-- Every bounded sublevel contains finitely many integer vectors.
Indeed the summable Gaussian has a fixed positive lower bound there. -/
theorem finite_sublevel (hF : F.det ≠ 0) (s : V d) (a : Tags d) (B : ℝ) :
    {z | distSq F s a z ≤ B}.Finite := by
  have hs := mass_summable hF zero_lt_one (s + halfShift F a)
  have hf := Filter.eventually_cofinite.mp
    (hs.tendsto_cofinite_zero.eventually_lt_const (exp_pos (-π * 1 * B)))
  apply hf.subset
  intro z hz
  change distSq F s a z ≤ B at hz
  exact not_lt_of_ge (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz
    (by rw [mul_one]; exact (neg_nonpos.mpr pi_pos.le))))

/-- Minimize in the closed sublevel through the zero coordinate vector. -/
theorem exists_unique_minimum (hF : F.det ≠ 0) (s : V d) (a : Tags d) :
    ∃! r, IsMinimum F s a r := by
  let B := distSq F s a 0
  let h := finite_sublevel hF s a B
  have hmem (z : Triangular.Z d) : z ∈ h.toFinset ↔ distSq F s a z ≤ B :=
    Set.Finite.mem_toFinset _
  obtain ⟨z, hz, he⟩ := Finset.exists_min_image h.toFinset (distSq F s a)
    ⟨0, (hmem 0).mpr le_rfl⟩
  have hm : IsMinimum F s a (distSq F s a z) := by
    refine ⟨fun y => ?_, ⟨z, rfl⟩⟩
    by_cases hy : distSq F s a y ≤ B
    · exact he y ((hmem y).mpr hy)
    · exact ((hmem z).mp hz).trans (le_of_not_ge hy)
  exact ⟨_, hm, fun _ h' => h'.unique hm⟩

/-- A simultaneous choice of the minimum values for every coset. -/
theorem exists_minima (hF : F.det ≠ 0) :
    ∃ δ : Minima d, ∀ s a, IsMinimum F s a (δ s a) := by
  choose δ hδ using fun s a => (exists_unique_minimum hF s a).exists
  exact ⟨δ, hδ⟩

private theorem point_zero (F : Mat d) : point F 0 = 0 := by
  simp only [point, Pi.zero_apply, Int.cast_zero]
  exact Matrix.mulVec_zero F

@[simp] theorem halfShift_zero (F : Mat d) : halfShift F 0 = 0 := by
  have hz : lift (0 : Tags d) = 0 := by funext i; simp [lift]
  rw [halfShift, hz, point_zero, smul_zero]

theorem minimum_origin (F : Mat d) : IsMinimum F 0 0 0 := by
  refine ⟨distSq_nonneg F 0 0, ⟨0, ?_⟩⟩
  simp [distSq, point_zero]

/-- In every parent coset the zero label contributes a coefficient of one.
Only the normalization at the origin is needed for this assertion. -/
theorem w_zero (t : ℝ) {δ : Minima d} (h₀ : IsMinimum F 0 0 (δ 0 0))
    (s : V d) (a : Tags d) : w t δ s a 0 = 1 := by
  simp [w, h₀.unique (minimum_origin F)]

theorem exists_weight_one (t : ℝ) {δ : Minima d}
    (hδ : ∀ s a, IsMinimum F s a (δ s a)) (s : V d) (a : Tags d) :
    ∃ b, w t δ s a b = 1 :=
  ⟨0, w_zero t (hδ 0 0) s a⟩

end Minimum

end

end DLog.Duplication
