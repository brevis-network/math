import DLog.PairCombine

/-!
# Completing the square for the real paired nodes

The affine arguments are linear in the displacement from the original
window center. Expanding each pair gives one symmetric two-by-two block,
a vector of half the linear coefficients and a scalar. Each coordinate is
used exactly once. The same formulas work over the rationals and the reals.
-/

namespace DLog.PairGram

open Finset Matrix
open DLog.AnalyticSums (Pairs Lattice)

variable {d m : ℕ}

/-- Numerical parameters of one product. The sign bound is required only
when proving positivity. -/
structure Data (K : Type*) (d m : ℕ) where
  index : (Fin m ⊕ Fin m) ≃ Fin d
  fine : Fin d → Bool
  upper : Fin d → Bool
  node : Fin m → K
  sign : Fin m → K

namespace Data

variable {K : Type*} [Field K] (D : Data K d m)

def left (j : Fin m) : Fin d := D.index (.inl j)
def right (j : Fin m) : Fin d := D.index (.inr j)

/-- The three arguments are `z`, `z / 2` and `z - 1`. -/
def scale (T : Fin d → K) (i : Fin d) : K :=
  (if D.upper i then 1 else if D.fine i then 1 / 2 else 1) / T i

def shift (i : Fin d) : K :=
  if D.upper i then 0 else if D.fine i then 0 else -1

def a (j : Fin m) : K := 2 * D.node j / (1 + D.node j ^ 2)
def b (j : Fin m) : K := (1 - D.node j ^ 2) / (1 + D.node j ^ 2)

def coupling (τ : K) (j : Fin m) : K := τ * D.sign j * D.a j * D.b j

def pair (a c x y : K) : K := a ^ 2 * (x ^ 2 + y ^ 2) - 2 * c * x * y

def block (i j : Fin d) (a c u v : K) : Matrix (Fin d) (Fin d) K :=
  single i i (a ^ 2 * u ^ 2) + single j j (a ^ 2 * v ^ 2) -
    (single i j (c * u * v) + single j i (c * u * v))

def firstOrder (i j : Fin d) (a c u v s t : K) : Fin d → K :=
  Pi.single i (u * (a ^ 2 * s - c * t)) + Pi.single j (v * (a ^ 2 * t - c * s))

def gram (T : Fin d → K) (ε τ : K) : Matrix (Fin d) (Fin d) K :=
  Matrix.diagonal (fun i => ε / T i ^ 2) +
    ∑ j, block (D.left j) (D.right j) (D.a j) (D.coupling τ j)
      (D.scale T (D.left j)) (D.scale T (D.right j))

def linear (T : Fin d → K) (τ : K) : Fin d → K :=
  ∑ j, firstOrder (D.left j) (D.right j) (D.a j) (D.coupling τ j)
    (D.scale T (D.left j)) (D.scale T (D.right j)) (D.shift (D.left j)) (D.shift (D.right j))

def constant (τ : K) : K :=
  ∑ j, pair (D.a j) (D.coupling τ j) (D.shift (D.left j)) (D.shift (D.right j))

theorem block_transpose (i j : Fin d) (a c u v : K) :
    (block i j a c u v)ᵀ = block i j a c u v := by
  simp only [block, transpose_add, transpose_sub, transpose_single]
  rw [add_comm (single j i _)]

theorem gram_transpose (T : Fin d → K) (ε τ : K) : (D.gram T ε τ)ᵀ = D.gram T ε τ := by
  simp [gram, transpose_sum, block_transpose]

private theorem dot_single (i j : Fin d) (c : K) (x : Fin d → K) :
    x ⬝ᵥ single i j c *ᵥ x = x i * (c * x j) := by
  rw [single_mulVec]
  exact dotProduct_single _ _ _

theorem dot_block (i j : Fin d) (a c u v : K) (x : Fin d → K) :
    x ⬝ᵥ block i j a c u v *ᵥ x = pair a c (u * x i) (v * x j) := by
  simp only [block, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, dot_single, pair]
  ring

theorem dot_gram (T : Fin d → K) (ε τ : K) (x : Fin d → K) :
    x ⬝ᵥ D.gram T ε τ *ᵥ x = ε * (∑ i, (x i / T i) ^ 2) +
      ∑ j, pair (D.a j) (D.coupling τ j) (D.scale T (D.left j) * x (D.left j))
        (D.scale T (D.right j) * x (D.right j)) := by
  simp only [gram, add_mulVec, dotProduct_add, sum_mulVec, dotProduct_sum, dot_block]
  congr 1
  rw [dotProduct, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, div_pow]
  ring

theorem pair_expand (i j : Fin d) (a c u v s t : K) (x : Fin d → K) :
    pair a c (u * x i + s) (v * x j + t) =
      pair a c (u * x i) (v * x j) + 2 * (firstOrder i j a c u v s t ⬝ᵥ x) + pair a c s t := by
  simp only [pair, firstOrder, add_dotProduct, single_dotProduct]
  ring

end Data
/-! ## Equality on the entire real coordinate space -/

noncomputable section

variable (P : Pairs d m) {T : Fin d → ℝ} {ε τ B : ℝ}

def parameters : Data ℝ d m :=
  ⟨P.index, P.fine, P.upper, P.node, P.sign⟩

def gram (T : Fin d → ℝ) (ε τ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (parameters P).gram T ε τ

def linear (T : Fin d → ℝ) (τ : ℝ) : Fin d → ℝ :=
  (parameters P).linear T τ

def constant (τ : ℝ) : ℝ := (parameters P).constant τ

def scaled (T x : Fin d → ℝ) : Fin d → ℝ := fun i => x i / T i

def homogeneous (T x : Fin d → ℝ) (i : Fin d) : ℝ := (parameters P).scale T i * x i

/-- `x` is the displacement from the original center. -/
def form (T : Fin d → ℝ) (ε τ : ℝ) (x : Fin d → ℝ) : ℝ :=
  P.diagonalForm ε (scaled T x) - τ * P.crossForm (scaled T x)

theorem argument_eq (T x : Fin d → ℝ) (i : Fin d) :
    P.argument (scaled T x) i = homogeneous P T x i + (parameters P).shift i := by
  cases h : P.upper i <;> cases h' : P.fine i <;>
    simp [Pairs.argument, AnalyticSums.lowerArgument, homogeneous, Data.scale, Data.shift,
      parameters, scaled, h, h'] <;> ring

theorem form_pairs (T : Fin d → ℝ) (ε τ : ℝ) (x : Fin d → ℝ) :
    form P T ε τ x = ε * (∑ i, (x i / T i) ^ 2) +
      ∑ j, Data.pair ((parameters P).a j) ((parameters P).coupling τ j)
        (P.left (scaled T x) j) (P.right (scaled T x) j) := by
  rw [form, Pairs.diagonalForm, Pairs.crossForm, mul_sum _ _ τ, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  change Plackett.A (P.node j) ^ 2 * _ - τ * _ =
    Data.pair (Plackett.A (P.node j)) (τ * P.sign j * Plackett.A (P.node j) *
      Plackett.B (P.node j)) _ _
  unfold Data.pair
  ring

theorem form_eq (T : Fin d → ℝ) (ε τ : ℝ) (x : Fin d → ℝ) :
    form P T ε τ x = x ⬝ᵥ gram P T ε τ *ᵥ x + 2 * (linear P T τ ⬝ᵥ x) + constant P τ := by
  rw [form_pairs, gram, Data.dot_gram, linear, Data.linear, sum_dotProduct, mul_sum _ _ 2,
    constant, Data.constant, add_assoc (ε * _), ← sum_add_distrib,
    add_assoc (ε * _), ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Pairs.left, Pairs.right, argument_eq, argument_eq]
  exact Data.pair_expand _ _ _ _ _ _ _ _ _

theorem symmetric (T : Fin d → ℝ) (ε τ : ℝ) :
    (gram P T ε τ)ᵀ = gram P T ε τ :=
  (parameters P).gram_transpose T ε τ

theorem hermitian (T : Fin d → ℝ) (ε τ : ℝ) : (gram P T ε τ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (symmetric P T ε τ)

/-! ## Coercivity of the homogeneous part -/

theorem homogeneous_sq (T x : Fin d → ℝ) (i : Fin d) :
    homogeneous P T x i ^ 2 ≤ (x i / T i) ^ 2 := by
  cases h : P.upper i <;> cases h' : P.fine i <;>
    simp [homogeneous, Data.scale, parameters, h, h'] <;> ring_nf
  all_goals first | exact le_rfl | exact mul_le_of_le_one_right (by positivity) (by norm_num)

theorem pair_lower (hτ : |τ| ≤ 2) (j : Fin m) (x y : ℝ) :
    -(x ^ 2 + y ^ 2) ≤
      Data.pair ((parameters P).a j) ((parameters P).coupling τ j) x y := by
  let A := Plackett.A (P.node j)
  let B := Plackett.B (P.node j)
  have ht : 2 * (τ * P.sign j * A * B) * x * y ≤ x ^ 2 + y ^ 2 := by
    calc
      _ = τ * (2 * P.sign j * A * B * x * y) := by ring
      _ ≤ |τ * (2 * P.sign j * A * B * x * y)| := le_abs_self _
      _ ≤ 2 * ((x ^ 2 + y ^ 2) / 2) := by
        rw [abs_mul]
        exact mul_le_mul hτ (AnalyticSums.cross_term _ _ _ (P.sign_le j))
          (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  change _ ≤ A ^ 2 * (x ^ 2 + y ^ 2) - 2 * (τ * P.sign j * A * B) * x * y
  linarith [show 0 ≤ A ^ 2 * (x ^ 2 + y ^ 2) by positivity]

theorem homogeneous_sum (T x : Fin d → ℝ) :
    (∑ j, (homogeneous P T x ((parameters P).left j) ^ 2 +
      homogeneous P T x ((parameters P).right j) ^ 2)) ≤ ∑ i, (x i / T i) ^ 2 := by
  have h := Fintype.sum_equiv P.index
    (fun j => homogeneous P T x (P.index j) ^ 2)
    (fun i => homogeneous P T x i ^ 2) (fun _ => rfl)
  rw [Fintype.sum_sum_type] at h
  rw [sum_add_distrib]
  exact h.trans_le (sum_le_sum (fun i _ => homogeneous_sq P T x i))

/-- The quadratic part dominates the entire unshifted diagonal energy.
This estimate uses the slopes of the three affine arguments and therefore
does not lose the factor two in the bound for the affine form. -/
theorem energy_le (T : Fin d → ℝ) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) (x : Fin d → ℝ) :
    (∑ i, (x i / T i) ^ 2) ≤ x ⬝ᵥ gram P T ε τ *ᵥ x := by
  have hs := sum_le_sum (s := univ) fun j _ =>
    pair_lower P hτ j (homogeneous P T x ((parameters P).left j))
      (homogeneous P T x ((parameters P).right j))
  rw [sum_neg_distrib] at hs
  have hm := (neg_le_neg (homogeneous_sum P T x)).trans hs
  have he := mul_le_mul_of_nonneg_right hε
    (show 0 ≤ ∑ i, (x i / T i) ^ 2 by exact sum_nonneg fun _ _ => sq_nonneg _)
  rw [gram, Data.dot_gram]
  unfold homogeneous at hm
  linarith

theorem lower_strong (hT : ∀ i, 0 < T i) (hB : ∀ i, T i ≤ B)
    (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) (x : Fin d → ℝ) :
    (∑ i, x i ^ 2) / B ^ 2 ≤ x ⬝ᵥ gram P T ε τ *ᵥ x := by
  refine le_trans ?_ (energy_le P T hε hτ x)
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  rw [div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (hT i))
    (pow_le_pow_left₀ (hT i).le (hB i) _)

theorem lower (hT : ∀ i, 0 < T i) (hB : ∀ i, T i ≤ B)
    (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) (x : Fin d → ℝ) :
    (∑ i, x i ^ 2) / (2 * B ^ 2) ≤ x ⬝ᵥ gram P T ε τ *ᵥ x := by
  refine le_trans ?_ (lower_strong P hT hB hε hτ x)
  rw [mul_comm (2 : ℝ), ← div_div]
  exact half_le_self (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem posDef (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) :
    (gram P T ε τ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hermitian P T ε τ) ?_
  intro x hx
  rw [star_trivial]
  refine lt_of_lt_of_le ?_ (energy_le P T hε hτ x)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i,
    sq_pos_of_ne_zero (div_ne_zero hi (hT i).ne')⟩

/-- Matrix form of the requested lower bound. -/
theorem lower_matrix (hT : ∀ i, 0 < T i) (hB : ∀ i, T i ≤ B)
    (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) :
    (gram P T ε τ - (2 * B ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · apply Matrix.isHermitian_iff_isSymm.mpr
    rw [Matrix.IsSymm, transpose_sub, symmetric, transpose_smul, transpose_one]
  · intro x
    have hxx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, pow_two]
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, mul_comm, ← div_eq_mul_inv, hxx]
    exact lower P hT hB hε hτ x

/-! ## The new center and the scalar at the minimum -/

def center (T e : Fin d → ℝ) (ε τ : ℝ) : Fin d → ℝ :=
  e - (gram P T ε τ)⁻¹ *ᵥ linear P T τ

def offset (T : Fin d → ℝ) (_e : Fin d → ℝ) (ε τ : ℝ) : ℝ :=
  constant P τ - linear P T τ ⬝ᵥ (gram P T ε τ)⁻¹ *ᵥ linear P T τ

private theorem complete_matrix (G : Matrix (Fin d) (Fin d) ℝ)
    (b x : Fin d → ℝ) (c : ℝ) (hs : Gᵀ = G) (hg : G.PosDef) :
    x ⬝ᵥ G *ᵥ x + 2 * (b ⬝ᵥ x) + c =
      (x + G⁻¹ *ᵥ b) ⬝ᵥ G *ᵥ (x + G⁻¹ *ᵥ b) + (c - b ⬝ᵥ G⁻¹ *ᵥ b) := by
  have hb : G *ᵥ G⁻¹ *ᵥ b = b := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'), one_mulVec]
  have hm : G⁻¹ *ᵥ b ⬝ᵥ G *ᵥ x = b ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, hb]
  rw [mulVec_add, hb, add_dotProduct, dotProduct_add, dotProduct_add, hm,
    dotProduct_comm x b, dotProduct_comm (G⁻¹ *ᵥ b) b]
  ring

theorem completed_real (e : Fin d → ℝ) (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2)
    (y : Fin d → ℝ) :
    form P T ε τ (y - e) =
      (y - center P T e ε τ) ⬝ᵥ gram P T ε τ *ᵥ (y - center P T e ε τ) +
        offset P T e ε τ := by
  rw [form_eq, center, offset, sub_sub_eq_add_sub, add_sub_right_comm]
  exact complete_matrix _ _ _ _ (symmetric P T ε τ) (posDef P hT hε hτ)

/-- The exact expression in the real-node integrand. -/
theorem completed (e : Fin d → ℝ) (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2)
    (y : Lattice d) :
    P.diagonal T e ε y - τ * P.cross T e y =
      ((fun i => (y i : ℝ)) - center P T e ε τ) ⬝ᵥ gram P T ε τ *ᵥ
        ((fun i => (y i : ℝ)) - center P T e ε τ) + offset P T e ε τ :=
  completed_real P e hT hε hτ (fun i => y i)

theorem at_center (e : Fin d → ℝ) (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) :
    form P T ε τ (center P T e ε τ - e) = offset P T e ε τ := by
  rw [completed_real P e hT hε hτ, sub_self, zero_dotProduct, zero_add]

theorem offset_lower (e : Fin d → ℝ) (hT : ∀ i, 0 < T i) (hε : 2 ≤ ε) (hτ : |τ| ≤ 2) :
    -3 * (d : ℝ) ≤ offset P T e ε τ := by
  rw [← at_center P e hT hε hτ]
  let z := scaled T (center P T e ε τ - e)
  have h := (P.realPart_bounds hε z (τ : ℂ)).1
    (by rwa [Complex.norm_real, Real.norm_eq_abs])
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at h
  change _ ≤ P.diagonalForm ε z - τ * P.crossForm z
  linarith [show 0 ≤ ∑ i, z i ^ 2 from sum_nonneg fun _ _ => sq_nonneg _]

/-! ## The actual interpolation grids -/

open DLog.PairCombine (Window DampingIndex PhaseIndex dampingPoint phasePoint)

variable {L C : ℕ}

theorem phasePoint_mem (k : PhaseIndex C) : phasePoint k ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  rw [phasePoint, AnalyticSums.realGrid, zero_add]
  refine ⟨by positivity, ?_⟩
  have hk : k.val ≤ 64 * C := Nat.le_of_lt_succ k.isLt
  have hc : (k.val : ℝ) ≤ (↑(64 * C : ℕ) : ℝ) := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤
    (1 / 4 : ℝ) / (↑(64 * C : ℕ) : ℝ))).trans ?_
  by_cases hz : 64 * C = 0
  · rw [hz, Nat.cast_zero, mul_zero]
    norm_num
  · exact (div_mul_cancel₀ _ (by exact_mod_cast hz : (↑(64 * C : ℕ) : ℝ) ≠ 0)).le

theorem phasePoint_abs (k : PhaseIndex C) : |phasePoint k| ≤ 2 := by
  rw [abs_of_nonneg (phasePoint_mem k).1]
  exact (phasePoint_mem k).2.trans (by norm_num)

theorem completed_node (e : Fin d → ℝ) (hT : ∀ i, 0 < T i)
    (j : DampingIndex L) (k : PhaseIndex C) (y : Lattice d) :
    let β := center P T e (dampingPoint j) (phasePoint k)
    let G := gram P T (dampingPoint j) (phasePoint k)
    let δ := offset P T e (dampingPoint j) (phasePoint k)
    let v := (fun i => (y i : ℝ)) - β
    P.diagonal T e (dampingPoint j) y - phasePoint k * P.cross T e y =
      v ⬝ᵥ G *ᵥ v + δ :=
  completed P e hT (AnalyticSums.damping_node_ge L j) (phasePoint_abs k) y

/-- Exact square completion inside the untruncated paired sample. -/
theorem atReal_eq {X : Type*} (S : Finset X) (χ : X → Lattice d → ℂ)
    (W : Window d) (hT : ∀ i, 0 < W.width i) (j : DampingIndex L) (k : PhaseIndex C) :
    let β := center P W.width W.center (dampingPoint j) (phasePoint k)
    let G := gram P W.width (dampingPoint j) (phasePoint k)
    let δ := offset P W.width W.center (dampingPoint j) (phasePoint k)
    PairCombine.atReal S χ W P j k = ∑ x ∈ S, ∑' y,
      χ x y * (Real.exp (-Real.pi * (((fun i => (y i : ℝ)) - β) ⬝ᵥ
        G *ᵥ ((fun i => (y i : ℝ)) - β) + δ)) : ℂ) := by
  exact sum_congr rfl fun x _ => tsum_congr fun y => by rw [completed_node P _ hT j k y]

end
end DLog.PairGram
