import DLog.SharpLimits
import DLog.SharpProducts
import DLog.SharpNodes
import DLog.DigitPhase
import DLog.SplitCost
import DLog.PairGramInput
import DLog.Polyspace.ContinuousWindow
import DLog.Polyspace.FacePaths
import DLog.Polyspace.PrefixBlocks
import DLog.Polyspace.Subdivision

/-!
# Work of the continuous two-prefix algorithm

This is a weighted count for the polynomial-space algorithm over a field
of order `Q`. The arithmetic search and the positive Fourier transforms
are charged separately. Only the latter use the lattice and face bounds.

The count uses the bisection log, the active pairs of digit boxes, the
individual side lengths and the integer subdivision algorithm. Finite sets
and sums describe indices. They do not prescribe storage of those sets.
The Turing-machine implementation, its bit cost per local operation and
its space bound are treated separately in the paper.
-/

namespace DLog.ContinuousCost

open Finset Filter
open DLog.Cost (dimension scale H naturalScale)

variable {n r : ℕ}

/-! ## Integer parameters and the range of auxiliary primes -/

def digits (n : ℕ) := dimension n 3

abbrev rank (n : ℕ) := digits n + digits n

theorem rank_eq (n : ℕ) : rank n = 2 * digits n := (two_mul _).symm

def radix (n : ℕ) := 2 ^ (n ⌈/⌉ digits n)

/-- Upper bound on the sum of the digit exponents in one lifted term. -/
def exponent (n : ℕ) := digits n ^ 2 * radix n ^ 2 + digits n * radix n

/-- The cap for both the shift search and the auxiliary prime scans. -/
def limit (n : ℕ) := (exponent n + 1) * (n + 1) ^ 10

def bits (n r : ℕ) := n + Nat.clog 2 r

def grid (n r : ℕ) := 128 * (bits n r + 1)

def precision (n r : ℕ) := bits n r + rank n * Nat.clog 2 (grid n r)

private theorem digit_bounds (hn : 2 ≤ n) : 0 < digits n ∧ digits n ≤ n :=
  Cost.dimension_bounds hn 3

private theorem balanced (hn : 2 ≤ n) :
    n ≤ digits n ^ 2 * Nat.clog 2 n ∧ digits n ^ 2 * Nat.clog 2 n ≤ 8 * n :=
  Cost.dimension_square_bounds hn (le_refl 3) (by decide)

theorem rank_pos (hn : 2 ≤ n) : 0 < rank n :=
  (digit_bounds hn).1.trans_le (Nat.le_add_right _ _)

theorem rank_le (hn : 2 ≤ n) : rank n ≤ 6 * scale n := by
  rw [rank_eq]
  exact SharpNodes.dim_le hn (digit_bounds hn).1 (balanced hn).1 (balanced hn).2

theorem radix_le (hn : 2 ≤ n) : radix n ≤ 2 ^ scale n :=
  Nat.pow_le_pow_right (by decide)
    (SharpProducts.digit_bits_le_scale (digit_bounds hn).1 (balanced hn).1)

/-- The scan cap differs from the height in the asymptotic theorem by
at most a fixed polynomial, uniformly in the extension degree. -/
theorem limit_le (hn : 2 ≤ n) : limit n ≤ n ^ 20 * H n (digits n) := by
  have ht : exponent n + 1 ≤ H n (digits n) := by
    change exponent n + 1 ≤ 1 + 2 * n + n * exponent n
    have := Nat.le_mul_of_pos_left (exponent n) (show 0 < n by omega)
    omega
  have hpow : (n + 1) ^ 10 ≤ n ^ 20 :=
    (Nat.pow_le_pow_left (show n + 1 ≤ n ^ 2 by nlinarith) 10).trans_eq
      (pow_mul n 2 10).symm
  rw [limit, mul_comm]
  exact Nat.mul_le_mul hpow ht

theorem bits_le (hn : 2 ≤ n) (hr : r ≤ limit n) : bits n r ≤ 32 * n := by
  obtain ⟨hd, hdn⟩ := digit_bounds hn
  have hb : n ⌈/⌉ digits n ≤ n := (ceilDiv_le_iff_le_mul hd).mpr
    (Nat.le_mul_of_pos_left _ hd)
  have hcap : r ≤ 2 ^ (20 * Nat.clog 2 n +
      (3 + 3 * Nat.clog 2 n + 2 * (n ⌈/⌉ digits n))) := by
    rw [pow_add, mul_comm 20, pow_mul]
    exact (hr.trans (limit_le hn)).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _)
        (Cost.H_le_unbalanced hn hdn))
  have hr' := Nat.clog_le_of_le_pow hcap
  have hl := (Cost.clog_bounds hn).2
  unfold bits
  omega

theorem precision_lower (n r : ℕ) : 2 * rank n ≤ precision n r := by
  have h : 2 ≤ Nat.clog 2 (grid n r) := by
    have hg : 2 ^ 2 ≤ grid n r := by unfold grid; omega
    simpa only [Nat.clog_pow 2 2 (by decide)] using Nat.clog_mono_right 2 hg
  unfold precision
  rw [mul_comm 2]
  exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_left _ _)

theorem precision_per_rank (hn : 2 ≤ n) (hr : r ≤ limit n) :
    precision n r ≤ 64 * rank n * scale n := by
  unfold precision
  rw [rank_eq]
  exact SharpNodes.precision_le hn (digit_bounds hn).1
    (balanced hn).1 (balanced hn).2 (bits_le hn hr)

/-- The Taylor degree and face vector length are linear in the bit length
up to absolute constant factors. -/
theorem precision_le (hn : 2 ≤ n) (hr : r ≤ limit n) :
    precision n r ≤ 80 * n := by
  have hb := bits_le hn hr
  have hg : Nat.clog 2 (grid n r) ≤ 13 + Nat.clog 2 n := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have := Nat.le_pow_clog (by decide : 1 < 2) n
    unfold grid
    norm_num
    omega
  have hs : scale n ≤ n + 1 := by
    have h := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left n (Cost.clog_bounds hn).2)
    rw [Nat.sqrt_eq] at h
    unfold scale
    omega
  have hd := (digit_bounds hn).2
  have ht := (Cost.balance (digit_bounds hn).1 (balanced hn).1 (balanced hn).2).2
  unfold precision
  rw [rank_eq]
  have hk := Nat.mul_le_mul_left (2 * digits n) hg
  rw [mul_add, mul_assoc 2 _ (Nat.clog 2 n)] at hk
  omega

/-! ## Scale, endpoint, sign and subdivision indices -/

/-- The least dyadic scale whose square reaches the grid parameter. -/
def mesh (n r : ℕ) := 2 ^ ((Nat.clog 2 (grid n r) + 1) / 2)

theorem mesh_spec (n r : ℕ) : grid n r ≤ mesh n r ^ 2 ∧
    ∀ j : ℕ, grid n r ≤ (2 ^ j) ^ 2 → mesh n r ≤ 2 ^ j := by
  constructor
  · rw [mesh, ← pow_mul, ← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    omega
  · intro j hj
    rw [← pow_mul, ← Nat.clog_le_iff_le_pow (by decide : 1 < 2)] at hj
    exact Nat.pow_le_pow_right (by decide) (by omega)

def levels (n r length : ℕ) := Nat.clog 2 (2 * mesh n r * length)

/-- One coarse window, or a level and two independent sign choices. -/
abbrev Axis (n r length : ℕ) := ContinuousWindow.Choice (bits n r) length

abbrev Sides (n : ℕ) := Fin (rank n) → ℕ

abbrev Window (n r : ℕ) (L : Sides n) := ContinuousWindow.Group (bits n r) L

theorem levels_eq (n r length : ℕ) :
    PairProducts.levels (ContinuousWindow.precision (bits n r)) length = levels n r length := by
  rw [PairProducts.levels, PairProducts.A, ContinuousWindow.precision_eq]
  rfl

theorem axis_card (n r length : ℕ) :
    Fintype.card (Axis n r length) = 1 + 4 * levels n r length := by
  change Fintype.card (ContinuousWindow.Choice (bits n r) length) = _
  rw [ContinuousWindow.card_choice, levels_eq]

theorem axis_le {length : ℕ} (hn : 2 ≤ n) (hr : r ≤ limit n)
    (hl : length ≤ radix n) : Fintype.card (Axis n r length) ≤ 64 * scale n := by
  have hg : Nat.clog 2 (grid n r) ≤ 13 * scale n :=
    SharpNodes.log_base_le hn (bits_le hn hr)
  have hm : levels n r length ≤ 1 + ((Nat.clog 2 (grid n r) + 1) / 2) + scale n := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul_left _ (hl.trans (radix_le hn))
  have hs : 0 < scale n := by unfold scale; omega
  rw [axis_card]
  omega

variable {L : Sides n}

theorem windows_le (hn : 2 ≤ n) (hr : r ≤ limit n) (hl : ∀ i, L i ≤ radix n) :
    Fintype.card (Window n r L) ≤ (64 * scale n) ^ rank n := by
  rw [Fintype.card_pi]
  simpa only [card_univ, Fintype.card_fin] using
    prod_le_pow_card univ (fun i => Fintype.card (Axis n r (L i))) (64 * scale n)
      (fun i _ => axis_le hn hr (hl i))

def fine (w : Window n r L) : ℕ := (univ.filter fun i => (w i).isSome).card

theorem fine_le (w : Window n r L) : fine w ≤ rank n :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

/-- The coarse coordinates consume one unit of squared radius each.
Each remaining axis has two independent integration variables. -/
def remaining (w : Window n r L) := 1024 * precision n r - (rank n - fine w)

def slabs (w : Window n r L) :=
  Subdivision.tuples 1 (Subdivision.width (rank n) (precision n r)) (2 * fine w) (remaining w)

def slabVisits (w : Window n r L) :=
  Subdivision.visits 1 (Subdivision.width (rank n) (precision n r)) (2 * fine w) (remaining w)

theorem slabs_le (hn : 2 ≤ n) (w : Window n r L) :
    (slabs w).card ≤ 2 ^ (15 * rank n) :=
  Subdivision.card_le (rank_pos hn) (precision_lower n r)
    (Nat.mul_le_mul_left _ (fine_le w)) (Nat.sub_le _ _) 1

theorem slabVisits_le (hn : 2 ≤ n) (w : Window n r L) :
    slabVisits w ≤ (2 * rank n + 1) * 2 ^ (15 * rank n) :=
  (Subdivision.visits_le (rank_pos hn) (precision_lower n r)
    (Nat.mul_le_mul_left _ (fine_le w)) (Nat.sub_le _ _) 1).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (fine_le w)) _))

/-- Membership in a retained slab includes the unit-length directions
of every coarse coordinate in the squared endpoint cutoff. -/
theorem mem_slabs (hn : 2 ≤ n) (w : Window n r L) (j : Fin (2 * fine w) → ℕ) :
    List.ofFn j ∈ slabs w ↔
      (∀ i, 1 ≤ j i) ∧ (rank n - fine w) +
        (∑ i, (j i * Subdivision.width (rank n) (precision n r)) ^ 2) ≤
          1024 * precision n r := by
  have hw := Subdivision.width_pos (rank_pos hn) (precision_lower n r)
  have hp := precision_lower n r
  exact Subdivision.mem_cells hw
    (show rank n - fine w ≤ 1024 * precision n r by omega) j

/-! ## Reduction and the complete shifted enumeration tree -/

open RationalGeometry (QMat QV castMatrix)

/-- The HKZ calls in the alternating dual recursion include their internal
shortest-vector nodes and a separate confirmation of the output. -/
def reductions (n : ℕ) :=
  (rank n + 1) * (64 ^ rank n * rank n ^ digits n)

/-- The larger radius of the continuous method has squared value `4096 λ`. -/
def radiusSq (n r : ℕ) : ℚ := 4096 * (precision n r : ℚ)

def nodes (n : ℕ) := (2 ^ 36 * scale n) ^ digits n

theorem reductions_le (hn : 2 ≤ n) : reductions n ≤ nodes n := by
  have h₁ : rank n + 1 ≤ 2 ^ rank n := Nat.lt_two_pow_self
  have h₂ := rank_le hn
  refine (Nat.mul_le_mul h₁
    (Nat.mul_le_mul_left (64 ^ rank n) (Nat.pow_le_pow_left h₂ (digits n)))).trans ?_
  rw [rank_eq, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (by linarith : (2:ℕ)^2 * (64^2 * (6 * scale n)) ≤
    2 ^ 36 * scale n) _

theorem measured_reductions_le (n : ℕ) (A : QMat (digits n)) (W : QV (rank n)) :
    (Measured.changes (digits n) A W).2 ≤ reductions n := by
  have he : reductions n =
      (2 * digits n + 1) * (64 ^ (2 * digits n) * (2 * digits n) ^ digits n) := by
    rw [reductions, rank_eq]
  rw [he]
  exact Measured.changes_le A W

private theorem width_sq {D L S : ℕ} {R : ℝ} (hD : 0 < D) (hd : D ≤ 6 * S)
    (hl : L ≤ 64 * D * S) (hR : R ^ 2 = 4096 * (L : ℝ)) :
    (2 * max (Real.sqrt D) (R / Real.sqrt D)) ^ 2 ≤ (2 : ℝ) ^ 20 * S := by
  have hd' : (D : ℝ) ≤ 6 * S := by exact_mod_cast hd
  have hl' : (L : ℝ) ≤ 64 * D * S := by exact_mod_cast hl
  have hp : (0 : ℝ) < D := by exact_mod_cast hD
  rw [mul_pow]
  rcases le_total (R / Real.sqrt D) (Real.sqrt D) with h | h
  · rw [max_eq_left h, Real.sq_sqrt hp.le]
    linarith [Nat.cast_nonneg (α := ℝ) S]
  · rw [max_eq_right h, div_pow, Real.sq_sqrt hp.le, hR, ← mul_div_assoc, div_le_iff₀ hp]
    linarith

/-- The factor for all enumeration depths, including the empty prefix. -/
theorem volume_le (hn : 2 ≤ n) (hr : r ≤ limit n) :
    let D := rank n
    let R := Real.sqrt (radiusSq n r : ℝ)
    let θ := max (Real.sqrt D) (R / Real.sqrt D)
    ((D : ℝ) + 1) * Real.exp (Real.pi * D) * (2 * θ) ^ D ≤ (nodes n : ℝ) := by
  intro D R θ
  have hR : R ^ 2 = 4096 * (precision n r : ℝ) := by
    unfold R radiusSq
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hw : (2 * θ) ^ 2 ≤ (2 : ℝ) ^ 20 * scale n :=
    width_sq (rank_pos hn) (rank_le hn) (precision_per_rank hn hr) hR
  have he : Real.exp (Real.pi * D) ≤ ((2 : ℝ) ^ 7) ^ D := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Precision.exp_pi_le.trans (by norm_num)) _
  have hdepth : (D : ℝ) + 1 ≤ 2 ^ D := by
    exact_mod_cast (show D + 1 ≤ 2 ^ D from Nat.lt_two_pow_self)
  have hd : D = 2 * digits n := rank_eq n
  have hp : (2 * θ) ^ D ≤ ((2 : ℝ) ^ 20 * scale n) ^ digits n := by
    rw [hd, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hw _
  refine (mul_le_mul (mul_le_mul hdepth he (Real.exp_pos _).le (by positivity))
    hp (by positivity) (by positivity)).trans_eq ?_
  rw [hd, pow_mul (2 : ℝ) 2, pow_mul ((2 : ℝ) ^ 7) 2, ← mul_pow, ← mul_pow, nodes]
  push_cast
  congr 1
  ring

/-- Applies to the rational interval search with any center, including
shifts outside a fundamental region. It counts every internal node. -/
theorem rational_visits_le {α : Type*} {G : Enumeration.Reduction α} {x : α}
    {k : ℕ} {u v : List ℝ} (hn : 2 ≤ n) (hr : r ≤ limit n)
    (run : Enumeration.Run G x k u v) (hd : (G.input x).length = rank n)
    (c : List ℤ → ℚ) {sq : List ℚ} (hs : ∀ a ∈ sq, 0 < a)
    (hm : ExactBall.lengths sq = (v ++ Enumeration.dual u).reverse) :
    ExactBall.rationalVisits c sq (radiusSq n r) ≤ nodes n := by
  rw [ExactBall.rationalVisits_eq c hs (by unfold radiusSq; positivity), hm]
  apply Nat.cast_le (α := ℝ) |>.mp
  have hw := ExactBall.inBall (fun z => (c z : ℝ)) run.order.2 (Real.sqrt (radiusSq n r : ℝ))
  exact (run.weighted_visits_le Box.gaussianMass hd (rank_pos hn)
    (Real.sqrt_nonneg _) hw).trans (volume_le hn hr)

/-- Rational form of the closed-ball traversal after the computed
partial dualization. The reference centers need not be integral. -/
def tree (n r : ℕ) (A : QMat (digits n)) (c : QV (digits n)) (W a : QV (rank n)) :=
  let C := Direct.changes (digits n) A W
  let F := (RationalProducts.basis A W).submatrix C.order C.order * C.M.map (Int.castRingHom ℚ)
  let shift := RationalProducts.shift c W a ∘ C.order
  let ξ := RationalProducts.frequency (digits n) (digits n) W a ∘ C.order
  ExactBall.rationalVisits (RationalCenters.center C.k C.l F shift ξ)
    (RationalCenters.axisSq C.k C.l F) (radiusSq n r)

/-- No reduction trace or node bound needs to be supplied for these inputs. -/
theorem tree_le (hn : 2 ≤ n) (hr : r ≤ limit n)
    (A : QMat (digits n)) (c : QV (digits n)) (W a : QV (rank n))
    (hW : ∀ i, 0 < W i) : tree n r A c W a ≤ nodes n := by
  obtain ⟨F, hF⟩ := Direct.valid (digits n) A W hW
  let M := (RationalProducts.basis A W).submatrix F.order F.order * F.M.map (Int.castRingHom ℚ)
  have he : F.basis = castMatrix M := by
    unfold M
    rw [Precision.Frame.basis, Precision.changedBasis, RationalGeometry.cast_mul,
      ← RationalProducts.cast_basis A W]
    congr 1
  have hp : Triangular.Positive (F.U * castMatrix M) := by
    rw [← he]
    exact F.triangular
  have hs := RationalCenters.axisSq_pos F.k F.l F.orthogonal hp
  have hm := RationalCenters.axisSq_eq F.k F.l F.orthogonal hp
  rw [← he] at hm
  have hd : (F.reduction.input F.input).length = rank n := F.dim
  rw [tree, hF]
  exact rational_visits_le hn hr F.run hd _ hs hm

/-- Rational widths and reference centers for the same choices as
the continuous expansion. Both orientation bits are included in the
indices even though the direction does not enter the reference center. -/
def widths (w : Window n r L) : QV (rank n) := fun i =>
  PairGramInput.axisWidth (ContinuousWindow.axis (w i))

def centers (z : Fin (rank n) → ℤ) (w : Window n r L) : QV (rank n) := fun i =>
  PairGramInput.axisCenter (z i) (ContinuousWindow.axis (w i))

theorem widths_eq (w : Window n r L) (i : Fin (rank n)) :
    (widths w i : ℝ) = PairInterval.width (ContinuousWindow.axis (w i)) :=
  PairGramInput.axisWidth_eq _

theorem centers_eq (z : Fin (rank n) → ℤ) (w : Window n r L) (i : Fin (rank n)) :
    (centers z w i : ℝ) = PairInterval.center (z i) (ContinuousWindow.axis (w i)) :=
  PairGramInput.axisCenter_eq _ _

theorem widths_pos (hl : ∀ i, 0 < L i) (w : Window n r L) (i : Fin (rank n)) :
    0 < widths w i := by
  apply (Rat.cast_pos (K := ℝ)).mp
  rw [widths_eq]
  exact PairInterval.width_pos (hl i) _

/-! ## Operations at a visited node -/

/-- The scan of all faces for denominators, followed by the path sum at
all vertices. Each axis has two variables, including one unused unit variable
for a coarse axis. The numerical reference may omit these dummy variables. -/
def faceUnits (s : ℕ) := 2 * 3 ^ s + 2 ^ (5 * s + 2)

theorem face_cost {ι R : Type*} [LinearOrder ι] [Semiring R]
    (w : Finset ι → Finset ι → ι → Bool → R) (v : Finset ι → R) (S : Finset ι) :
    2 * 3 ^ S.card + ((FacePaths.cube w v S).work + 1) ≤ faceUnits S.card ∧
      (FacePaths.cube w v S).stack ≤ 5 * S.card + 2 :=
  ⟨Nat.add_le_add_left (FacePaths.cube_cost w v S).1 _, (FacePaths.cube_cost w v S).2⟩

/-- Even in the singular case the extra moment order is bounded by the
total number of variables, which is at most twice the lattice rank. -/
theorem vector_length_le (hn : 2 ≤ n) (hr : r ≤ limit n) :
    2 ^ 20 * precision n r + 2 * rank n + 1 ≤ 2 ^ 27 * n := by
  have hd : rank n ≤ 2 * n := by rw [rank_eq]; exact Nat.mul_le_mul_left _ (digit_bounds hn).2
  have hp := precision_le hn hr
  omega

theorem faceUnits_le (hn : 2 ≤ n) :
    faceUnits (2 * rank n) ≤ 2 ^ (12 * rank n) := by
  let s := 2 * rank n
  have hs : s = 2 * rank n := rfl
  have hd : 2 ≤ rank n := by have := digit_bounds hn; rw [rank_eq]; omega
  have h₁ : 2 * 3 ^ s ≤ 2 ^ (5 * s + 2) := by
    refine (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) s)).trans ?_
    rw [← pow_mul, mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2 ^ (5 * s + 2) + 2 ^ (5 * s + 2) := Nat.add_le_add_right h₁ _
    _ = 2 ^ (5 * s + 2 + 1) := by rw [← mul_two, pow_succ _ (5 * s + 2)]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-! ## Charges at one positive frequency -/

/-- All bounds are uniform in the rational phase, so the same cost
analysis covers arbitrary residues of the digit bases at the chosen root. -/
structure Phase (n : ℕ) where
  matrix : QMat (digits n)
  linear : QV (digits n)

/-- Charge the measured reduction and the exact rational search. Allow
a full face calculation for each visit, even an internal node. -/
def groupUnits (z : Fin (rank n) → ℤ) (P : Phase n) (w : Window n r L) : ℕ :=
  let W := widths w
  1 + (Measured.changes (digits n) P.matrix W).2 +
    tree n r P.matrix P.linear W (centers z w) * faceUnits (2 * rank n)

theorem groupUnits_le (hn : 2 ≤ n) (hr : r ≤ limit n) (hl : ∀ i, 0 < L i)
    (z : Fin (rank n) → ℤ) (P : Phase n) (w : Window n r L) :
    groupUnits z P w ≤ (2 ^ 62 * scale n) ^ digits n := by
  have hh := (measured_reductions_le n P.matrix (widths w)).trans (reductions_le hn)
  have htree := tree_le hn hr P.matrix P.linear (widths w) (centers z w) (widths_pos hl w)
  have hsum := Nat.mul_le_mul htree (faceUnits_le hn)
  have h₁ : 1 ≤ nodes n := by
    unfold nodes scale
    exact Nat.one_le_pow _ _ (by positivity)
  have hd := (digit_bounds hn).1
  have h₂ : nodes n ≤ nodes n * 2 ^ (12 * rank n) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  calc
    groupUnits z P w ≤ 1 + nodes n + nodes n * 2 ^ (12 * rank n) :=
      Nat.add_le_add (Nat.add_le_add_left hh 1) hsum
    _ ≤ nodes n * 2 ^ (12 * rank n) * 4 := by omega
    _ ≤ nodes n * 2 ^ (12 * rank n) * 2 ^ (2 * digits n) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 2 ≤ 2 * digits n by omega))
    _ = _ := by
      rw [nodes, rank_eq, ← mul_assoc 12, pow_mul (2 : ℕ) (12 * 2),
        pow_mul (2 : ℕ) 2, ← mul_pow, ← mul_pow]
      congr 1
      ring

/-- The subdivision scan counts partial assignments, then each retained
tuple is charged once for the corresponding lattice computation. -/
def windowUnits (z : Fin (rank n) → ℤ) (P : Phase n) (w : Window n r L) : ℕ :=
  1 + slabVisits w + (slabs w).card * groupUnits z P w

/-- A subdivision walk with the fixed cost of this window at each
leaf accounts exactly for the allocated charge, apart from the initial
unit of setup. The reference lattice is shared across these leaves. -/
theorem windowUnits_walk (z : Fin (rank n) → ℤ) (P : Phase n) (w : Window n r L) :
    let scan := Subdivision.walk 1 (Subdivision.width (rank n) (precision n r))
      (2 * fine w) (remaining w) (fun _ => groupUnits z P w)
    windowUnits z P w = 1 + scan.2 + scan.1 := by
  simp only [Subdivision.walk_eq, sum_const, smul_eq_mul, windowUnits, slabs, slabVisits]

theorem windowUnits_le (hn : 2 ≤ n) (hr : r ≤ limit n) (hl : ∀ i, 0 < L i)
    (z : Fin (rank n) → ℤ) (P : Phase n) (w : Window n r L) :
    windowUnits z P w ≤ (2 ^ 94 * scale n) ^ digits n := by
  let U := (2 ^ 62 * scale n) ^ digits n
  have hd := (digit_bounds hn).1
  have hs : 0 < scale n := by unfold scale; omega
  have hg : 2 * rank n + 1 ≤ U := by
    refine (Nat.lt_two_pow_self (n := 2 * rank n)).trans_le ?_
    rw [rank_eq, ← mul_assoc, pow_mul (2 : ℕ) (2 * 2)]
    exact Nat.pow_le_pow_left ((by decide : 2 ^ (2 * 2) ≤ 2 ^ 62).trans
      (Nat.le_mul_of_pos_right _ hs)) _
  have hv := (slabVisits_le hn w).trans (Nat.mul_le_mul_right _ hg)
  have ht := Nat.mul_le_mul (slabs_le hn w) (groupUnits_le hn hr hl z P w)
  have hu : 1 ≤ U * 2 ^ (15 * rank n) :=
    Nat.mul_pos (by omega) (by positivity)
  calc
    windowUnits z P w ≤ 1 + U * 2 ^ (15 * rank n) + 2 ^ (15 * rank n) * U :=
      Nat.add_le_add (Nat.add_le_add_left hv 1) ht
    _ ≤ U * 2 ^ (15 * rank n) * 4 := by rw [mul_comm (2 ^ (15 * rank n)) U]; omega
    _ ≤ U * 2 ^ (15 * rank n) * 2 ^ (2 * digits n) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 2 ≤ 2 * digits n by omega))
    _ = _ := by
      unfold U
      rw [rank_eq, ← mul_assoc 15, pow_mul (2 : ℕ) (15 * 2),
        pow_mul (2 : ℕ) 2, ← mul_pow, ← mul_pow]
      congr 1
      ring

/-- The parameter `A` allows any additional fixed exponential weight in
the rank for local lattice work. Taking it to be zero suffices for
the operation prices above. -/
def positive (A n r : ℕ) (L : Sides n) (z : Fin (rank n) → ℤ) (P : Phase n) :=
  2 ^ (A * rank n) * ∑ w : Window n r L, windowUnits z P w

def coefficient (A : ℕ) := 2 ^ (106 + 2 * A)

def core (n A : ℕ) := (coefficient A * scale n ^ 3) ^ digits n

theorem positive_le (hn : 2 ≤ n) (hr : r ≤ limit n)
    (hl : ∀ i, 0 < L i ∧ L i ≤ radix n)
    (A : ℕ) (z : Fin (rank n) → ℤ) (P : Phase n) :
    positive A n r L z P ≤ core n A := by
  have hc := windows_le hn hr (L := L) (fun i => (hl i).2)
  have hsum := sum_le_card_nsmul (univ : Finset (Window n r L))
    (windowUnits z P) _ (fun w _ => windowUnits_le hn hr (fun i => (hl i).1) z P w)
  rw [card_univ, smul_eq_mul] at hsum
  have hu := hsum.trans (Nat.mul_le_mul_right _ hc)
  refine (Nat.mul_le_mul_left (2 ^ (A * rank n)) hu).trans_eq ?_
  rw [rank_eq, ← mul_assoc A, pow_mul (2 : ℕ) (A * 2),
    pow_mul _ 2 (digits n), ← mul_pow, ← mul_pow, core, coefficient, pow_add, mul_comm A 2]
  congr 1
  ring

/-! ## The nested arithmetic loops -/

/-- Frequencies are indexed from zero. Each frequency gets its own
phase data. One selected set of auxiliary primes is used per prefix. -/
structure Schedule (n : ℕ) where
  selected : ℕ → Finset ℕ
  phase : ℕ → ℕ → ℕ → Phase n

def primes (S : Schedule n) (U : ℕ) := (S.selected U) ∩ Icc 1 (limit n)

/-- A selection within the search range contributes every chosen
modulus, with no extra hypotheses about how the shift was found. -/
theorem primes_eq (S : Schedule n) (U : ℕ)
    (h : ∀ r ∈ S.selected U, 1 ≤ r ∧ r ≤ limit n) :
    primes S U = S.selected U := by
  exact inter_eq_left.mpr (fun r hr => mem_Icc.mpr (h r hr))

theorem primes_le (S : Schedule n) (U : ℕ) : (primes S U).card ≤ limit n :=
  calc
    _ ≤ (Icc 1 (limit n)).card := card_le_card inter_subset_right
    _ = _ := by rw [Nat.card_Icc]; omega

theorem prime_le {S : Schedule n} {U : ℕ} (hr : r ∈ primes S U) : r ≤ limit n :=
  (mem_Icc.mp (mem_inter.mp hr).2).2

/-- Negative Fourier coefficients use one full pass of length `r-1`
for each frequency of the current box. -/
def boxUnits (A : ℕ) (S : Schedule n) (U V r : ℕ) (j : Fin (digits n) × Fin (digits n)) :=
  let L := DigitPhase.lengths (radix n) U V j
  let z := DigitPhase.corner (radix n) U V j
  (r - 1) ^ 2 + ∑ t ∈ range (r - 1), positive A n r L z (S.phase U r t)

/-- One rescan of the full prime range, a generator search and the
nonempty product boxes. The rescan has no Fourier evaluation. -/
def primeUnits (A : ℕ) (S : Schedule n) (U V r : ℕ) :=
  limit n ^ 2 + r ^ 2 +
    ∑ j ∈ DigitBoxes.activePairs (digits n) (radix n) U V, boxUnits A S U V r j

/-- A cubic allowance for scanning shifts, candidates and trial points.
The extra square covers the initial pass over the chosen blocks. -/
def prefixUnits (A : ℕ) (S : Schedule n) (U V : ℕ) :=
  1 + limit n ^ 3 + limit n ^ 2 + ∑ r ∈ primes S U, primeUnits A S U V r

/-- Cost of the full-prefix test and every bisection call. Each arithmetic
unit has weight `n^a`. Repeated queries are charged with multiplicity. -/
noncomputable def work (Q A a : ℕ) (count : ℕ → ℕ) (S : Schedule (Nat.clog 2 Q)) :=
  Nat.clog 2 Q ^ a *
    ((Budget.solveLog Q count).1.map fun U => prefixUnits A S U (Q - 1)).sum

theorem boxUnits_le (hn : 2 ≤ n) (hr : r ≤ limit n) (A : ℕ)
    (S : Schedule n) {U V : ℕ} {j : Fin (digits n) × Fin (digits n)}
    (hj : j ∈ DigitBoxes.activePairs (digits n) (radix n) U V) :
    boxUnits A S U V r j ≤ limit n ^ 2 + limit n * core n A := by
  have hb : 0 < radix n := by unfold radix; positivity
  have hl := DigitPhase.length_bounds hb hj
  have hq := (Nat.sub_le r 1).trans hr
  unfold boxUnits
  dsimp only
  refine Nat.add_le_add (Nat.pow_le_pow_left hq _) ?_
  refine (sum_le_card_nsmul _ _ _ (fun t _ => positive_le hn hr hl A _ (S.phase U r t))).trans ?_
  rw [card_range, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hq

def perPrime (n A : ℕ) :=
  limit n ^ 2 + limit n ^ 2 + n ^ 2 * (limit n ^ 2 + limit n * core n A)

theorem primeUnits_le (hn : 2 ≤ n) (hr : r ≤ limit n)
    (A : ℕ) (S : Schedule n) (U V : ℕ) :
    primeUnits A S U V r ≤ perPrime n A := by
  have hbox : (DigitBoxes.activePairs (digits n) (radix n) U V).card ≤ n ^ 2 :=
    (DigitBoxes.card_activePairs_le ..).trans (Nat.pow_le_pow_left (digit_bounds hn).2 _)
  refine Nat.add_le_add (Nat.add_le_add_left (Nat.pow_le_pow_left hr _) _) ?_
  exact (sum_le_card_nsmul _ _ _ (fun _ hj => boxUnits_le hn hr A S hj)).trans
    (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hbox)

theorem prefixUnits_le (hn : 2 ≤ n) (A : ℕ) (S : Schedule n) (U V : ℕ) :
    prefixUnits A S U V ≤ n ^ 4 * (limit n ^ 3 + limit n ^ 2 * core n A) := by
  have hp : 0 < limit n := by unfold limit; positivity
  have hsq : limit n ^ 2 ≤ limit n ^ 3 := Nat.pow_le_pow_right hp (by decide)
  have hone : 1 ≤ limit n ^ 3 := Nat.one_le_pow _ _ hp
  have hsum : ∑ r ∈ primes S U, primeUnits A S U V r ≤ limit n * perPrime n A := by
    refine (sum_le_card_nsmul _ _ _ (fun _ hr => primeUnits_le hn (prime_le hr) A S U V)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (primes_le S U)
  have hn4 : 5 + n ^ 2 ≤ n ^ 4 := by
    have h := Nat.pow_le_pow_left hn 2
    have h' := Nat.mul_le_mul_right (n ^ 2) h
    rw [show n ^ 4 = n ^ 2 * n ^ 2 by ring]
    omega
  calc
    _ ≤ 3 * limit n ^ 3 + limit n * perPrime n A := Nat.add_le_add (by omega) hsum
    _ = (5 + n ^ 2) * limit n ^ 3 + n ^ 2 * (limit n ^ 2 * core n A) := by
      unfold perPrime
      ring
    _ ≤ n ^ 4 * limit n ^ 3 + n ^ 4 * (limit n ^ 2 * core n A) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hn4) (Nat.mul_le_mul_right _ (by omega))
    _ = _ := (mul_add _ _ _).symm

theorem search_le {Q : ℕ} (hn : 2 ≤ Nat.clog 2 Q)
    (A a : ℕ) (count : ℕ → ℕ) (S : Schedule (Nat.clog 2 Q)) :
    let n := Nat.clog 2 Q
    work Q A a count S ≤ n ^ (a + 6) * (limit n ^ 3 + limit n ^ 2 * core n A) := by
  intro n
  have hlen : (Budget.solveLog Q count).1.length ≤ n ^ 2 :=
    (Budget.solveLog_spec Q count).1.trans (show n + 1 ≤ n ^ 2 by
      have hn' : 2 ≤ n := hn
      nlinarith)
  let U := limit n ^ 3 + limit n ^ 2 * core n A
  have hsum := List.sum_le_card_nsmul
    ((Budget.solveLog Q count).1.map fun u => prefixUnits A S u (Q - 1)) (n ^ 4 * U) (by
      intro x hx
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      exact prefixUnits_le hn A S u (Q - 1))
  rw [List.length_map, smul_eq_mul] at hsum
  refine (Nat.mul_le_mul_left (n ^ a) (hsum.trans (Nat.mul_le_mul_right _ hlen))).trans_eq ?_
  unfold U
  ring

/-- Transfer the new scan cap to the old integer height. Only the
quadratic scan term is multiplied by the positive-frequency factor. -/
theorem arithmetic_le (hn : 2 ≤ n) (A : ℕ) :
    limit n ^ 3 + limit n ^ 2 * core n A ≤
      n ^ 60 * (H n (digits n) ^ 3 + H n (digits n) ^ 2 * core n A) := by
  have h₃ := Nat.pow_le_pow_left (limit_le hn) 3
  have h₂ := Nat.pow_le_pow_left (limit_le hn) 2
  rw [mul_pow, ← pow_mul] at h₃ h₂
  rw [mul_add, ← mul_assoc (n ^ 60) (H n (digits n) ^ 2)]
  exact Nat.add_le_add h₃ (Nat.mul_le_mul_right _
    (h₂.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide)))))

theorem work_le {Q : ℕ} (hn : 2 ≤ Nat.clog 2 Q)
    (A a : ℕ) (count : ℕ → ℕ) (S : Schedule (Nat.clog 2 Q)) :
    work Q A a count S ≤
      SharpLimits.weighted (Nat.clog 2 Q) 3 (a + 66) (coefficient A) 0 := by
  refine (search_le hn A a count S).trans
    ((Nat.mul_le_mul_left _ (arithmetic_le hn A)).trans_eq ?_)
  rw [← mul_assoc, ← pow_add]
  simp only [SharpLimits.weighted, SharpLimits.factor, core, digits, pow_zero, mul_one,
    Nat.add_assoc, show 6 + 60 = (66 : ℕ) by decide]

theorem coefficient_pos (A : ℕ) : 1 ≤ coefficient A := Nat.one_le_two_pow

/-- Uniform over the field size, the path of the search, all chosen
auxiliary moduli and the phase data. The bound concerns the weighted
count above, independently of the truth of any analytic error estimate. -/
theorem main (A a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ (count : ℕ → ℕ) (S : Schedule (Nat.clog 2 Q)),
      (work Q A a count S : ℝ) ≤
        Real.exp ((2 * Real.sqrt 6 + ε) * naturalScale Q) := by
  filter_upwards [Cost.bit_length_tendsto.eventually_ge_atTop 2,
    SharpLimits.weighted_three (a + 66) (coefficient_pos A) 0 hε] with Q hn hQ
  exact fun count S => (Nat.cast_le.mpr (work_le hn A a count S)).trans hQ

/-- An implementation estimate can be applied pointwise, with one
threshold valid simultaneously for every admissible integer cost. -/
theorem of_le_work (A a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ (count : ℕ → ℕ) (S : Schedule (Nat.clog 2 Q)) (t : ℕ),
      t ≤ work Q A a count S →
      (t : ℝ) ≤ Real.exp ((2 * Real.sqrt 6 + ε) * naturalScale Q) := by
  filter_upwards [Cost.bit_length_tendsto.eventually_ge_atTop 2,
    SharpLimits.of_le_three (a + 66) (coefficient_pos A) 0 hε] with Q hn hQ
  exact fun count S t ht => hQ t (ht.trans (work_le hn A a count S))


/-! ## Specialization to a certified extension-field plan

The plan supplies the shifted polynomial and block certificates. Its
actual chosen primes and auxiliary logarithm arrays determine a schedule.
Accuracy is only needed for the correctness component. The cost is the
charge for the prescribed algorithm, with no claim about the running
time of an arbitrary function meeting the accuracy hypothesis.
-/

section Plan

open PrefixBlocks (Input Plan Task)
open DigitBoxes (activePairs)

variable {p m : ℕ} {I : Input p m}

abbrev lengthBits (p m : ℕ) := Nat.clog 2 (p ^ m)

/-- The dimension equality just reindexes vectors and matrices. -/
noncomputable def ofPlan (P : Plan I) (hd : I.d = digits (lengthBits p m)) :
    Schedule (lengthBits p m) where
  selected _ := P.primes.toFinset
  phase _ r t :=
    let E := P.prepare r
    let reindex := Fin.cast hd.symm
    ⟨(E.matrix t).submatrix reindex reindex, E.vector t ∘ reindex⟩

theorem plan_primes (P : Plan I) (hd : I.d = digits (lengthBits p m))
    (hc : ∀ r ∈ P.primes, r ≤ limit (lengthBits p m)) (U : ℕ) :
    primes (ofPlan P hd) U = P.primes.toFinset := by
  apply primes_eq
  intro r hr
  have hr' : r ∈ P.primes := List.mem_toFinset.mp hr
  exact ⟨(P.prime r hr').pos, hc r hr'⟩

def castPair {d e : ℕ} (h : d = e) (k : Fin d × Fin d) : Fin e × Fin e :=
  (Fin.cast h k.1, Fin.cast h k.2)

private theorem active_reindex {d e : ℕ} (h : d = e) (B U V : ℕ) :
    (activePairs d B U V).image (castPair h) = activePairs e B U V := by
  subst e
  change (activePairs d B U V).image id = _
  exact image_id

/-- The product boxes in `boxUnits` are exactly the nonempty ones in
the scalar evaluation. -/
theorem plan_boxes (I : Input p m) (fit : I.Fits) (hd : I.d = digits (lengthBits p m))
    (U : ℕ) :
    (PrefixBlocks.Plan.keys I U).image (castPair hd) =
      activePairs (digits (lengthBits p m)) (radix (lengthBits p m)) U (p ^ m - 1) := by
  rw [PrefixBlocks.Plan.keys_eq, PrefixBlocks.Input.indices, active_reindex]
  have hB : I.B = radix (lengthBits p m) := by
    rw [fit.2.2, hd]
    rfl
  rw [hB]

/-- Both arrays in the charge and the accuracy theorem are computed from
the same auxiliary table, at the same working bit parameter. -/
theorem plan_phase (P : Plan I) (hd : I.d = digits (lengthBits p m))
    (U r : ℕ) (k : Fin I.d × Fin I.d) (t : ℕ) :
    let z := P.task U r k t
    let y := (ofPlan P hd).phase U r t
    z.b = bits (lengthBits p m) r ∧
      (∀ i j, z.A i j = y.matrix (Fin.cast hd i) (Fin.cast hd j)) ∧
      (∀ j, z.c j = y.linear (Fin.cast hd j)) := by
  dsimp only [PrefixBlocks.Plan.task, PrefixBlocks.Local.task, ofPlan,
    Matrix.submatrix_apply, Function.comp_apply]
  simp [Auxiliary.bits, bits, lengthBits]

/-- Charge for the precise rectangle and rational phase data of a task.
The equality of dimensions allows access to the same integer parameters
as the cost calculation. -/
def taskBudget {d n : ℕ} (A : ℕ) (hd : d = digits n) (r : ℕ) (T : Task d) : ℕ :=
  let k := castPair hd T.k
  let L := DigitPhase.lengths T.B T.u T.v k
  let z := DigitPhase.corner T.B T.u T.v k
  let e := Fin.cast hd.symm
  positive A n r L z ⟨T.A.submatrix e e, T.c ∘ e⟩

theorem taskBudget_eq (A : ℕ) (P : Plan I) (fit : I.Fits)
    (hd : I.d = digits (lengthBits p m)) (U r : ℕ) (k : Fin I.d × Fin I.d) (t : ℕ) :
    let n := lengthBits p m
    taskBudget A hd r (P.task U r k t) =
      positive A n r (DigitPhase.lengths (radix n) U (p ^ m - 1) (castPair hd k))
        (DigitPhase.corner (radix n) U (p ^ m - 1) (castPair hd k))
        ((ofPlan P hd).phase U r t) := by
  intro n
  have hB : I.B = radix n := by
    rw [fit.2.2, hd]
    rfl
  rw [← hB]
  rfl

/-- Run the selected list of primes in order. The function `charge`
assigns a price to each positive transform, with its modulus and all data
of its actual request available to the pricing rule. -/
noncomputable def scanUnits (P : Plan I) (charge : ℕ → Task I.d → ℕ) (U : ℕ) :=
  let cap := limit (lengthBits p m)
  1 + cap ^ 3 + cap ^ 2 + (P.primes.map fun r =>
    cap ^ 2 + r ^ 2 + ∑ k ∈ PrefixBlocks.Plan.keys I U,
      ((r - 1) ^ 2 + ∑ t ∈ range (r - 1), charge r (P.task U r k t))).sum

theorem scanUnits_le [Fact p.Prime] (P : Plan I) (fit : I.Fits)
    (hd : I.d = digits (lengthBits p m)) (hc : ∀ r ∈ P.primes, r ≤ limit (lengthBits p m))
    {U : ℕ} (hu : U < p ^ m) (A : ℕ) (charge : ℕ → Task I.d → ℕ)
    (h : ∀ r ∈ P.primes, ∀ T : Task I.d, T.Valid → charge r T ≤ taskBudget A hd r T) :
    scanUnits P charge U ≤ prefixUnits A (ofPlan P hd) U (p ^ m - 1) := by
  have hi : Function.Injective (castPair hd) := by
    intro x y e
    exact Prod.ext (Fin.cast_injective hd (congrArg Prod.fst e))
      (Fin.cast_injective hd (congrArg Prod.snd e))
  unfold scanUnits prefixUnits
  dsimp only
  rw [plan_primes P hd hc U, ← List.sum_toFinset _ P.nodup]
  refine Nat.add_le_add_left (sum_le_sum ?_) _
  intro r hr
  have hr' : r ∈ P.primes := List.mem_toFinset.mp hr
  unfold primeUnits
  rw [← plan_boxes I fit hd U, sum_image hi.injOn]
  refine Nat.add_le_add_left (sum_le_sum ?_) _
  intro k hk
  rw [PrefixBlocks.Plan.keys_eq] at hk
  unfold boxUnits
  dsimp only
  refine Nat.add_le_add_left (sum_le_sum ?_) _
  intro t _
  exact (h r hr' _ (P.task_valid fit hu hr' hk t)).trans_eq (taskBudget_eq A P fit hd U r k t)

/-- The trace of the bisection determines the actual sequence of calls,
including the initial membership test. -/
noncomputable def planWork (P : Plan I) (a : ℕ) (charge : ℕ → Task I.d → ℕ)
    (f : Task I.d → ℚ × ℚ) :=
  lengthBits p m ^ a *
    ((Budget.solveLog (p ^ m) (PrefixBlocks.query P f)).1.map (scanUnits P charge)).sum

theorem planWork_le [Fact p.Prime] (P : Plan I) (fit : I.Fits)
    (hd : I.d = digits (lengthBits p m)) (hc : ∀ r ∈ P.primes, r ≤ limit (lengthBits p m))
    (A a : ℕ) (charge : ℕ → Task I.d → ℕ)
    (h : ∀ r ∈ P.primes, ∀ T : Task I.d, T.Valid → charge r T ≤ taskBudget A hd r T)
    (f : Task I.d → ℚ × ℚ) :
    planWork P a charge f ≤ work (p ^ m) A a (PrefixBlocks.query P f) (ofPlan P hd) := by
  apply Nat.mul_le_mul_left
  have hp := I.size_gt_one
  have hu := Budget.solveLog_queries (show 0 < p ^ m by omega) (PrefixBlocks.query P f)
  generalize (Budget.solveLog (p ^ m) (PrefixBlocks.query P f)).1 = us at *
  induction us with
  | nil => exact le_rfl
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (scanUnits_le P fit hd hc (hu u List.mem_cons_self) A charge h)
      (ih fun U hU => hu U (List.mem_cons_of_mem _ hU))

theorem plan_main (A a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ (p m : ℕ) [Fact p.Prime], p ^ m = Q →
      ∀ (I : Input p m) (P : Plan I) (hd : I.d = digits (lengthBits p m)),
      I.Fits → P.Usable → (∀ r ∈ P.primes, r ≤ limit (lengthBits p m)) →
      ∀ f : Task I.d → ℚ × ℚ, (∀ T : Task I.d, T.Valid → T.Close (f T)) →
        I.Correct (PrefixBlocks.solve P f) ∧
        (∀ U, primes (ofPlan P hd) U = P.primes.toFinset) ∧
        ∀ charge : ℕ → Task I.d → ℕ,
          (∀ r ∈ P.primes, ∀ T : Task I.d, T.Valid → charge r T ≤ taskBudget A hd r T) →
          (planWork P a charge f : ℝ) ≤
            Real.exp ((2 * Real.sqrt 6 + ε) * naturalScale Q) := by
  filter_upwards [main A a hε] with Q hQ
  intro p m hp he I P hd fit hu hc f hf
  subst Q
  refine ⟨PrefixBlocks.solve_from_boxes P hu fit hf, plan_primes P hd hc, ?_⟩
  intro charge h
  exact (Nat.cast_le.mpr (planWork_le P fit hd hc A a charge h f)).trans (hQ _ _)

end Plan

end DLog.ContinuousCost
