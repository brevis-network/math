import DLog.Duplication
import DLog.DuplicationArithmetic

/-!
# A finite rational theta duplication table

A row is a shift bit and a binary half-lattice label. The shift bit selects
zero or `c`. Each new row reads exactly two entries of the preceding table
for each binary label. The first entry uses xor, the second always uses the
zero shift. The executable loop starts at scale `2^J` and halves the scale
at each step.
-/

namespace DLog.DuplicationTable

open Matrix
open DLog.Duplication (Tags Minima IsMinimum)
open DLog.Triangular (Mat V point)
open DLog.RationalInput (value)
open DLog.Precision (eps eps_pos eps_anti)
open DLog.DuplicationError (Evaluation workingBits)

variable {d J : ℕ}

abbrev Site (d : ℕ) := Fin 2 × Tags d

def labels (d : ℕ) : Fin (2 ^ d) ≃ Tags d := finFunctionFinEquiv.symm

def left (x : Site d) (i : Fin (2 ^ d)) : Site d := (x.1, x.2 + labels d i)

def right (i : Fin (2 ^ d)) : Site d := (0, labels d i)

/-- All nontranscendental input to the table. A tie is indexed by its
integer lattice coordinates. Angles are given in turns. -/
structure Data (d : ℕ) where
  delta : Site d → ℚ
  ties : Site d → Finset (Triangular.Z d)
  angle : Site d → Triangular.Z d → ℚ

/-- The unclipped root is retained so the two rounding errors can be
tracked separately. Only `mass` and `z` enter the next layer. -/
structure Entry where
  raw : ℚ
  mass : ℚ
  z : Pair

abbrev Table (d : ℕ) := Vector (Vector Entry (2 ^ d)) 2

@[noinline] def pack (f : Site d → Entry) : Table d :=
  Vector.ofFn fun s => Vector.ofFn fun i => f (s, labels d i)

def read (T : Table d) (x : Site d) : Entry :=
  (T.get x.1).get ((labels d).symm x.2)

@[simp] theorem read_pack (f : Site d → Entry) (x : Site d) : read (pack f) x = f x := by
  simp [read, pack]

/-- Each phase is rounded on a finer grid before summing. -/
private def initialWith (I : Data d) (p : ℕ) (phase : ℚ → Pair) (x : Site d) : Entry :=
  let m := ((I.ties x).card : ℚ)
  let z := ∑ v ∈ I.ties x, phase (I.angle x v)
  ⟨m, m, roundPair p z⟩

def initial (I : Data d) (p : ℕ) : Site d → Entry :=
  initialWith I p (unit (p + d + 4))

def gap (I : Data d) (j : ℕ) (x : Site d) (i : Fin (2 ^ d)) : ℚ :=
  2 * 2 ^ j * (I.delta (left x i) + I.delta (right i) - I.delta x)

def weight (I : Data d) (p j : ℕ) (x : Site d) (i : Fin (2 ^ d)) : ℚ :=
  factor p (gap I j x i)

/-- One pass over the labels supplies both quadratic forms, with a single
evaluation of the weight per pair. No intermediate product is rounded. -/
def totalsWith (I : Data d) (wgt : ℚ → ℚ) (j : ℕ) (T : Table d) (x : Site d) : ℚ × Pair :=
  ∑ i : Fin (2 ^ d),
    let a := read T (left x i)
    let b := read T (right i)
    let w := wgt (gap I j x i)
    (w * a.mass * b.mass, times w (Exponentials.mul a.z b.z))

def totals (I : Data d) (p : ℕ) := totalsWith I (factor p)

private def stepWith (I : Data d) (wgt : ℚ → ℚ) (p u j : ℕ) (T : Table d) (x : Site d) : Entry :=
  let r := totalsWith I wgt j T x
  let y := root p r.1
  let m := clipMass u y
  ⟨y, m, roundPair p (quotient r.2 m)⟩

def step (I : Data d) (p u : ℕ) := stepWith I (factor p) p u

private def loop (I : Data d) (p u J : ℕ) (phase : ℚ → Pair) (wgt : ℚ → ℚ) :
    ℕ → Table d
  | 0 => pack (initialWith I p phase)
  | k + 1 =>
    let previous := loop I p u J phase wgt k
    pack (stepWith I wgt p u (J - (k + 1)) previous)

/-- Layer `k` has scale `2^(J-k)` for `k ≤ J`. The two approximations of
π are computed once outside the loop. Each new layer reads a materialized
vector of entries from the preceding layer. -/
def layer (I : Data d) (p u J k : ℕ) : Table d :=
  let q := p + d + 4
  let phase := unitWith q (constant q)
  let c := constant p
  let wgt := fun a => max 0 (min 1 (rawFactorWith p c a))
  loop I p u J phase wgt k

theorem layer_zero (I : Data d) (p u J : ℕ) : layer I p u J 0 = pack (initial I p) := rfl

theorem layer_succ (I : Data d) (p u J k : ℕ) :
    layer I p u J (k+1) = pack (step I p u (J - (k+1)) (layer I p u J k)) := rfl

/-- Allocate the precision in the duplication algorithm. -/
def bits (d u J t : ℕ) : ℕ := t + (J + 4) * (d + 3 * u + 12)

def target (d : ℕ) : Site d := (1, 0)

/-- Return a complex dyadic on the requested grid after restoring the
Gaussian weight removed by normalization. -/
def evaluate (I : Data d) (u J t : ℕ) : Pair :=
  let p := bits d u J t
  let z := (read (layer I p u J J) (target d)).z
  roundPair t (times (factor p (I.delta (target d))) z)

theorem totals_mass (I : Data d) (p j : ℕ) (T : Table d) (x : Site d) :
    ((totals I p j T x).1 : ℝ) =
      ∑ i : Fin (2 ^ d), (weight I p j x i : ℝ) *
        ((read T (left x i)).mass : ℝ) * ((read T (right i)).mass : ℝ) := by
  simp only [totals, totalsWith, weight, Prod.fst_sum, Rat.cast_sum, Rat.cast_mul]

theorem totals_product (I : Data d) (p j : ℕ) (T : Table d) (x : Site d) :
    value (totals I p j T x).2 =
      ∑ i : Fin (2 ^ d), ((weight I p j x i : ℝ) : ℂ) *
        value (read T (left x i)).z * value (read T (right i)).z := by
  simp only [totals, totalsWith, weight, Prod.snd_sum, value_sum, value_times, Exponentials.value_mul, mul_assoc]

/-- Exact data are used only in specifications and proofs. -/
structure Exact (d : ℕ) where
  F : Mat d
  c : V d
  ξ : V d
  δ : Minima d

noncomputable section

namespace Exact

def shift (E : Exact d) (s : Fin 2) : V d := if s = 0 then 0 else E.c

@[simp] theorem shift_zero (E : Exact d) : E.shift 0 = 0 := if_pos rfl
@[simp] theorem shift_one (E : Exact d) : E.shift 1 = E.c := if_neg (by decide)

def mass (E : Exact d) (j : ℕ) (x : Site d) : ℝ :=
  Duplication.M E.F (2 ^ j) E.δ (E.shift x.1) x.2

def z (E : Exact d) (j : ℕ) (x : Site d) : ℂ :=
  Duplication.Z E.F (2 ^ j) E.δ (E.shift x.1) x.2 E.ξ

def w (E : Exact d) (j : ℕ) (x : Site d) (i : Fin (2 ^ d)) : ℝ :=
  Duplication.w (2 ^ j) E.δ (E.shift x.1) x.2 (labels d i)

def angle (E : Exact d) (x : Site d) (v : Triangular.Z d) : ℝ :=
  E.ξ ⬝ᵥ (point E.F v + (E.shift x.1 + Duplication.halfShift E.F x.2))

theorem mass_step (E : Exact d) (hf : E.F.det ≠ 0) (j : ℕ) (x : Site d) :
    E.mass j x ^ 2 = ∑ i, E.w j x i * E.mass (j+1) (left x i) * E.mass (j+1) (right i) := by
  rw [mass, Duplication.M_sq hf (by positivity), ← Equiv.sum_comp (labels d)]
  simp only [mass, w, left, right, shift_zero, pow_succ']

theorem product_step (E : Exact d) (hf : E.F.det ≠ 0) (j : ℕ) (x : Site d) :
    (E.mass j x : ℂ) * E.z j x =
      ∑ i, (E.w j x i : ℂ) * E.z (j+1) (left x i) * E.z (j+1) (right i) := by
  rw [mass, z, Duplication.M_mul_Z hf (by positivity), ← Equiv.sum_comp (labels d)]
  simp only [z, w, left, right, shift_zero, pow_succ']

end Exact

/-- Per-site minimum values and rational angles match the two actual
translates. No consistency outside these two translates is required. -/
structure Matches (I : Data d) (E : Exact d) : Prop where
  nonsingular : E.F.det ≠ 0
  minimum : ∀ x : Site d, IsMinimum E.F (E.shift x.1) x.2 (E.δ (E.shift x.1) x.2)
  delta : ∀ x, (I.delta x : ℝ) = E.δ (E.shift x.1) x.2
  angle : ∀ x v, v ∈ I.ties x → (I.angle x v : ℝ) = E.angle x v

/-- Bounds at the initial scale and a uniform mass bound. The only
approximations here are omissions outside the supplied nearest-point sets. -/
structure Bounds (I : Data d) (E : Exact d) (p u J : ℕ) : Prop where
  mass_le : ∀ j x, E.mass j x ≤ 2 ^ u
  size : ∀ x, (I.ties x).card ≤ 2 ^ d
  mass_tail : ∀ x, |E.mass J x - ((I.ties x).card : ℝ)| ≤ eps (p + 4)
  value_tail : ∀ x, ‖E.z J x - ∑ v ∈ I.ties x, Poisson.e (E.angle x v)‖ ≤ eps (p + 4)

variable {I : Data d} {E : Exact d} {p u : ℕ}

theorem Matches.gap_nonneg (h : Matches I E) (j : ℕ) (x : Site d) (i : Fin (2 ^ d)) :
    0 ≤ gap I j x i := by
  have hr : IsMinimum E.F 0 (labels d i) (E.δ 0 (labels d i)) := by
    simpa only [right, Exact.shift_zero] using h.minimum (right i)
  have he := Duplication.minimum_le_add (h.minimum x) (h.minimum (left x i)) hr
  apply mul_nonneg (by positivity)
  apply sub_nonneg.mpr
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_add, h.delta, h.delta, h.delta]
  simpa only [left, right, Exact.shift_zero] using he

theorem Matches.weight_error (h : Matches I E) (p j : ℕ) (x : Site d) (i : Fin (2 ^ d)) :
    |E.w j x i - (weight I p j x i : ℝ)| ≤ eps p := by
  have he : E.w j x i = Real.exp (-Real.pi * (gap I j x i : ℝ)) := by
    simp only [Exact.w, Duplication.w, gap, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow,
      Rat.cast_add, Rat.cast_sub, h.delta, left, right, Exact.shift_zero]
    congr 1
    ring
  rw [he]
  exact factor_error p (h.gap_nonneg j x i)

theorem Matches.initial_error (h : Matches I E) (b : Bounds I E p u J) (x : Site d) :
    |E.mass J x - ((initial I p x).mass : ℝ)| ≤ eps p ∧
      ‖E.z J x - value (initial I p x).z‖ ≤ eps p := by
  constructor
  · simp only [initial, initialWith, Rat.cast_natCast]
    exact (b.mass_tail x).trans (eps_anti (Nat.le_add_right _ _))
  let z := ∑ v ∈ I.ties x, unit (p + d + 4) (I.angle x v)
  have hs : ‖(∑ v ∈ I.ties x, Poisson.e (E.angle x v)) - value z‖ ≤ eps (p + 4) := by
    rw [show z = _ from rfl, value_sum]
    refine Precision.sum_error_le (n := p + d + 4) _ _ _ (b.size x) ?_ (by omega)
    intro v hv
    rw [← h.angle x v hv, Poisson.e, Complex.ofReal_ratCast]
    exact unit_error _ _
  have ha := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (b.value_tail x) hs)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (value z) _).trans
    ((add_le_add ha (roundPair_error p z)).trans ?_)
  rw [eps_add]
  linarith [eps_pos p]

/-- The first index counts completed halvings. The `J+1` levels include
the input table. -/
abbrev Node (d J : ℕ) := Fin (J + 1) × Site d

def previous (k : Fin (J + 1)) : Fin (J + 1) := ⟨k.val - 1, by omega⟩

def entry (I : Data d) (p u : ℕ) (a : Node d J) : Entry :=
  read (layer I p u J a.1.val) a.2

/-- Concrete instantiation of both exact and computed sides of the
duplication error recurrence on a finite set of nodes. -/
def evaluation (I : Data d) (E : Exact d) (p u J : ℕ) : Evaluation (Node d J) where
  depth a := a.1.val
  count _ := 2 ^ d
  left a i := (previous a.1, left a.2 i)
  right a i := (previous a.1, right i)
  weight a i := E.w (J - a.1.val) a.2 i
  weightApprox a i := weight I p (J - a.1.val) a.2 i
  mass a := E.mass (J - a.1.val) a.2
  value a := E.z (J - a.1.val) a.2
  rootApprox a := (entry I p u a).raw
  massApprox a := (entry I p u a).mass
  valueApprox a := value (entry I p u a).z

private theorem evaluation_step (h : Matches I E) (p u : ℕ) (a : Node d J)
    (ha : 0 < (evaluation I E p u J).depth a) :
    (evaluation I E p u J).Step (2 ^ d) (2 ^ u) (eps p) a := by
  obtain ⟨⟨k, hk⟩, x⟩ := a
  change 0 < k at ha
  cases k with
  | zero => exact (Nat.lt_irrefl _ ha).elim
  | succ k =>
    let a : Node d J := (⟨k + 1, hk⟩, x)
    let T := layer I p u J k
    let j := J - (k + 1)
    let y := read (layer I p u J (k + 1)) x
    have ht : J - k = j + 1 := by unfold j; omega
    have hy : y = step I p u j T x := by simp only [y, layer_succ, read_pack, j, T]
    have hm : (evaluation I E p u J).computedMassSq a = ((totals I p j T x).1 : ℝ) :=
      (totals_mass I p j T x).symm
    have hz : (evaluation I E p u J).computedProduct a = value (totals I p j T x).2 :=
      (totals_product I p j T x).symm
    refine ⟨le_rfl, fun _ => Nat.lt_succ_self k, fun _ => Nat.lt_succ_self k,
      ?_, ?_, fun _ => factor_mem _ _, h.weight_error p j x, ?_, ?_, ?_⟩
    · change E.mass j x ^ 2 = ∑ i,
        E.w j x i * E.mass (J - k) (left x i) * E.mass (J - k) (right i)
      rw [ht]
      exact E.mass_step h.nonsingular j x
    · change (E.mass j x : ℂ) * E.z j x = ∑ i,
        (E.w j x i : ℂ) * E.z (J - k) (left x i) * E.z (J - k) (right i)
      rw [ht]
      exact E.product_step h.nonsingular j x
    · change |(y.raw : ℝ) - Real.sqrt ((evaluation I E p u J).computedMassSq a)| ≤ eps p
      rw [hy, hm]
      exact root_error _ _
    · change (y.mass : ℝ) = DuplicationError.clip (2 ^ u) (y.raw : ℝ)
      rw [hy]
      exact clipMass_cast _ _
    · change ‖value y.z - (evaluation I E p u J).computedProduct a / ((y.mass : ℝ) : ℂ)‖ ≤ eps p
      rw [hy, hz]
      dsimp only [step, stepWith]
      rw [← value_quotient, norm_sub_rev]
      exact (roundPair_error _ _).trans (by linarith [eps_pos p])

/-- The elementary roundings, xor identities, initial tails, and mass
bounds establish every local obligation of the error recurrence. -/
theorem evaluation_valid (h : Matches I E) (b : Bounds I E p u J) :
    (evaluation I E p u J).Valid (2 ^ d) (2 ^ u) (eps p) := by
  refine ⟨?_, ?_, ?_, evaluation_step h p u⟩
  · intro a
    exact ⟨Duplication.one_le_M h.nonsingular (by positivity) (h.minimum a.2), b.mass_le _ _⟩
  · intro a
    exact (Duplication.norm_Z_le h.nonsingular (by positivity) E.δ _ _ E.ξ).trans (b.mass_le _ _)
  · intro a ha
    change a.1.val = 0 at ha
    simp only [Evaluation.Within, evaluation, entry, ha, Nat.sub_zero, layer_zero, read_pack]
    exact h.initial_error b a.2

theorem bits_sufficient (d u J t : ℕ) :
    workingBits d u J (t + 4) ≤ bits d u J t ∧ u + (t + 4) ≤ bits d u J t := by
  unfold workingBits bits
  constructor <;> nlinarith

/-- Simultaneous accuracy of every row at every materialized layer. -/
theorem layer_error (h : Matches I E) {t : ℕ} (b : Bounds I E (bits d u J t) u J)
    {k : ℕ} (hk : k ≤ J) (x : Site d) :
    let y := read (layer I (bits d u J t) u J k) x
    |E.mass (J-k) x - (y.mass : ℝ)| ≤ eps (t+4) ∧
      ‖E.z (J-k) x - value y.z‖ ≤ eps (t+4) :=
  (evaluation_valid h b).dyadic (a := d) (b := u) (k := J) (t := t+4)
    (by positivity) le_rfl le_rfl (eps_pos _).le (eps_anti (bits_sufficient d u J t).1)
    (⟨k, Nat.lt_succ_of_le hk⟩, x) hk

/-- Every row at the final scale has four guard bits beyond the requested
precision. This bound includes the case of a table with no halvings. -/
theorem normalized_error (h : Matches I E) {t : ℕ} (b : Bounds I E (bits d u J t) u J)
    (x : Site d) :
    let y := read (layer I (bits d u J t) u J J) x
    |E.mass 0 x - (y.mass : ℝ)| ≤ eps (t + 4) ∧
      ‖E.z 0 x - value y.z‖ ≤ eps (t + 4) := by
  simpa only [Nat.sub_self] using layer_error h b le_rfl x

theorem Exact.restore (E : Exact d) (hf : E.F.det ≠ 0) :
    E.z 0 (target d) * (Real.exp (-Real.pi * E.δ E.c 0) : ℂ) =
      Poisson.theta E.F E.c E.ξ := by
  simp only [Exact.z, target, Exact.shift_one, pow_zero, Duplication.Z, Duplication.tagged,
    Duplication.halfShift_zero, add_zero, Duplication.theta_one hf, Duplication.scale, mul_one]
  rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel,
    Real.exp_zero, Complex.ofReal_one, one_mul]

/-- Full absolute error, including the restored Gaussian and rounding
both output components to the `t`-bit grid. -/
theorem evaluate_error (h : Matches I E) {t : ℕ} (b : Bounds I E (bits d u J t) u J) :
    ‖Poisson.theta E.F E.c E.ξ - value (evaluate I u J t)‖ < eps t := by
  let p := bits d u J t
  let x := target d
  let y := (read (layer I p u J J) x).z
  let a := factor p (I.delta x)
  let w := Real.exp (-Real.pi * E.δ E.c 0)
  have hd : (I.delta x : ℝ) = E.δ E.c 0 := by simpa [x, target] using h.delta x
  have hmin : IsMinimum E.F E.c 0 (E.δ E.c 0) := by
    simpa [x, target] using h.minimum x
  have hq : 0 ≤ I.delta x := Rat.cast_nonneg.mp (hd.symm ▸ hmin.nonneg)
  have hw : ‖(w : ℂ) - ((a : ℝ) : ℂ)‖ ≤ eps p := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simpa only [hd] using factor_error p hq
  have ha : ‖((a : ℝ) : ℂ)‖ ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := factor_mem p (I.delta x)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀]
    exact h₁
  have hz : ‖E.z 0 x‖ ≤ 2 ^ u :=
    (Duplication.norm_Z_le h.nonsingular (by positivity) E.δ _ _ E.ξ).trans (b.mass_le 0 x)
  have hp : ‖Poisson.theta E.F E.c E.ξ - value (times a y)‖ ≤
      eps (t + 4) + eps (t + 4) := by
    rw [← E.restore h.nonsingular, value_times, mul_comm ((a : ℝ) : ℂ)]
    exact (Precision.mul_error hz ha (normalized_error h b x).2 hw).trans
      (add_le_add (Precision.scale_eps_le (bits_sufficient d u J t).2) (mul_one _).le)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (value (times a y)) _).trans_lt ?_
  refine (add_le_add hp (roundPair_error t (times a y))).trans_lt ?_
  rw [eps_add]
  linarith [eps_pos t]

end
end DLog.DuplicationTable
