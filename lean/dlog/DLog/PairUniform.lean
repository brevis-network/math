import DLog.PairTaskBits

/-!
# Uniform polynomial bounds on paired theta inputs

The exponents here are deliberately coarse. The size of the rational
objects and the mass bound are separated from the precision requested
of a numerical theta algorithm and from the cost of that algorithm.
-/

namespace DLog.PairRows

open Matrix
open PairSquares (factor)
open PairShellNode (basis shift modulation)
open BallPhase (Task)
open BallWindow (Requested)
open PairPrimes (dim)
open PairSparse (Pairing)
open PairRational (Group Outer Item Inner)
open PairGramInput (output)

section Arithmetic

variable {n a b d H J : ℕ}

private structure Power (n a H : ℕ) : Prop where
  base : 9 ≤ n
  le : a ≤ n^H

private theorem Power.const (hn : 9 ≤ n) (h : a ≤ 9^H) : Power n a H :=
  ⟨hn, h.trans (Nat.pow_le_pow_left hn H)⟩

private theorem Power.one (hn : 9 ≤ n) : Power n 1 0 := .const hn (by decide)

private theorem Power.small (hn : 9 ≤ n) (ha : a ≤ 10 * n) : Power n a 3 := by
  have ht : Power n 10 2 := .const hn (by decide)
  refine ⟨hn, ha.trans ?_⟩
  rw [show 3 = 2 + 1 by decide, pow_succ]
  exact Nat.mul_le_mul_right _ ht.le

private theorem Power.weaken (x : Power n a H) (e : H ≤ J) : Power n a J :=
  ⟨x.base, x.le.trans (Nat.pow_le_pow_right (by have := x.base; omega) e)⟩

private theorem Power.add (x : Power n a H) (y : Power n b J) :
    Power n (a + b) (max H J + 1) := by
  have hx := (x.weaken (le_max_left H J)).le
  have hy := (y.weaken (le_max_right H J)).le
  refine ⟨x.base, ?_⟩
  rw [pow_succ]
  exact (Nat.add_le_add hx hy).trans (by
    rw [← mul_two]
    exact Nat.mul_le_mul_left _ (by have := x.base; omega))

private theorem Power.mul (x : Power n a H) (y : Power n b J) :
    Power n (a * b) (H + J) :=
  ⟨x.base, by rw [pow_add]; exact Nat.mul_le_mul x.le y.le⟩

private theorem Power.det (x : Power n a H) (y : Power n b J) :
    Power n (detBits a b) (J + 3 * H + 2) := by
  exact ((((x.add ((y.mul x).mul x)).add y).mul x)).weaken (by omega)

private theorem raw_power (hb : Power n b 3) (hd : Power n d 3) :
    Power n (rawBits b d) 24 := by
  have h₂ : Power n 32 2 := .const hb.base (by decide)
  have hc : Power n (2^40) 13 := .const hb.base (by decide)
  have h₁ := Power.one hb.base
  exact hc.mul ((hb.add (hd.mul (h₂.mul (hb.add h₁)))).add h₁)

private theorem gram_power (hb : Power n b 3) (hd : Power n d 3) :
    Power n (outputBits b d) 60 := by
  have hh := raw_power hb hd
  have hm : Power n (d/2) 3 := ⟨hd.base, (Nat.div_le_self d 2).trans hd.le⟩
  have h₁ := Power.one hb.base
  have h₃ : Power n 3 1 := .const hb.base (by decide)
  have h₄ : Power n 4 1 := .const hb.base (by decide)
  have h₆ : Power n 6 1 := .const hb.base (by decide)
  have h₁₀ : Power n 10 2 := .const hb.base (by decide)
  have h₁₄ : Power n 14 2 := .const hb.base (by decide)
  have he : Power n (elementaryBits (rawBits b d)) 27 := (h₁₀.mul hh).add h₆
  have hf : Power n (formBits (d/2) (rawBits b d)) 36 :=
    ((h₃.mul hh).add (hm.mul (((h₁₄.mul he).add h₃).add h₁))).add h₁
  have hi := h₄.mul (hd.det hf)
  have hs : Power n (solveBits d (d/2) (rawBits b d)) 53 := hd.mul ((hi.add hf).add h₁)
  exact ((((hi.add hf).add hh).add hs).add (hd.mul ((hf.add hs).add h₁))).add h₁

private theorem output_power (hb : Power n b 3) (hd : Power n d 3) :
    Power n (rowsBound b d) 89 ∧ Power n (arrayBits b d) 93 := by
  have he := gram_power hb hd
  have h₁ := Power.one hb.base
  have h₃ : Power n 3 1 := .const hb.base (by decide)
  have h₄ : Power n 4 1 := .const hb.base (by decide)
  have h₁₆ : Power n 16 2 := .const hb.base (by decide)
  have hi := hd.det (h₄.mul (hd.det he))
  have hr := (h₁₆.mul hi).add h₁
  exact ⟨h₃.mul (hd.mul ((h₄.mul hi).add h₁)),
    ((he.add hr).add (hd.mul ((hr.add he).add h₁))).add
      (hd.mul ((hr.add (hd.mul ((he.add he).add h₁))).add h₁))⟩

private theorem mass_power (hr : Power n a 4) (hm : Power n b 90) (he : Power n d 93) :
    Power n (massBits a b d) 213 := by
  have h₁ := Power.one hr.base
  have h₂ : Power n 2 1 := .const hr.base (by decide)
  have h₄ : Power n 4 1 := .const hr.base (by decide)
  have hg := hm.mul ((he.add he).add h₁)
  have hl : Power n (leftBits a b d) 206 := hr.mul (((h₄.mul (hr.det hg)).add he).add h₁)
  exact (((h₁.add (hr.add hm)).add (h₂.mul hl)).add h₂).mul hr

end Arithmetic

variable {p : ℕ} {g h : (ZMod p)ˣ} {T : Task}

/-- Concatenate the two column index sets in the order of the evaluator. -/
def columns (T : Task) (D : PairGram.Output T.d) (l : BallInterpolation.Index T.N) :=
  (basis T D l).submatrix id finSumFinEquiv.symm

/-- The matrix size and entry heights use polynomial bounds in the original
field bit length. The requested numerical precision has a separate bound. -/
structure Bounds (p : ℕ) (T : Task) (D : PairGram.Output T.d)
    (l : BallInterpolation.Index T.N) : Prop where
  rank : (basis T D l).rank = T.k + T.d
  ambient : T.k + (PairShellNode.factor D).m ≤ Nat.clog 2 p ^ 90
  basisBits : Entries (basis T D l) (Nat.clog 2 p ^ 93)
  shiftBits : Coordinates (shift T D) (Nat.clog 2 p ^ 93)
  modulationBits : Coordinates (modulation T D) (Nat.clog 2 p ^ 93)
  gramBits : OutputBits D (Nat.clog 2 p ^ 60)
  mass : (∑' z, PairReference.majorant (columns T D l) (shift T D) z) ≤
    (2 : ℝ)^(Nat.clog 2 p ^ 213)
  precision : PairShellNode.bits T ≤ Nat.clog 2 p ^ 43 * (PairWork.maxRadius p + 1) ^ 3

/-- Every real-node lattice request arising from the paired solver has
polynomial ambient dimension, input bit lengths and log mass. -/
theorem uniform [Fact p.Prime] (hr : Requested g h (dim p) T) (P : Pairing T.d)
    (a : Group T) (j : Outer T) (q : Item T) (k : Inner T) (l : BallInterpolation.Index T.N) :
    Bounds p T (output T P a j q k) l := by
  let D := output T P a j q k
  let n := Nat.clog 2 p
  let m := (PairShellNode.factor D).m
  have hp := BallFourier.pair_digits_pos p
  have hl := BallWindow.pair_digits_le p
  have hv := hr.good hp hl
  have hb : Power n T.b 3 := .small hr.bits_lower (hr.bits_le hp hl)
  have hd : Power n T.d 3 := ⟨hb.base, hv.digits_le.trans hb.le⟩
  have hk : Power n T.k 3 := ⟨hb.base, hv.dim_le.trans hb.le⟩
  obtain ⟨hb₁, hb₂⟩ := output_power hb hd
  obtain ⟨hrows, he, hs, hf⟩ := request_bits hr P a j q k l
  have hm : Power n m 89 := ⟨hb.base, hrows.trans hb₁.le⟩
  have ha : Power n (T.k + m) 90 := hk.add hm
  have hh := output_bits (task_size hr) P a j q k
  have hu := (gram_power hb hd).le
  refine ⟨?_, ha.le, he.mono hb₂.le, fun i => (hs i).mono hb₂.le,
    fun i => (hf i).mono hb₂.le,
    ⟨hh.matrix.mono hu, hh.inverse.mono hu, fun i => (hh.center i).mono hu,
      hh.offset.mono hu, hh.determinant.mono hu⟩, ?_,
    (PairShellBudget.bits_le T D).trans (PairShellBudget.precision_le hr P a j q k)⟩
  · have hg : D.G.det ≠ 0 := by
      have hx := (PairShellNode.gram_pos T P a j q k hv.toValid).det_pos
      rw [← RationalGeometry.cast_det] at hx
      exact (Rat.cast_pos.mp hx).ne'
    exact PairPoisson.basis_rank (PairShellNode.argument_pos T l).ne' hg
      (PairShellNode.factor_eq T P a j q k hv.toValid) T.A
  · have hu' : Function.Injective (columns T D l).mulVec :=
      PairReference.reorder_injective (PairShellNode.basis_injective T P a j q k hv.toValid l)
        finSumFinEquiv.symm
    have ht : Entries (columns T D l) (arrayBits T.b T.d) :=
      fun i j => he i (finSumFinEquiv.symm j)
    refine (majorant_sum_le hu' ht (shift T D)).trans ?_
    apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact (mass_power (hk.add hd) ha hb₂).le

end DLog.PairRows
