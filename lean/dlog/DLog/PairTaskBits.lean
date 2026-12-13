import DLog.PairGramBits
import DLog.PairShellBudget

/-!
# Polynomial entry and dimension bounds for actual paired lattice calls

Only indices of the streamed solver occur in these statements. The
denominator of a reduced Fourier coefficient comes from the auxiliary
prime. The quadrature, outer interpolation and shell indices each carry
their own finite ranges.
-/

namespace DLog.PairRows

open Matrix
open PairProducts (lam cutoff precision previous levels depth Axis Node)
open PairRational (Group Item Outer Inner)
open BallPhase (Task)
open BallWindow (Requested)
open PairPrimes (dim)
open PairSparse (Pairing)
open PairGramInput (output widths centers parameters)

variable {p b d n H : ℕ} {g h : (ZMod p)ˣ} {T : Task}

/-- A coarse polynomial bound on the bit lengths of elementary parameters. -/
def rawBits (b d : ℕ) := 2 ^ 40 * (b + d * (32 * (b + 1)) + 1)

theorem raw_margin (b d : ℕ) :
    128 * (b + 1) + 32768 * lam b d + 4096 * cutoff b d ≤ rawBits b d := by
  have hv : Nat.clog 2 (PairProducts.m b) ≤ PairProducts.m b :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hl : lam b d ≤ b + d * (32 * (b + 1)) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left d hv) _
  unfold cutoff rawBits
  omega

private theorem hnat {x : ℕ} (hb : x ≤ 2 ^ H) : Height (x : ℚ) H :=
  by simpa only [Height, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
    using And.intro hb (Nat.one_le_two_pow (n := H))

private theorem hnat_self (x : ℕ) : Height (x : ℚ) x := hnat Nat.lt_two_pow_self.le

private theorem reduced {q : ℕ} (hq : 0 < q) (hb : q ≤ 2 ^ b) (t a : ℕ) :
    Height (Auxiliary.reduced q t a) (b + b) :=
  (hnat ((Nat.mod_lt (t * a) hq).le.trans hb)).div (hnat hb)

structure TaskSize (T : Task) : Prop where
  corner : ∀ i, (T.z i).natAbs ≤ 2 ^ T.b
  length : ∀ i, T.L i ≤ 2 ^ T.b
  radius : T.N ≤ 2 ^ (3 * T.b)
  matrix : Entries T.A (T.b + T.b)
  vector : Coordinates T.c (T.b + T.b)

theorem task_size [Fact p.Prime] (hr : Requested g h (dim p) T) : TaskSize T := by
  have hv := hr.good (BallFourier.pair_digits_pos p) (BallWindow.pair_digits_le p)
  refine ⟨?_, hv.maxLength, ?_, ?_, ?_⟩
  · obtain ⟨Q, _, r, hr, j, _, t, _, rfl⟩ := hr
    let _ : Fact r.Prime := ⟨(Q.prime_spec hr).1⟩
    intro i
    let B := FiniteField.radix p Q.d
    have hb : B ≤ 2 ^ Auxiliary.bits p r := by
      unfold B FiniteField.radix
      apply Nat.pow_le_pow_right (by decide)
      exact (ceilDiv_le_iff_le_mul (show 0 < Q.d from hv.digits)).mpr
        ((Nat.le_add_right (Nat.clog 2 p) (Nat.clog 2 r)).trans (Nat.le_mul_of_pos_left _ hv.digits))
    change (DigitPhase.start B (p - 1) j i).natAbs ≤ 2 ^ Auxiliary.bits p r
    rw [DigitPhase.start]
    split
    · rw [Int.natAbs_natCast]
      exact (FiniteField.digit_lt (show 0 < B by unfold B FiniteField.radix; positivity) _ _).le.trans hb
    · simp
  · obtain ⟨Q, hQ, r, _, j, _, t, _, rfl⟩ := hr
    have hn := Nat.clog_pos (by decide : 1 < 2) (Fact.out : p.Prime).one_lt
    have ha : Q.a ≤ Auxiliary.bits p r :=
      hQ.axes_eq.trans_le ((BallSearch.axes_le hn).trans (Nat.le_add_right _ _))
    change Q.N ≤ 2 ^ (3 * Auxiliary.bits p r)
    have hrad : Q.N ≤ 2 ^ (3 * Q.a) := by
      refine hQ.radius_le.trans ?_
      rw [hQ.axes_eq, hQ.radix_eq]
      exact BallSearch.radius_sq_le _
    exact hrad.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 3 ha))
  · obtain ⟨Q, _, r, hr, j, _, t, _, rfl⟩ := hr
    let _ : Fact r.Prime := ⟨(Q.prime_spec hr).1⟩
    have hb := (Nat.sub_le r 1).trans (Auxiliary.bits_bounds p r).2.2
    intro i l
    exact reduced (Auxiliary.order_pos r) hb t ((BallPhase.prepare Q r).A i l)
  · obtain ⟨Q, _, r, hr, j, _, t, _, rfl⟩ := hr
    let _ : Fact r.Prime := ⟨(Q.prime_spec hr).1⟩
    have hb := (Nat.sub_le r 1).trans (Auxiliary.bits_bounds p r).2.2
    intro i
    exact reduced (Auxiliary.order_pos r) hb t ((BallPhase.prepare Q r).linearLog Q.W i)

private theorem levels_le {L : ℕ} (hl : L ≤ 2 ^ b) : levels b L ≤ 34 * (b + 1) := by
  have hm : Nat.clog 2 (PairProducts.m b) ≤ 32 * (b + 1) :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold levels PairProducts.A
  apply Nat.clog_le_of_le_pow
  refine (Nat.mul_le_mul_left _ hl).trans ?_
  rw [← pow_succ', ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem TaskSize.widths (ht : TaskSize T) (a : Group T) :
    Coordinates (widths T a) (rawBits T.b T.d) := by
  intro i
  have hl := (PairInterval.level_le (a i)).trans (levels_le (ht.length i))
  have hd : Height ((2 : ℚ) ^ PairInterval.level (a i)) (34 * (T.b + 1)) := by
    simpa using hnat (Nat.pow_le_pow_right (by decide : 0 < 2) hl)
  exact ((hnat (ht.length i)).div hd).mono (by have := raw_margin T.b T.d; omega)

private theorem endpoint_le {z : ℤ} {L : ℕ} (hz : z.natAbs ≤ 2^b) (hL : L ≤ 2^b)
    (a : Axis b L) : (PairInterval.endpoint z a).natAbs ≤ 2^(b + 1) := by
  rw [pow_succ]
  rcases a with _ | ⟨r, j⟩
  · rw [PairInterval.endpoint]; omega
  · rw [PairInterval.endpoint]
    split
    · refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_natCast]
      omega
    · omega

theorem TaskSize.centers (ht : TaskSize T) (a : Group T) :
    Coordinates (centers T a) (rawBits T.b T.d) := by
  intro i
  have he := Height.int (endpoint_le (ht.corner i) (ht.length i) (a i))
  exact (he.sub ((height_one 0).div height_two)).mono (by have := raw_margin T.b T.d; omega)

private theorem node_height {q s : ℕ} (hn : n ≤ 2^s) (hq : q < 2^14) (i : Fin n) :
    Height (PairWeights.node (2^14) n q i) (2*s + 31) := by
  have hN : Height (((2^14 : ℕ)) : ℚ) 14 := hnat le_rfl
  have hi := hnat (i.isLt.le.trans hn)
  have hm := (hi.add ((height_one 0).div height_two)).div (hnat hn)
  exact (((hnat hq.le).add hm).div hN).mono (by omega)

private theorem count_le (j : ℕ) : precision j ≤ 2^(j + 6) := by
  rw [precision, pow_add, Nat.mul_comm]
  exact le_rfl

private theorem previous_le (j : ℕ) : previous j ≤ 2^(j + 6) := by
  rw [previous]
  split
  · exact Nat.zero_le _
  · exact (count_le _).trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem abscissa_height {j : ℕ} (a : Node j) :
    Height (PairModes.abscissa a) (2*(j + 6) + 31) := by
  rw [PairModes.abscissa]
  split
  · exact node_height (count_le _) a.2.1.isLt _
  · exact node_height (previous_le _) a.2.1.isLt _

private theorem parameter_nodes (P : Pairing T.d) (a : Group T) (q : Item T) :
    Coordinates (parameters T P a q).node (rawBits T.b T.d) := by
  intro i
  have hk := Nat.le_of_lt_succ (q.1.val i).isLt
  have hd : depth T.b T.d ≤ cutoff T.b T.d := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  exact (abscissa_height (q.2 i)).mono (by have := raw_margin T.b T.d; omega)

private theorem grid_height {L : ℕ} {a w : ℚ} (ha : Height a H) (hw : Height w H)
    (j : Fin (L + 1)) : Height (PairRational.nodes L a w j) (2 * H + 2 * L + 1) := by
  have hj : Height (j.val : ℚ) L := (hnat_self _).mono (Nat.le_of_lt_succ j.isLt)
  exact (ha.add ((hw.div (hnat_self L)).mul hj)).mono (by omega)

private theorem node_inputs (ht : TaskSize T) (P : Pairing T.d) (a : Group T)
    (j : Outer T) (q : Item T) (k : Inner T) :
    Input (parameters T P a q) (widths T a) (centers T a)
      (PairRational.nodes (8192 * lam T.b T.d) 2 (1/64) j)
      (PairRational.nodes (64 * cutoff T.b T.d) 0 (1/4) k) (rawBits T.b T.d) := by
  have := raw_margin T.b T.d
  refine ⟨ht.widths a, ht.centers a, ?_, ?_, parameter_nodes P a q, ?_⟩
  · exact (grid_height (height_two.mono (by decide : 1 ≤ 6))
      (show Height (1/64) 6 by norm_num [Height]) j).mono (by omega)
  · exact (grid_height (height_zero 2) (show Height (1/4) 2 by norm_num [Height]) k).mono (by omega)
  · intro i
    change Height (PairWeights.sign (q.2 i).1.2.2) _
    rw [PairWeights.sign]
    split
    · exact height_one _
    · exact (height_one _).neg

def outputBits (b d : ℕ) := completeBits d (d/2) (rawBits b d)

theorem output_bits (ht : TaskSize T) (P : Pairing T.d) (a : Group T) (j : Outer T)
    (q : Item T) (k : Inner T) :
    OutputBits (output T P a j q k) (outputBits T.b T.d) :=
  (node_inputs ht P a j q k).compute

private theorem plus_pow {x y i j : ℕ} (hx : x ≤ 2^i) (hy : y ≤ 2^j) :
    x + y ≤ 2^(i + j + 1) := by
  have hi := hx.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right i j))
  have hj := hy.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left j i))
  rw [pow_succ]
  omega

theorem argument_bits (ht : TaskSize T) (l : BallInterpolation.Index T.N) :
    Height (PairShellNode.argument T l) (rawBits T.b T.d) := by
  let C := cutoff T.b T.d
  have hs : PairShell.shift T C ≤ T.N + (4 * (512 * C) + 1) := by
    rw [← Nat.add_assoc]
    exact BallWindow.shift_le (PairShell.raised T C)
  have hl := (Nat.le_of_lt_succ l.isLt).trans ht.radius
  have ha := hs.trans (plus_pow ht.radius Nat.lt_two_pow_self.le)
  exact ((hnat ha).add (hnat hl)).mono (by unfold C; have := raw_margin T.b T.d; omega)

/-- Bounds on the number of rows and all rational inputs to the lattice evaluator. -/
def rowsBound (b d : ℕ) :=
  rowBound d (4 * detBits d (outputBits b d))

def arrayBits (b d : ℕ) :=
  dataBits d (outputBits b d) (16 * detBits d (4 * detBits d (outputBits b d)) + 1)

private theorem raw_le (b d : ℕ) : rawBits b d ≤ outputBits b d := by
  unfold outputBits completeBits
  omega

theorem request_bits [Fact p.Prime] (hr : Requested g h (dim p) T) (P : Pairing T.d)
    (a : Group T) (j : Outer T) (q : Item T) (k : Inner T) (l : BallInterpolation.Index T.N) :
    let D := output T P a j q k
    let B := arrayBits T.b T.d
    (PairShellNode.factor D).m ≤ rowsBound T.b T.d ∧
    Entries (PairShellNode.basis T D l) B ∧ Coordinates (PairShellNode.shift T D) B ∧
    Coordinates (PairShellNode.modulation T D) B := by
  have ht := task_size hr
  have hv := hr.good (BallFourier.pair_digits_pos p) (BallWindow.pair_digits_le p)
  have hg := PairShellNode.gram_pos T P a j q k hv.toValid
  have hi := (PairGramInput.represents T P a j q k).inv_eq
  have he := output_bits ht P a j q k
  have hb : T.b + T.b ≤ outputBits T.b T.d :=
    le_trans (by have := raw_margin T.b T.d; omega) (raw_le T.b T.d)
  exact inverse_data_bounds hg hi ((argument_bits ht l).mono (raw_le _ _)) he.matrix
    (ht.matrix.mono hb) he.center (fun i => (ht.vector i).mono hb)

end DLog.PairRows
