import DLog.BallSums
import DLog.PairLimit

/-!
# Weighted Fourier inversion, streaming CRT and the counted ball search

The input evaluator estimates the positive sum over one signed ball times
one nonempty filter box. The negative weight transform uses the certified
rational unit-root approximation. Rounding is done separately in each box.
The executable version uses rational pairs and a fold over frequencies.
-/

namespace DLog.BallFourier

open Finset
open DLog.BallCRT (Query Needed)
open DLog.BallPhase
open DLog.Auxiliary (bits bits_bounds)
open DLog.RationalInput (value)

variable {p r d : ℕ} {g h : (ZMod p)ˣ}

/-- One positive-frequency task. The arguments of the phase are integral
or rational even in the specification with complex output. -/
abbrev input (Q : Query p) (r : ℕ) (j : Fin Q.d) (t : ℕ) : Task :=
  (prepare Q r).task p Q.W Q.N j t

def Close (S : Task → ℂ) (T : Task) : Prop :=
  ‖S T - T.target‖ ≤ (1 / 2 : ℝ) ^ (20 * T.b)

def Local (Q : Query p) (r : ℕ) (S : Task → ℂ) : Prop :=
  ∀ j ∈ active p Q.d, ∀ t ∈ range (r - 1), Close S (input Q r j t)

/-- Accuracy is required only on bounded positive-dimensional subproblems
for the membership or order target, selected primes, live boxes and actual
frequency indices. The small-input branch needs no estimates. -/
def Accurate (g h : (ZMod p)ˣ) (d : ℕ) (S : Task → ℂ) : Prop :=
  ∀ Q, Needed g h d Q → ∀ r ∈ Q.primes, Local Q r S

theorem accurate_of_valid [Fact p.Prime] {S : Task → ℂ} (hd : 0 < d)
    (hs : ∀ T : Task, T.Valid → Close S T) : Accurate g h d S := by
  intro Q hn r hr j hj t _
  have : Fact r.Prime := ⟨(Q.prime_spec hr).1⟩
  exact hs _ (Data.task_valid Q (prepare Q r) (hn.fits hd) hn.dim_pos hn.radius_pos hj t)

/-! ## The weighted transform, computed without external estimates -/

theorem negative_eq (Q : Query p) (r t : ℕ) :
    AuxStream.negative p r t (prepare Q r).w =
      RationalInput.transform (Exponentials.negativeRoot p) r t := by
  rw [w_eq, AuxStream.negative, AuxStream.sum_eq]
  apply Prod.ext <;> simp only [RationalInput.transform, Prod.fst_sum, Prod.snd_sum]

theorem negative_error [Fact r.Prime] (Q : Query p) (t : ℕ) :
    ‖value (AuxStream.negative p r t (prepare Q r).w) -
      Auxiliary.factorF (prepare Q r).w t‖ ≤ ((2 : ℝ) ^ (20 * bits p r))⁻¹ := by
  rw [negative_eq, RationalInput.value_transform, w_eq]
  exact Auxiliary.factorF_error _ (bits_bounds p r).2.2 t
    (E := fun s => value (Exponentials.negativeRoot p r t s))
    (fun s _ => Exponentials.negativeRoot_error p r t s)

/-! ## Per-box inversion -/

noncomputable def roundedComplex (S : Task → ℂ) (Q : Query p) (r : ℕ) (j : Fin Q.d) : ℤ :=
  round (Fourier.average (r - 1) (fun t =>
    value (AuxStream.negative p r t (prepare Q r).w) * S (input Q r j t))).re

/-- The recovered integer is the sum of the actual standard representatives
of the powers, with each ball vector counted separately. -/
theorem roundedComplex_eq [Fact p.Prime] [Fact r.Prime] (Q : Query p) (hf : Q.Fits)
    {j : Fin Q.d} {S : Task → ℂ}
    (hs : ∀ t ∈ range (r - 1), Close S (input Q r j t)) :
    roundedComplex S Q r j =
      ∑ z ∈ points Q j, Auxiliary.weight (prepare Q r).w
        ((prepare Q r).exponent Q.W z.1 z.2 % (r - 1)) := by
  have hb := bits_bounds p r
  apply Fourier.recover_from_factors (Auxiliary.order_pos r) (points Q j)
    (fun z => (prepare Q r).exponent Q.W z.1 z.2) (Auxiliary.weight (prepare Q r).w) hb.1
    (A := fun t => value (AuxStream.negative p r t (prepare Q r).w))
    (D := fun t => S (input Q r j t))
  · exact fun t _ => Auxiliary.norm_factorF _ t hb.2.2
  · intro t _
    refine (Fourier.norm_boxTransform _ _ _ _).trans ?_
    exact_mod_cast card_points (r := r) Q hf j
  · exact fun t _ => negative_error Q t
  · intro t ht
    have h := hs t ht
    unfold Close input at h
    rw [Data.target_eq Q _ hf, one_div, inv_pow] at h
    exact h

theorem roundedComplex_cast [Fact p.Prime] [Fact r.Prime] (Q : Query p)
    (hf : Q.Fits) (hv : Q.Valid r) {j : Fin Q.d} {S : Task → ℂ}
    (hs : ∀ t ∈ range (r - 1), Close S (input Q r j t)) :
    (roundedComplex S Q r j : ZMod r) = ((∑ z ∈ points Q j, term Q z.1 z.2 : ℕ) : ZMod r) := by
  rw [roundedComplex_eq Q hf hs, Int.cast_sum, Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Auxiliary.weight_cast (w_spec Q), term_cast Q hv]

noncomputable def residueComplex (S : Task → ℂ) (Q : Query p) (r : ℕ) : ℕ :=
  (∑ j ∈ active p Q.d, (roundedComplex S Q r j : ZMod r)).val

theorem residueComplex_modEq [Fact p.Prime] [Fact r.Prime] (Q : Query p)
    (hf : Q.Fits) (hv : Q.Valid r) {S : Task → ℂ} (hs : Local Q r S) :
    residueComplex S Q r ≡ Q.lift [MOD r] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [residueComplex, ZMod.natCast_zmod_val, lift_boxes Q hf.digits, Nat.cast_sum]
  exact sum_congr rfl fun j hj => roundedComplex_cast Q hf hv (hs j hj)

theorem accurate_residues [Fact p.Prime] {S : Task → ℂ}
    (hd : 0 < d) (hs : Accurate g h d S) : BallCRT.Accurate g h d (residueComplex S) := by
  intro Q hn r hr
  have hspec := Q.prime_spec hr
  have : Fact r.Prime := ⟨hspec.1⟩
  exact residueComplex_modEq Q (hn.fits hd) hspec.2.2.2.1 (hs Q hn r hr)

noncomputable def runComplex (g h : (ZMod p)ˣ) (d : ℕ) (S : Task → ℂ) : ℕ × Option ℕ :=
  BallCRT.run g h d (residueComplex S)

theorem runComplex_eq [Fact p.Prime] {S : Task → ℂ} (hd : 0 < d)
    (hs : Accurate g h d S) : runComplex g h d S = BallLift.run g h :=
  BallCRT.run_eq (accurate_residues hd hs) hd

/-- Common specification for both choices of the filter dimension. -/
theorem runComplex_correct [Fact p.Prime] {S : Task → ℂ} (hd : 0 < d)
    (hs : Accurate g h d S) :
    match (runComplex g h d S).2 with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  rw [runComplex_eq hd hs]
  exact BallLift.run_correct g h

/-! ## Executable inversion and counted solver -/

abbrev Evaluator := Task → ℚ × ℚ

noncomputable def interpret (S : Evaluator) (T : Task) := value (S T)

/-- The accumulator is the real part of the product. The two transforms
use folds over the frequency and exponent indices, respectively. -/
def rounded (S : Evaluator) {k : ℕ} (D : Data k d r) (p W N : ℕ) (j : Fin d) : ℤ :=
  let q := r - 1
  round (AuxStream.sum q (fun t =>
    RationalInput.realProduct (AuxStream.negative p r t D.w)
      (S (D.task p W N j t))) / (q : ℚ))

def residue (S : Evaluator) (Q : Query p) (r : ℕ) : ℕ :=
  let D := prepare Q r
  (∑ j ∈ active p Q.d, (rounded S D p Q.W Q.N j : ZMod r)).val

def count (S : Evaluator) (Q : Query p) : ZMod p := Q.answer (residue S Q)

def run (g h : (ZMod p)ˣ) (d : ℕ) (S : Evaluator) : ℕ × Option ℕ :=
  BallCRT.run g h d (residue S)

def solve (g h : (ZMod p)ˣ) (d : ℕ) (S : Evaluator) : Option ℕ :=
  (run g h d S).2

variable {S : Evaluator}

theorem rounded_eq (S : Evaluator) (Q : Query p) (r : ℕ) (j : Fin Q.d) :
    rounded S (prepare Q r) p Q.W Q.N j = roundedComplex (interpret S) Q r j := by
  simp only [rounded, AuxStream.sum_eq]
  exact RationalInput.rounded_eq (r - 1) (fun t => AuxStream.negative p r t (prepare Q r).w)
    (fun t => S (input Q r j t))

theorem residue_eq (S : Evaluator) : residue (p := p) S = residueComplex (interpret S) := by
  funext Q r
  simp only [residue, rounded_eq, residueComplex]

/-- Exact local residue without any global search hypotheses. -/
theorem residue_modEq [Fact p.Prime] [Fact r.Prime] (Q : Query p)
    (hf : Q.Fits) (hv : Q.Valid r) (hs : Local Q r (interpret S)) :
    residue S Q r ≡ Q.lift [MOD r] := by
  rw [residue_eq]
  exact residueComplex_modEq Q hf hv hs

theorem recover_eq [Fact p.Prime] (Q : Query p) (hf : Q.Fits)
    (hs : ∀ r ∈ Q.primes, Local Q r (interpret S)) :
    Q.recover (residue S Q) = Q.lift % p := by
  refine Q.recover_eq hf fun r hr => ?_
  have hspec := Q.prime_spec hr
  have : Fact r.Prime := ⟨hspec.1⟩
  exact residue_modEq Q hf hspec.2.2.2.1 (hs r hr)

/-- One arbitrary admissible ball query, independent of either digit setting. -/
theorem count_eq [Fact p.Prime] (Q : Query p) (hf : Q.Fits)
    (hs : 0 < Q.k → 0 < Q.N → ∀ r ∈ Q.primes, Local Q r (interpret S)) :
    count S Q = (BallSearch.count Q.g Q.B Q.C Q.k Q.N Q.h : ZMod p) := by
  by_cases h : Q.k = 0 ∨ Q.N = 0
  · exact Q.answer_singleton h _
  rw [count, Query.answer, if_neg h, Query.count, recover_eq Q hf (hs (by omega) (by omega)),
    ZMod.natCast_mod, Query.lift]
  exact BallLift.lift_normalized Q.g Q.h Q.C hf.digits hf.radius

/-- This bound on the number of search probes holds even for inaccurate inputs. -/
theorem run_calls (g h : (ZMod p)ˣ) (d : ℕ) (S : Evaluator) :
    (run g h d S).1 ≤ 2 ^ (11 * BallSearch.axes (Nat.clog 2 p) + 5) :=
  BallSearch.run_calls g h _

theorem run_eq_complex (g h : (ZMod p)ˣ) (d : ℕ) (S : Evaluator) :
    run g h d S = runComplex g h d (interpret S) := by
  rw [run, residue_eq, runComplex]

theorem run_eq [Fact p.Prime] (hd : 0 < d) (hs : Accurate g h d (interpret S)) :
    run g h d S = BallLift.run g h :=
  (run_eq_complex g h d S).trans (runComplex_eq hd hs)

theorem solve_correct [Fact p.Prime] (hd : 0 < d) (hs : Accurate g h d (interpret S)) :
    match solve g h d S with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i := by
  rw [solve, run_eq hd hs]
  exact BallLift.run_correct g h

/-! ## The two dimension choices -/

theorem ball_digits_pos (p : ℕ) [Fact p.Prime] : 0 < BallLimit.digits (Nat.clog 2 p) := by
  have h := Nat.clog_pos (by decide : 1 < 2) (Fact.out : p.Prime).one_lt
  unfold BallLimit.digits Cost.dimension Cost.ceilDigits
  omega

theorem pair_digits_pos (p : ℕ) [Fact p.Prime] : 0 < PairLimit.digits (Nat.clog 2 p) := by
  have h := Nat.clog_pos (by decide : 1 < 2) (Fact.out : p.Prime).one_lt
  apply lt_of_lt_of_le _ (PairLimit.digits_round _).1
  unfold Cost.dimension Cost.ceilDigits
  omega

def solveBall (g h : (ZMod p)ˣ) (S : Evaluator) : Option ℕ :=
  solve g h (BallLimit.digits (Nat.clog 2 p)) S

def solvePair (g h : (ZMod p)ˣ) (S : Evaluator) : Option ℕ :=
  solve g h (PairLimit.digits (Nat.clog 2 p)) S

theorem solveBall_correct [Fact p.Prime]
    (hs : Accurate g h (BallLimit.digits (Nat.clog 2 p)) (interpret S)) :
    match solveBall g h S with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  solve_correct (ball_digits_pos p) hs

theorem solvePair_correct [Fact p.Prime]
    (hs : Accurate g h (PairLimit.digits (Nat.clog 2 p)) (interpret S)) :
    match solvePair g h S with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  solve_correct (pair_digits_pos p) hs

end DLog.BallFourier
