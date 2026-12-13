import DLog.Realization
import DLog.SizeReduction

/-!
# A reduction trace with explicit basis changes

A fixed selector supplies one HKZ result per nonsingular input matrix. Every
later decision and every matrix in the final answer is computed from those
local results. The selector is the only part extracted from an existence proof.
-/

noncomputable section

namespace DLog.Canonical

open Matrix DLog.Realization DLog.Triangular DLog.Segment
open DLog.SplitGeometry (dualR dualR_positive dualR_lengths dualR_involutive)

variable {n m : ℕ}

/-- A concrete change of integer basis and orthonormal frame. -/
structure Change (n : ℕ) where
  M : ZMat n
  U : Mat n
  unit : IsUnit M
  orth : Uᵀ * U = 1

namespace Change

def act (T : Change n) (A : Mat n) : Mat n := T.U * (A * castMat T.M)

theorem transforms (T : Change n) (A : Mat n) : Transforms A (T.act A) :=
  ⟨T.M, T.U, T.unit, T.orth, rfl⟩

def identity (n : ℕ) : Change n := ⟨1, 1, isUnit_one, by simp⟩

theorem identity_act (A : Mat n) : (identity n).act A = A := by
  simp [identity, act, castMat_one]

/-- First apply `T`, then `S`. The basis changes multiply in forward order
and the frame changes multiply in reverse order. -/
def thenApply (T S : Change n) : Change n where
  M := T.M * S.M
  U := S.U * T.U
  unit := T.unit.mul S.unit
  orth := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S.Uᵀ, S.orth, Matrix.one_mul, T.orth]

theorem thenApply_act (T S : Change n) (A : Mat n) :
    (T.thenApply S).act A = S.act (T.act A) := by
  simp only [thenApply, act, castMat_mul, Matrix.mul_assoc]

private theorem unit_transpose (T : Change n) : IsUnit T.Mᵀ := by
  rw [isUnit_iff_isUnit_det, det_transpose]
  exact (isUnit_iff_isUnit_det _).mp T.unit

/-- Return a change on the reversed dual to the primal orientation. -/
def reverseDual (T : Change n) : Change n where
  M := ((T.Mᵀ)⁻¹).submatrix Fin.revPerm Fin.revPerm
  U := dualR T.U
  unit := by
    rw [isUnit_iff_isUnit_det, det_submatrix_equiv_self]
    exact isUnit_nonsing_inv_det _ ((isUnit_iff_isUnit_det _).mp T.unit_transpose)
  orth := dualR_orthogonal T.orth

theorem reverseDual_act (T : Change n) (A : Mat n) :
    T.reverseDual.act (dualR A) = dualR (T.act A) := by
  have he : dualR (castMat T.M) = castMat T.reverseDual.M := by
    rw [dualR, show (castMat T.M)ᵀ = castMat T.Mᵀ by rfl, ← castMat_inv T.unit_transpose]
    rfl
  rw [act, act, dualR_mul, dualR_mul, he]
  rfl

def onPrefix (T : Change n) (m : ℕ) : Change (n + m) where
  M := Realization.extend m T.M
  U := Realization.extend m T.U
  unit := extend_unit T.unit m
  orth := extend_orthogonal T.orth m

theorem onPrefix_act (T : Change n) {A : Mat (n + m)} (ha : Positive A) :
    (T.onPrefix m).act A = pack (T.act (front n m A)) (T.U * cross n m A) (back n m A) := by
  rw [act, onPrefix, extend_cast]
  conv_lhs => rw [← pack_of_positive ha]
  simp [Realization.extend, pack_mul, act]

/-- Append the explicit upper unitriangular matrix obtained by nearest-integer
column reductions. No selection of a new basis is involved. -/
def normalize (T : Change n) (A : Mat n) (hp : Positive (T.act A)) : Change n where
  M := T.M * SizeReduction.matrix (T.act A) hp
  U := T.U
  unit := T.unit.mul (SizeReduction.matrix_spec (T.act A) hp).1
  orth := T.orth

theorem normalize_act (T : Change n) (A : Mat n) (hp : Positive (T.act A)) :
    (T.normalize A hp).act A = T.act A * castMat (SizeReduction.matrix (T.act A) hp) := by
  simp only [normalize, act, castMat_mul, Matrix.mul_assoc]

theorem normalize_spec (T : Change n) (A : Mat n) (hp : Positive (T.act A)) :
    let B := (T.normalize A hp).act A
    Positive B ∧ lengths B = lengths (T.act A) ∧ SizeReduction.SizeReduced B ∧
      (ProjectedShortest (T.act A) → ProjectedShortest B) := by
  obtain ⟨_, _, _, hb, hd, hs, hk⟩ := SizeReduction.matrix_spec (T.act A) hp
  rw [normalize_act]
  exact ⟨hb, congrArg List.ofFn (funext hd), hs, hk⟩

end Change

/-- One HKZ call. In particular the integral transformation returned by
that call is part of the data and can be used by the caller. -/
structure Reduced (A : Mat n) where
  change : Change n
  pos : Positive (change.act A)
  shortest : ProjectedShortest (change.act A)
  sizeReduced : SizeReduction.SizeReduced (change.act A)

abbrev Selector := ∀ {n : ℕ} (A : Mat n), A.det ≠ 0 → Reduced A

/-- A size-reduced projected-shortest basis exists for every legal input. -/
theorem reduced_nonempty (oracle : HKZOracle) (A : Mat n) (ha : A.det ≠ 0) :
    Nonempty (Reduced A) := by
  obtain ⟨M, U, hM, hU, hp, hs⟩ := oracle A ha
  let T : Change n := ⟨M, U, hM, hU⟩
  have hT := T.normalize_spec A hp
  exact ⟨⟨T.normalize A hp, hT.1, hT.2.2.2 hs, hT.2.2.1⟩⟩

/-- The only local choice is among bases that are already size-reduced.
An arbitrary integral shear of a valid basis need not be a valid output. -/
def select (oracle : HKZOracle) : Selector := fun A ha =>
  Classical.choice (reduced_nonempty oracle A ha)

/-- The earliest minimum prefix. If extending the minimum in the tail
would only tie the empty prefix, the empty prefix wins. -/
def cut : List ℝ → List ℝ × List ℝ
  | [] => ([], [])
  | x :: t =>
    let (p, s) := cut t
    if x * p.prod < 1 then (x :: p, s) else ([], x :: t)

theorem cut_spec {r : List ℝ} (hp : ∀ x ∈ r, 0 < x) :
    r = (cut r).1 ++ (cut r).2 ∧ Enumeration.Earliest r (cut r).1 := by
  induction r with
  | nil =>
    refine ⟨rfl, List.nil_prefix, ?_, ?_⟩
    · intro q hq
      rw [List.prefix_nil.mp hq]
      exact le_rfl
    · intro q _ hq
      exact (Nat.not_lt_zero _ hq).elim
  | cons x t ih =>
    have hx := hp x (by simp)
    specialize ih (fun y hy => hp y (by simp [hy]))
    rw [cut]
    generalize cut t = w at ih ⊢
    obtain ⟨p, s⟩ := w
    change t = p ++ s ∧ Enumeration.Earliest t p at ih
    obtain ⟨ht, he⟩ := ih
    dsimp only
    split
    · rename_i h
      have hpref : x :: p <+: x :: t := ⟨s, by rw [ht]; rfl⟩
      refine ⟨by rw [ht]; rfl, hpref, ?_, ?_⟩
      · rintro (_ | ⟨y, q⟩) hq
        · exact h.le
        · obtain ⟨tail, ht'⟩ := hq
          obtain ⟨rfl, hqt⟩ := List.cons.inj ht'
          exact mul_le_mul_of_nonneg_left (he.minimal q ⟨tail, hqt⟩) hx.le
      · rintro (_ | ⟨y, q⟩) hq hlen
        · exact h
        · obtain ⟨tail, ht'⟩ := hq
          obtain ⟨rfl, hqt⟩ := List.cons.inj ht'
          exact mul_lt_mul_of_pos_left (he.strict q ⟨tail, hqt⟩ (Nat.lt_of_succ_lt_succ hlen)) hx
    · rename_i h
      refine ⟨rfl, List.nil_prefix, ?_, ?_⟩
      · rintro (_ | ⟨y, q⟩) hq
        · exact le_rfl
        · obtain ⟨tail, ht'⟩ := hq
          obtain ⟨rfl, hqt⟩ := List.cons.inj ht'
          exact (le_of_not_gt h).trans
            (mul_le_mul_of_nonneg_left (he.minimal q ⟨tail, hqt⟩) hx.le)
      · intro q _ hq
        exact (Nat.not_lt_zero _ hq).elim

/-- A specific pair of matrices realizing a prescribed list in QR coordinates. -/
structure Witness (A : Mat n) (w : List ℝ) where
  change : Change n
  pos : Positive (change.act A)
  diag : lengths (change.act A) = w

namespace Witness

variable {A : Mat n} {p s w : List ℝ}

/-- Compose a known first step with a recursive change of basis. -/
def after (T : Change n) (W : Witness (T.act A) w) : Witness A w where
  change := T.thenApply W.change
  pos := by rw [Change.thenApply_act]; exact W.pos
  diag := by rw [Change.thenApply_act]; exact W.diag

/-- Apply the reversed inverse transpose to the recursive output. -/
def fromDual (ha : Positive A) (W : Witness (dualR A) w) :
    Witness A (Enumeration.dual w) where
  change := W.change.reverseDual
  pos := by
    have h := W.change.reverseDual_act (dualR A)
    rw [dualR_involutive ha] at h
    rw [h]
    exact dualR_positive W.pos
  diag := by
    have h := W.change.reverseDual_act (dualR A)
    rw [dualR_involutive ha] at h
    rw [h]
    exact (dualR_lengths W.pos).trans (congrArg Enumeration.dual W.diag)

/-- Keep the suffix fixed while applying both changes to the prefix. -/
def extendTo {B : Mat (n + m)} (hb : Positive B)
    (W : Witness (front n m B) w) (hs : lengths (back n m B) = s) :
    Witness B (w ++ s) where
  change := W.change.onPrefix m
  pos := by
    rw [Change.onPrefix_act _ hb]
    exact pack_positive W.pos hb.back_pos _
  diag := by
    rw [lengths_split, Change.onPrefix_act _ hb, pack_front, pack_back, W.diag, hs]

/-- Unwind one reversal and extend by the identity, using the actual
matrices returned by the recursive call. -/
def lift (ha : Positive A) (he : lengths A = p ++ s)
    (W : Witness (dualPrefix ha p.length).basis w) :
    Witness A (Enumeration.dual w ++ s) := by
  have hn : n = p.length + s.length := by rw [← lengths_length A, he, List.length_append]
  subst n
  rw [dualPrefix_split] at W
  change Witness (dualR (front p.length s.length A)) w at W
  have hs := List.append_inj_right ((lengths_split A).symm.trans he) (lengths_length _)
  exact (W.fromDual ha.front_pos).extendTo ha hs

def resize (e : n = m) (W : Witness A w) : Witness (cast (congrArg Mat e) A) w := by
  subst m
  exact W

end Witness

/-- The active basis, together with its input lengths for rank and volume
accounting. Only the actual basis is sent to the selector. -/
structure State where
  rank : ℕ
  basis : Mat rank
  nz : basis.det ≠ 0
  input : List ℝ
  dim : input.length = rank
  volume : input.prod = |basis.det|

/-- Initially the first reduced QR basis supplies the length list. No arbitrary
orthogonal frame is chosen separately. -/
def start (S : Selector) (F : Mat n) (hf : F.det ≠ 0) : State where
  rank := n
  basis := F
  nz := hf
  input := lengths ((S F hf).change.act F)
  dim := lengths_length _
  volume := by
    rw [lengths_prod (S F hf).pos, ← ((S F hf).change.transforms F).abs_det,
      abs_of_pos (S F hf).pos.det_pos]

/-- A recursive state has the positive QR matrix of the reversed dual prefix. -/
private def child (x : Realization.State) : State where
  rank := x.rank
  basis := x.basis
  nz := x.pos.det_pos.ne'
  input := lengths x.basis
  dim := lengths_length _
  volume := by rw [lengths_prod x.pos, abs_of_pos x.pos.det_pos]

def procedure (S : Selector) : Enumeration.Reduction State where
  input a := a.input
  hkz a := lengths ((S a.basis a.nz).change.act a.basis)
  next a k := child (dualPrefix (S a.basis a.nz).pos k)
  pos a := lengths_pos (S a.basis a.nz).pos
  rank a := (lengths_length _).trans a.dim.symm
  volume a := by
    let r := S a.basis a.nz
    rw [lengths_prod r.pos, a.volume, ← (r.change.transforms a.basis).abs_det,
      abs_of_pos r.pos.det_pos]
  segment a := segment_bound (S a.basis a.nz).pos (S a.basis a.nz).shortest
  next_input a _ hp := dualPrefix_lengths (S a.basis a.nz).pos hp

/-- Every recursive return carries both the trace and its basis changes. -/
structure Result (S : Selector) (a : State) where
  steps : ℕ
  left : List ℝ
  right : List ℝ
  run : Enumeration.Run (procedure S) a steps left right
  witness : Witness a.basis (left ++ right)

namespace Result

variable {S : Selector} {a : State}

private theorem empty_positive (hz : (procedure S).input a = []) :
    Positive a.basis ∧ lengths a.basis = [] := by
  have hn : a.rank = 0 := a.dim.symm.trans (List.length_eq_zero_iff.mpr hz)
  have emp : IsEmpty (Fin a.rank) := ⟨fun i => (Nat.not_lt_zero i.val) (i.isLt.trans_eq hn)⟩
  exact ⟨⟨fun {i} => isEmptyElim i, fun i => isEmptyElim i⟩,
    List.length_eq_zero_iff.mp ((lengths_length _).trans hn)⟩

def done (hz : (procedure S).input a = []) : Result S a where
  steps := 0
  left := []
  right := []
  run := .done hz
  witness := ⟨Change.identity _, by rw [Change.identity_act]; exact (empty_positive hz).1,
    by rw [Change.identity_act]; exact (empty_positive hz).2⟩

def step {p s : List ℝ} (hz : (procedure S).input a ≠ [])
    (hs : (procedure S).hkz a = p ++ s) (he : Enumeration.Earliest ((procedure S).hkz a) p)
    (r : Result S ((procedure S).next a p.length)) : Result S a where
  steps := r.steps + 1
  left := Enumeration.dual r.right
  right := Enumeration.dual r.left ++ s
  run := .step hz hs he r.run
  witness := by
    rw [← List.append_assoc, ← Enumeration.dual_append]
    exact (r.witness.lift (S a.basis a.nz).pos hs).after (S a.basis a.nz).change

end Result

/-- Recursion follows the unique earliest minimum prefix. The decreasing
measure charges at most one extra step when the initial volume is below one. -/
def solve (S : Selector) (a : State) : Result S a :=
  if hz : (procedure S).input a = [] then Result.done hz
  else
    let h := cut_spec ((procedure S).pos a)
    Result.step hz h.1 h.2 (solve S ((procedure S).next a (cut ((procedure S).hkz a)).1.length))
termination_by Enumeration.budget ((procedure S).input a)
decreasing_by exact (procedure S).decrease hz (cut_spec ((procedure S).pos a)).2

/-- Output format for the ordered partial Poisson transform. -/
structure TraceData (F : Mat n) where
  k : ℕ
  l : ℕ
  e : n = k + l
  M : ZMat (k + l)
  U : Mat (k + l)
  G : Enumeration.Reduction State
  a : State
  steps : ℕ
  unimodular : IsUnit M.det
  orthogonal : Uᵀ * U = 1
  triangular : Positive (U * (cast (congrArg Mat e) F * castMat M))
  run : Enumeration.Run G a steps
    (lengths (front k l (U * (cast (congrArg Mat e) F * castMat M))))
    (lengths (back k l (U * (cast (congrArg Mat e) F * castMat M))))
  sizeReduced : SizeReduction.SizeReduced (U * (cast (congrArg Mat e) F * castMat M))

namespace Result

variable {S : Selector} {a : State}

theorem dim (r : Result S a) : a.rank = r.left.length + r.right.length := by
  rw [← a.dim, ← List.length_append]
  exact r.run.rank_volume.1.symm

/-- Resize the recursively computed change to the two output dimensions,
then size-reduce the entire ordered basis, preserving the trace diagonal. -/
def traceData (r : Result S a) : TraceData a.basis :=
  let W := r.witness.resize r.dim
  let F := cast (congrArg Mat r.dim) a.basis
  let T := W.change.normalize F W.pos
  let hT := W.change.normalize_spec F W.pos
  { k := r.left.length
    l := r.right.length
    e := r.dim
    M := T.M
    U := T.U
    G := procedure S
    a := a
    steps := r.steps
    unimodular := (isUnit_iff_isUnit_det _).mp T.unit
    orthogonal := T.orth
    triangular := hT.1
    sizeReduced := hT.2.2.1
    run := by
      have he := (lengths_split (n := r.left.length) (m := r.right.length)
        (T.act F)).symm.trans (hT.2.1.trans W.diag)
      obtain ⟨hl, hr⟩ := List.append_inj he (lengths_length _)
      exact (congrArg₂ (Enumeration.Run (procedure S) a r.steps) hl hr).symm ▸ r.run }

theorem steps_le (r : Result S a) : r.steps ≤ a.rank + 1 :=
  r.run.steps_le.trans_eq (congrArg (· + 1) a.dim)

end Result

/-- No choice is made after the local selector is fixed. -/
def realizeWith (S : Selector) (F : Mat n) (hf : F.det ≠ 0) : TraceData F :=
  (solve S (start S F hf)).traceData

def explicitRealization (oracle : HKZOracle) (F : Mat n) (hf : F.det ≠ 0) : TraceData F :=
  realizeWith (select oracle) F hf

theorem explicit_procedure (oracle : HKZOracle) (F : Mat n) (hf : F.det ≠ 0) :
    (explicitRealization oracle F hf).G = procedure (select oracle) := rfl

theorem explicit_input (oracle : HKZOracle) (F : Mat n) (hf : F.det ≠ 0) :
    (explicitRealization oracle F hf).a = start (select oracle) F hf := rfl

theorem explicit_steps (oracle : HKZOracle) (F : Mat n) (hf : F.det ≠ 0) :
    (explicitRealization oracle F hf).steps ≤ n + 1 :=
  (solve (select oracle) (start (select oracle) F hf)).steps_le

end DLog.Canonical
