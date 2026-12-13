import DLog.GramLoop

/-!
# Agreement of the rational split with the analysis of the enumeration tree

The orthogonal rotations are only witnesses. The integer matrix, dimensions
and recursive Gram matrices are taken from the executable calculation.
-/

namespace DLog.GramLoop

open Matrix DLog.Realization DLog.Triangular DLog.Segment
open DLog.RationalGeometry (QMat castMatrix)
open DLog.GramMatrix (Valid change onPrefix reverseDual)
open DLog.GramData (squares)
open DLog.SplitGeometry (dualR dualR_positive dualR_lengths)
open DLog.Canonical (Witness Change)
open DLog.Enumeration (Run Earliest)

noncomputable section

variable {n k l : ℕ}

/-- Real and rational descriptions of the same input. -/
structure Node where
  rank : ℕ
  G : QMat rank
  R : Mat rank
  pos : Positive R
  gram : castMatrix G = Rᵀ * R

namespace Node

theorem valid (a : Node) : Valid a.G := ⟨a.R, a.pos.det_pos.ne', a.gram⟩

def block (R : Mat n) (hk : k ≤ n) : Mat k :=
  R.submatrix (Fin.castLE hk) (Fin.castLE hk)

theorem block_pos {R : Mat n} (hp : Positive R) (hk : k ≤ n) :
    Positive (block R hk) :=
  ⟨fun {_ _} hij => hp.upper hij, fun i => hp.diag (Fin.castLE hk i)⟩

theorem block_gram {G : QMat n} {R : Mat n} (hp : Positive R)
    (hg : castMatrix G = Rᵀ * R) (hk : k ≤ n) :
    castMatrix (GramData.dualPrefix G k) = (dualR (block R hk))ᵀ * dualR (block R hk) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact GramData.dualPrefix_eq G hp hg

/-- A rotation witnessing the actual integer change. -/
theorem exists_step (S : Proposal) (a : Node) :
    ∃ T : Change a.rank, T.M = choose S a.G a.valid ∧ Positive (T.act a.R) :=
  GramMatrix.triangular_change a.pos.det_pos.ne' (accepts_iff.mp (choose_spec S a.G a.valid)).1

def step (S : Proposal) (a : Node) : Change a.rank := (a.exists_step S).choose

theorem matrix_eq (S : Proposal) (a : Node) : (a.step S).M = choose S a.G a.valid :=
  (a.exists_step S).choose_spec.1

def reduced (S : Proposal) (a : Node) : Mat a.rank := (a.step S).act a.R

theorem reduced_pos (S : Proposal) (a : Node) : Positive (a.reduced S) :=
  (a.exists_step S).choose_spec.2

theorem reduced_gram (S : Proposal) (a : Node) :
    castMatrix (change a.G (choose S a.G a.valid)) = (a.reduced S)ᵀ * a.reduced S := by
  rw [← a.matrix_eq S]
  exact GramMatrix.gram_act a.gram (a.step S)

theorem shortest_bound (S : Proposal) (a : Node) :
    Enumeration.SegmentBound (lengths (a.reduced S)) :=
  (RationalSegment.check_iff _ (lengths_pos (a.reduced_pos S))
    (GramData.squares_eq _ (a.reduced_pos S) (a.reduced_gram S))).mp
      (accepts_iff.mp (choose_spec S a.G a.valid)).2

theorem cut_eq (S : Proposal) (a : Node) :
    RationalSegment.cut (squares (change a.G (choose S a.G a.valid))) =
      (Canonical.cut (lengths (a.reduced S))).1.length :=
  RationalSegment.cut_eq _ (lengths_pos (a.reduced_pos S))
    (GramData.squares_eq _ (a.reduced_pos S) (a.reduced_gram S))

def child (S : Proposal) (a : Node) (hk : k ≤ a.rank) : Node where
  rank := k
  G := GramData.dualPrefix (change a.G (choose S a.G a.valid)) k
  R := dualR (block (a.reduced S) hk)
  pos := dualR_positive (block_pos (a.reduced_pos S) hk)
  gram := block_gram (a.reduced_pos S) (a.reduced_gram S) hk

def next (S : Proposal) (a : Node) (k : ℕ) : Node :=
  if hk : k ≤ a.rank then a.child S hk else a

theorem next_eq (S : Proposal) (a : Node) (hk : k ≤ a.rank) :
    a.next S k = a.child S hk := by rw [next, dif_pos hk]

theorem block_lengths {R : Mat n} {p : List ℝ}
    (hp : p <+: lengths R) (hle : p.length ≤ n) : lengths (block R hle) = p := by
  obtain ⟨s, hs⟩ := hp
  have hn : n = p.length + s.length := by rw [← lengths_length R, ← hs, List.length_append]
  subst n
  exact List.append_inj_left ((lengths_split R).symm.trans hs.symm) (lengths_length _)

theorem next_input (S : Proposal) (a : Node) {p : List ℝ} (hp : p <+: lengths (a.reduced S)) :
    lengths (a.next S p.length).R = Enumeration.dual p := by
  have hle := hp.length_le.trans_eq (lengths_length _)
  rw [a.next_eq S hle]
  exact (dualR_lengths (block_pos (a.reduced_pos S) hle)).trans
    (congrArg Enumeration.dual (block_lengths hp hle))

end Node

/-- Each accepted Gram step satisfies the exact interface of the tree estimate. -/
def reduction (S : Proposal) : Enumeration.Reduction Node where
  input a := lengths a.R
  hkz a := lengths (a.reduced S)
  next := Node.next S
  pos a := lengths_pos (a.reduced_pos S)
  rank a := (lengths_length _).trans (lengths_length _).symm
  volume a := by
    rw [lengths_prod (a.reduced_pos S), lengths_prod a.pos,
      ← abs_of_pos (a.reduced_pos S).det_pos, ← abs_of_pos a.pos.det_pos]
    exact ((a.step S).transforms a.R).abs_det
  segment a := a.shortest_bound S
  next_input a _ hp := a.next_input S hp

/-- Recover the change of columns when returning from a reversed dual
prefix. Extending the change leaves the suffix lengths untouched. -/
theorem lift_child {R : Mat n} (hr : Positive R) {p s w : List ℝ}
    (he : lengths R = p ++ s) (hk : p.length ≤ n)
    (X : Witness (dualR (Node.block R hk)) w) :
    ∃ W : Witness R (Enumeration.dual w ++ s),
      W.change.M = onPrefix n (reverseDual X.change.M) := by
  have hn : n = p.length + s.length := by rw [← lengths_length R, he, List.length_append]
  subst n
  change Witness (dualR (front p.length s.length R)) w at X
  have hs := List.append_inj_right ((lengths_split R).symm.trans he) (lengths_length _)
  refine ⟨(X.fromDual hr.front_pos).extendTo hr hs, ?_⟩
  rw [GramMatrix.onPrefix_eq, GramMatrix.reverseDual_eq]
  rfl

def Certified (S : Proposal) (a : Node) (x : Output a.rank) : Prop :=
  ∃ steps u v, Run (reduction S) a steps u v ∧ u.length = x.k ∧
    ∃ W : Witness a.R (u ++ v), W.change.M = x.M

theorem certified_empty (S : Proposal) (a : Node) (hz : a.rank = 0) :
    Certified S a (identity a.rank) := by
  have he : lengths a.R = [] := List.length_eq_zero_iff.mp ((lengths_length _).trans hz)
  have ha := Canonical.Change.identity_act a.R
  exact ⟨0, [], [], .done he, rfl, ⟨Change.identity _, ha.symm ▸ a.pos, by rw [ha, he]; rfl⟩, rfl⟩

theorem certified_step (S : Proposal) (a : Node) {p s : List ℝ}
    (hz : a.rank ≠ 0) (he : lengths (a.reduced S) = p ++ s)
    (hp : Earliest (lengths (a.reduced S)) p) (hk : p.length ≤ a.rank)
    {x : Output p.length} (h : Certified S (a.child S hk) x) :
    Certified S a (combine (choose S a.G a.valid) x) := by
  obtain ⟨steps, u, v, run, hu, X, hM⟩ := h
  have hdim : (u ++ v).length = p.length := run.rank_volume.1.trans (lengths_length _)
  have hz' : (reduction S).input a ≠ [] := fun e =>
    hz ((lengths_length a.R).symm.trans (List.length_eq_zero_iff.mpr e))
  refine ⟨steps+1, Enumeration.dual v, Enumeration.dual u ++ s, ?_, ?_, ?_⟩
  · refine .step hz' he hp ?_
    change Run (reduction S) (a.next S p.length) steps u v
    rw [a.next_eq S hk]
    exact run
  · simp only [combine, Enumeration.dual, List.length_reverse, List.length_map]
    rw [List.length_append] at hdim
    omega
  · rw [← List.append_assoc, ← Enumeration.dual_append]
    obtain ⟨W, hw⟩ := lift_child (a.reduced_pos S) he hk X
    refine ⟨W.after (a.step S), ?_⟩
    simp only [combine, FastMatrix.tabulate_eq]
    change (a.step S).M * W.change.M =
      choose S a.G a.valid * onPrefix a.rank (reverseDual x.M)
    rw [a.matrix_eq S, hw, hM]

/-- The fuel and invalid-prefix fallbacks cannot truncate a live call. -/
theorem certified (S : Proposal) (fuel : ℕ) (a : Node)
    (hb : Enumeration.budget (lengths a.R) ≤ fuel) :
    Certified S a (split S fuel a.G a.valid) := by
  induction fuel generalizing a with
  | zero =>
    have hz : a.rank = 0 := by
      unfold Enumeration.budget at hb
      rw [lengths_length] at hb
      omega
    rw [split]
    exact certified_empty S a hz
  | succ f ih =>
    rw [split]
    by_cases hz : a.rank = 0
    · rw [if_pos hz]
      exact certified_empty S a hz
    rw [if_neg hz]
    let p := (Canonical.cut (lengths (a.reduced S))).1
    let s := (Canonical.cut (lengths (a.reduced S))).2
    have he : lengths (a.reduced S) = p ++ s := (Canonical.cut_spec (lengths_pos (a.reduced_pos S))).1
    have hp : Earliest (lengths (a.reduced S)) p := (Canonical.cut_spec (lengths_pos (a.reduced_pos S))).2
    have hk : p.length ≤ a.rank := hp.isPrefix.length_le.trans_eq (lengths_length _)
    have hz' : (reduction S).input a ≠ [] := fun e =>
      hz ((lengths_length a.R).symm.trans (List.length_eq_zero_iff.mpr e))
    have hdecr := (reduction S).decrease hz' hp
    change Enumeration.budget (lengths (a.next S p.length).R) < Enumeration.budget (lengths a.R)
      at hdecr
    rw [a.next_eq S hk] at hdecr
    have hx := ih (a.child S hk) (Nat.le_of_lt_succ (hdecr.trans_le hb))
    have hc : RationalSegment.cut (squares (change a.G (choose S a.G a.valid))) = p.length :=
      a.cut_eq S
    dsimp only
    rw [dif_pos (hc.le.trans hk)]
    have aux (j : ℕ) (hj : j ≤ a.rank) (e : j = p.length) :
        Certified S a (combine (choose S a.G a.valid)
          (split S f (GramData.dualPrefix (change a.G (choose S a.G a.valid)) j)
            ((reduced_valid S a.G a.valid).child hj))) := by
      subst j
      exact certified_step S a hz he hp hk hx
    exact aux _ (hc.le.trans hk) hc

theorem certified_full (S : Proposal) (a : Node) :
    Certified S a (split S (a.rank+1) a.G a.valid) := by
  apply certified
  rw [Enumeration.budget, lengths_length]
  split <;> omega

/-- Start with a rational Gram and an arbitrary nonsingular, possibly
untriangular representative. Only a rotation is needed on entry. -/
theorem represents (S : Proposal) {F : Mat n} (hf : F.det ≠ 0)
    {G : QMat n} (hg : castMatrix G = Fᵀ * F) (hv : Valid G) :
    let x := split S (n+1) G hv
    ∃ (a : Node) (steps : ℕ) (u v : List ℝ), Run (reduction S) a steps u v ∧
      u.length = x.k ∧ ∃ W : Witness F (u ++ v), W.change.M = x.M := by
  obtain ⟨U, hu, htri⟩ := triangularize hf
  let T : Change n := ⟨1, U, isUnit_one, hu⟩
  have hT : T.act F = U * F := by simp [T, Canonical.Change.act, castMat_one]
  have hp : Positive (T.act F) := hT.symm ▸ htri
  have he : castMatrix G = (T.act F)ᵀ * T.act F := by
    rw [hT, hg, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul]
  let a : Node := ⟨n, G, T.act F, hp, he⟩
  obtain ⟨j, u, v, r, hx, W, hW⟩ := certified_full S a
  refine ⟨a, j, u, v, r, hx, W.after T, ?_⟩
  change 1 * W.change.M = _
  rw [Matrix.one_mul]
  exact hW

end
end DLog.GramLoop
