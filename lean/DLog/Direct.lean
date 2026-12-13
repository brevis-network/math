import DLog.ExactReduction

/-!
# A discrete logarithm program without any search for a reduction matrix

`Direct.solve` has no external parameters beyond the two units of a
prime field. Its computing path uses only finite rational and integer
operations, including the Kannan preparation and an exact shortest-vector
pass over its projected suffixes. `ExactReduction.no_fallback` permits
us to erase the exhaustive matrix search from the general checker.
-/

namespace DLog.Direct

open Matrix Filter
open DLog.GramMatrix (change Valid)
open DLog.GramLoop (readTable Output)
open DLog.ExactReduction (proposal)
open DLog.RationalGeometry (QMat)

variable {n p : ℕ}

/-- The alternating dual split. For valid Gram matrices the rank can
fail to decrease only at the first call. -/
def split : ℕ → {n : ℕ} → QMat n → Output n
  | 0, n, _ => GramLoop.identity n
  | fuel+1, n, G =>
    if n = 0 then GramLoop.identity n else
      let M := readTable (proposal n G)
      let E := change G M
      let k := RationalSegment.cut (GramData.squares E)
      GramLoop.combine M (split fuel (GramData.dualPrefix E k))

theorem cut_le (G : QMat n) (hg : Valid G) :
    RationalSegment.cut (GramData.squares (change G (readTable (proposal n G)))) ≤ n := by
  obtain ⟨F, hf, h⟩ := hg
  obtain ⟨T, he⟩ := ExactReduction.reduced_spec hf h
  rw [← he]
  have e := GramData.squares_eq _ T.pos (GramMatrix.gram_act h T.change)
  rw [RationalSegment.cut_eq _ (Segment.lengths_pos T.pos) e]
  exact (Canonical.cut_spec (Segment.lengths_pos T.pos)).2.isPrefix.length_le.trans_eq
    (Segment.lengths_length _)

/-- Every local step agrees with the general checked recursion. -/
theorem split_eq (fuel : ℕ) (G : QMat n) (hg : Valid G) :
    split fuel G = GramLoop.split proposal fuel G hg := by
  induction fuel generalizing n with
  | zero => rw [split, GramLoop.split]
  | succ fuel ih =>
    rw [split, GramLoop.split]
    by_cases hn : n = 0
    · rw [if_pos hn, if_pos hn]
    simp only [if_neg hn]
    have he := ExactReduction.no_fallback hg
    have hk := cut_le G hg
    rw [← he] at hk
    rw [← he, dif_pos hk]
    exact congrArg (GramLoop.combine _) (ih _ ((GramLoop.reduced_valid proposal G hg).child hk))

def changes : Executable.Changes := fun d A W =>
  let r : Fin (d+d) ≃ Fin d ⊕ Fin d := finSumFinEquiv.symm
  let F := RationalProducts.orderedBasis A W r
  if ∀ i, 0 < W i then Program.toChange r (split (d+d+1) (Fᵀ * F))
  else Program.pack r 1 d d rfl

theorem changes_eq : changes = Program.changes proposal := by
  funext d A W
  let r : Fin (d+d) ≃ Fin d ⊕ Fin d := finSumFinEquiv.symm
  let F := RationalProducts.orderedBasis A W r
  by_cases hW : ∀ i, 0 < W i
  · simp only [changes, Program.changes, if_pos hW, dif_pos hW]
    exact congrArg (Program.toChange r)
      (split_eq _ _ (Program.gram_valid F (RationalProducts.orderedBasis_det_pos A hW r)))
  · simp only [changes, Program.changes, if_neg hW, dif_neg hW]

theorem valid : Executable.Valid changes := by rw [changes_eq]; exact Program.valid _

/-- The fully specified executable mathematical reference. -/
def solve (g h : (ZMod p)ˣ) : Option ℕ := Executable.solve changes g h

theorem solve_correct [Fact p.Prime] (g h : (ZMod p)ˣ) :
    match solve g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  Executable.solve_correct valid g h

theorem solve_eq [Fact p.Prime] (g h : (ZMod p)ˣ) :
    solve g h = Solver.solve g h :=
  Executable.solve_eq_of_valid valid g h

/-- Charge for the same finite search. The reduction weight is the one
analyzed in the manuscript, not a bound on interpreter execution time. -/
def operations (g h : (ZMod p)ˣ) (a C : ℕ) : ℕ := ProgramWork.operations proposal g h a C

theorem main (a C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g h : (ZMod p)ˣ,
      ((match solve g h with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
        (operations g h a C : ℝ) ≤
        Real.exp ((2 * Real.sqrt 10 + ε) * Cost.naturalScale p)) := by
  filter_upwards [ProgramWork.all_proposals a C hε] with p hp
  intro hprime g h
  have : Fact p.Prime := ⟨hprime⟩
  exact ⟨solve_correct g h, (hp hprime g h proposal).2⟩

end DLog.Direct
