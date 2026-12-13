import DLog.GramTrace
import DLog.Executable

/-!
# Total rational reference program

The argument to `runWith` is an untrusted local proposal for a unimodular
change of basis. It sees a rational Gram matrix, and is checked before use.
No correctness hypothesis is imposed on this proposal. The reference
`solve` needs only the field inputs. It may use exhaustive matrix search.
Only the separate algorithm using efficient exact HKZ has the asserted bit
complexity. The program below is a correctness reference.
-/

namespace DLog.Program

open Matrix DLog.Triangular DLog.Segment
open DLog.Realization (ZMat)
open DLog.RationalGeometry (QMat castMatrix)
open DLog.GramLoop (Proposal Output Node)
open DLog.RationalFrameSum (Change ofFrame)

variable {n d k l p : ℕ}

/-- Change the type of the matrix and the coordinate order together. -/
def pack (r : Fin n ≃ Fin d ⊕ Fin d) (M : ZMat n) (k l : ℕ) (e : n = k+l) : Change d d := by
  subst n
  exact ⟨k, l, r, M⟩

def toChange (r : Fin n ≃ Fin d ⊕ Fin d) (x : Output n) : Change d d :=
  if _hk : x.k ≤ n then pack r x.M x.k (n-x.k) (by omega) else pack r 1 n 0 rfl

theorem toChange_eq (r : Fin n ≃ Fin d ⊕ Fin d) (M : ZMat n) (e : n = k+l) :
    toChange r ⟨k, M⟩ = pack r M k l e := by
  simp only [toChange, dif_pos (show k ≤ n by omega)]
  suffices ∀ (m : ℕ) (h : n = k+m), pack r M k m h = pack r M k l e from this _ _
  intro m h
  obtain rfl : l = m := by omega
  rfl

/-- From a real proof of the lengths to a frame with the actual integer
matrix. The proof data are erased in the program. -/
theorem frame_of_witness {A : Mat d} {W : Fin (d+d) → ℝ}
    (r : Fin n ≃ Fin d ⊕ Fin d) {S : Proposal} {a : Node} {steps : ℕ} {u v : List ℝ}
    (run : Enumeration.Run (GramLoop.reduction S) a steps u v)
    (X : Canonical.Witness ((WindowTheta.basis A W).submatrix r r) (u ++ v)) :
    ∃ H : Precision.Frame.{0} A W, toChange r ⟨u.length, X.change.M⟩ = ofFrame H := by
  have hn : n = u.length + v.length := by
    rw [← lengths_length (X.change.act _), X.diag, List.length_append]
  subst n
  have he := (lengths_split (n := u.length) (m := v.length) (X.change.act _)).symm.trans X.diag
  obtain ⟨hl, hr⟩ := List.append_inj he (lengths_length _)
  let H : Precision.Frame.{0} A W :=
    { k := u.length
      l := v.length
      order := r
      M := X.change.M
      unimodular := (isUnit_iff_isUnit_det _).mp X.change.unit
      U := X.change.U
      orthogonal := X.change.orth
      triangular := X.pos
      space := Node
      reduction := GramLoop.reduction S
      input := a
      steps := steps
      run := (congrArg₂ (Enumeration.Run (GramLoop.reduction S) a steps) hl hr).symm ▸ run }
  refine ⟨H, ?_⟩
  rw [toChange_eq (l := v.length) r _ rfl]
  rfl

theorem gram_valid (F : QMat n) (h : 0 < F.det) : GramMatrix.Valid (Fᵀ * F) := by
  have hf : (castMatrix F).det ≠ 0 := by
    rw [← RationalGeometry.cast_det]
    exact_mod_cast h.ne'
  exact ⟨castMatrix F, hf, RationalGeometry.cast_mul Fᵀ F⟩

/-- Build the rational block basis and execute the finite recursion. -/
def changes (S : Proposal) : Executable.Changes := fun d A W =>
  let r : Fin (d+d) ≃ Fin d ⊕ Fin d := finSumFinEquiv.symm
  let F := RationalProducts.orderedBasis A W r
  if hW : ∀ i, 0 < W i then
    toChange r (GramLoop.split S (d+d+1) (Fᵀ * F)
      (gram_valid F (RationalProducts.orderedBasis_det_pos A hW r)))
  else pack r 1 d d rfl

theorem valid (S : Proposal) : Executable.Valid (changes S) := by
  intro d A W hW
  let r : Fin (d+d) ≃ Fin d ⊕ Fin d := finSumFinEquiv.symm
  let F := RationalProducts.orderedBasis A W r
  let B := (WindowTheta.basis (A.map (Rat.cast : ℚ → ℝ)) (fun i => (W i : ℝ))).submatrix r r
  have he : castMatrix F = B := RationalProducts.cast_orderedBasis A W r
  have hf : 0 < F.det := RationalProducts.orderedBasis_det_pos A hW r
  have hb : B.det ≠ 0 := by
    rw [← he, ← RationalGeometry.cast_det]
    exact_mod_cast hf.ne'
  have hg : castMatrix (Fᵀ * F) = Bᵀ * B := by
    rw [RationalGeometry.cast_mul, RationalGeometry.cast_transpose, he]
  obtain ⟨a, j, u, v, run, hlen, X, hM⟩ := GramLoop.represents S hb hg (gram_valid F hf)
  obtain ⟨H, hH⟩ := frame_of_witness (A := A.map (Rat.cast : ℚ → ℝ))
    (W := fun i => (W i : ℝ)) r run X
  refine ⟨H, ?_⟩
  rw [hlen, hM] at hH
  simp only [changes, dif_pos hW]
  exact hH

def runWith (S : Proposal) (g h : (ZMod p)ˣ) : Option ℕ :=
  Executable.solve (changes S) g h

theorem runWith_correct [Fact p.Prime] (S : Proposal) (g h : (ZMod p)ˣ) :
    match runWith S g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  Executable.solve_correct (valid S) g h

theorem runWith_eq [Fact p.Prime] (S : Proposal) (g h : (ZMod p)ˣ) :
    runWith S g h = Solver.solve g h :=
  Executable.solve_eq_of_valid (valid S) g h

/-- Self-contained executable program with exhaustive fallback. -/
def solve (g h : (ZMod p)ˣ) : Option ℕ :=
  runWith GramLoop.trivial g h

theorem solve_correct [Fact p.Prime] (g h : (ZMod p)ˣ) :
    match solve g h with
    | none => h ∉ Subgroup.zpowers g
    | some i => IsLeast {j : ℕ | g ^ j = h} i :=
  runWith_correct GramLoop.trivial g h

theorem solve_eq [Fact p.Prime] (g h : (ZMod p)ˣ) :
    solve g h = Solver.solve g h :=
  runWith_eq GramLoop.trivial g h

end DLog.Program
