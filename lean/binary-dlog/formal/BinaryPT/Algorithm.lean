import BinaryPT.CurveJoin
import BinaryPT.SmallBranches
import BinaryPT.SampleLayout

/-!
# One bounded tree program for the binary discrete logarithm

The existential program is fixed before the degree, modulus and input
elements. The output is the public report encoding, including rejection
of malformed polynomial presentations and the two alternatives for
valid inputs.
-/

namespace BinaryPT.Algorithm

open CurveBranch
open BinaryPT.Task (Large largeWord large_params)
open BinaryCircle.BinaryInput (WellFormed check)
open BinaryTwo.Synthetic (poly)
open BinaryHermite (Report)

theorem queries {B : ∀ i, Bundle i} (h : tables B) :
    PF largeWord (observation B) :=
  h.samples (fun i => (B i).hc) Task.Large.square large_params.remaining large_params.a

theorem large : P largeWord (fun i => i.val.answer) := by
  obtain ⟨B,h⟩ := curve_data
  exact answer B (report_of_queries h (queries h))

/-- A common bound on intermediate tree widths and loop counts. -/
theorem uniform : Uniform := uniform_of_large large

/-- On arbitrary input lists, cost is polynomial in the actual input
length including the binary width of the degree. -/
theorem machine :
    ∃ p : Prog, ∃ k : ℕ, ∀ (n : ℕ) (cs xs ys : Bits),
      let result := p.eval (input n cs xs ys)
      result.out = output (BinarySecant.run n cs xs ys) ∧
      result.cost ≤ (inputLength n cs xs ys + 2)^k ∧
      (result.out = Tree.num 0 ↔ ¬WellFormed n cs xs ys) :=
  Uniform.machine uniform

/-- On legal presentations the program reports the exact order of the
base and either the least nonnegative exponent or a checkable proof of
nonmembership. Here cost is bounded in terms of the field degree. -/
theorem logarithm :
    ∃ p : Prog, ∃ k : ℕ, ∀ (n : ℕ) (cs xs ys : Bits),
      WellFormed n cs xs ys →
      let g := AdjoinRoot.mk (poly cs) (poly xs)
      let t := AdjoinRoot.mk (poly cs) (poly ys)
      let result := p.eval (input n cs xs ys)
      result.cost ≤ (n+2)^k ∧
      ∃ r : Report, result.out = output (some r) ∧
        check n cs xs ys r = true ∧ r.period = orderOf g ∧
        (match r.answer with
         | some j => g^j = t ∧ ∀ l : ℕ, g^l = t → j ≤ l
         | none => (¬∃ j : ℕ, g^j = t) ∧ g^r.period=1 ∧ t^r.period ≠ 1) :=
  Uniform.logarithm uniform

end BinaryPT.Algorithm
