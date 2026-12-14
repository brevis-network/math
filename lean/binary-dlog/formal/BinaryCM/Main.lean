import BinaryCM.Realize

/-!
# Unconditional input-output theorem for the binary algorithm

The solver is BinarySecant.run. Its inputs are little-endian coefficient
lists. The analytic and geometric existence proofs occur only in the
justification of the computation. No bit-time assertion is made here.
-/

namespace BinaryCM

open BinaryCircle BinaryHermite
open BinaryCircle.BinaryInput (Bits WellFormed)
open BinaryTwo.Synthetic (poly)

variable {n : ℕ} {cs xs ys : Bits}

/-- The outer option detects precisely invalid input. -/
theorem run_domain :
    (BinarySecant.run n cs xs ys).isSome = true ↔ WellFormed n cs xs ys := by
  rw [BinarySecant.run_iff, and_iff_left (ready n)]

/-- A report exists on every valid input. Neither a curve nor a choice
of multiplicative generator nor a relation matrix is an input. -/
theorem run_correct (hw : WellFormed n cs xs ys) :
    ∃ r, BinarySecant.run n cs xs ys = some r ∧ BinaryInput.check n cs xs ys r = true ∧
      ∃ M : BinaryInput.Modulus n, cs = M.cs ∧
        Report.Valid (BinaryInput.residue M xs) (BinaryInput.residue M ys) r :=
  BinarySecant.run_complete (ready n) hw

/-- The statement in the polynomial quotient, with the hypotheses and
both possible answers expanded. The returned period is the exact order. -/
theorem discrete_logarithm
    (hlen : cs.length = n+1) (hmon : (poly cs).Monic)
    (hdeg : (poly cs).natDegree = n) (hirr : Irreducible (poly cs))
    (hx : xs.length = n) (gx : 1 ∈ xs) (hy : ys.length = n) (gy : 1 ∈ ys) :
    let g := AdjoinRoot.mk (poly cs) (poly xs)
    let h := AdjoinRoot.mk (poly cs) (poly ys)
    ∃ r : Report, BinarySecant.run n cs xs ys = some r ∧
      BinaryInput.check n cs xs ys r = true ∧ r.period = orderOf g ∧
      (match r.answer with
       | some x => g^x = h ∧ ∀ y : ℕ, g^y = h → x ≤ y
       | none => (¬ ∃ x : ℕ, g^x = h) ∧ g^r.period = 1 ∧ h^r.period ≠ 1) := by
  obtain ⟨r,hr,hcheck,M,rfl,hvalid⟩ := run_correct
    ⟨hlen,hmon,hdeg,hirr,hx,gx,hy,gy⟩
  refine ⟨r,hr,hcheck,hvalid.order,?_⟩
  have ht := hvalid.correct
  cases he : r.answer with
  | none =>
    rw [he] at ht
    exact ⟨ht, hvalid.negative he⟩
  | some x =>
    rw [he] at ht
    exact ht

end BinaryCM

