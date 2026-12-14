import BlackDefs
import Mathlib.FieldTheory.Finite.Trace

/-!
# Binary trace probes using shared powers

The coordinates in a trace-dual basis take values in the binary prime
field. Each coordinate is determined by a single zero test on a linear
combination of the same list of successive squares.
-/

namespace BlackDLP

private theorem bit_eq_of_zero_iff :
    ∀ u v : ZMod 2, (u = 0 ↔ v = 0) → u = v := by decide

/-- With the powers `x, x², …, x^(2^(d-1))` in hand, fixed coefficients
suffice to distinguish all targets by `d` zero tests. -/
theorem exists_probes {K : Type} [Field K] [Fintype K] [CharP K 2] {d : ℕ}
    (hcard : Fintype.card K = 2 ^ d) :
    ∃ a : Fin d → Fin d → K, Function.Injective
      (fun x : K => fun i : Fin d => (∑ j : Fin d, a i j * x ^ (2 ^ j.val)) = 0) := by
  let _ := ZMod.algebra K 2
  have hdim : Module.finrank (ZMod 2) K = d := by
    apply Nat.pow_right_injective (a := 2) (by decide)
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [ZMod.card] at h
    exact h.symm.trans hcard
  let b := Module.finBasisOfFinrankEq (ZMod 2) K hdim
  have hcoord (x : K) (i : Fin d) :
      algebraMap (ZMod 2) K (b.traceDual.repr x i) =
        ∑ j : Fin d, (b i) ^ (2 ^ j.val) * x ^ (2 ^ j.val) := by
    rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm x (b i),
      FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod, hdim, Finset.sum_range]
    simp only [mul_pow]
  refine ⟨fun i j => (b i) ^ (2 ^ j.val), ?_⟩
  intro x y hxy
  apply b.traceDual.repr.injective
  apply Finsupp.ext
  intro i
  have hi := congrFun hxy i
  simp only [← hcoord, map_eq_zero] at hi
  exact bit_eq_of_zero_iff _ _ (Iff.of_eq hi)

end BlackDLP
