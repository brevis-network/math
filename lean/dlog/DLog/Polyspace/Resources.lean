import DLog.Polyspace.DiscreteLog
import DLog.Polyspace.LeafWork

/-!
# Explicit local charges and sizes for the polynomial-space schedule

These results specialize the traversal and storage inequalities to the
actual tasks of the extension-field search. The instrumented transform
performs the same integer-pair sum as the solver. The bounds apply to
each individual request and every subset in the partial sum. They do
not count machine allocations. See also FaceHeight for the input-size
bound on modular precision.
-/

namespace DLog.Resources

open Finset PrefixBlocks ContinuousCost
open FiniteTransform (sideLengths prec Points leaf)
open StreamTransform (termWith)
open scoped Classical

variable {p m n d r : ℕ}

/-- The measured traversal returns the integer-pair sum and exactly
the assigned charge, including reductions and all internal nodes. -/
theorem instrumented (hn : 2 ≤ n) (A : ℕ) (hd : d = digits n)
    (T : Task d) (hb : T.b = bits n r) :
    LeafWork.taskMeasured A T (termWith T) = (StreamTransform.total T, taskBudget A hd r T) :=
  LeafWork.taskMeasured_eq hn A hd r T hb (termWith T)

theorem precision_bound (hn : 2 ≤ n) (hr : r ≤ limit n)
    (hd : d = digits n) (T : Task d) (hb : T.b = bits n r) :
    prec T ≤ 80 * n := by
  subst d
  unfold prec
  rw [hb]
  exact ContinuousCost.precision_le hn hr

/-- One formal leaf uses a dummy unit variable for each coarse axis.
Its padded moment vector fits the same uniform bound for every group. -/
theorem leaf_shape (hn : 2 ≤ n) (hr : r ≤ limit n) (hd : d = digits n)
    (T : Task d) (hb : T.b = bits n r) (hl : ∀ i, 0 < sideLengths T i) (i : Points T hl) :
    let l := leaf T hl i
    l.dim ≤ 4*n ∧ l.degree + l.dim + 1 ≤ 2^27*n := by
  have h := precision_bound hn hr hd T hb
  have hd' : d ≤ n := hd.le.trans (Cost.dimension_bounds hn 3).2
  change (d+d)+(d+d) ≤ 4*n ∧ 2^20 * prec T + ((d+d)+(d+d)) + 1 ≤ 2^27*n
  omega

/-- No assumption on cancellation or summation order is needed for
the two signed dyadic numerators. -/
theorem partial_sums (hn : 2 ≤ n) (hr : r ≤ limit n) (hd : d = digits n)
    (T : Task d) (hT : T.Valid) (hb : T.b = bits n r)
    (hl : ∀ i, 0 < sideLengths T i) (s : Finset (Points T hl)) :
    let v := IntegralError.total (prec T) s (leaf T hl)
    |v.1| ≤ (2 : ℤ)^(11680*n+1) ∧ |v.2| ≤ (2 : ℤ)^(11680*n+1) := by
  have h := precision_bound hn hr hd T hb
  have hp : (2 : ℤ)^(146*prec T+1) ≤ 2^(11680*n+1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hx,hy⟩ := FiniteTransform.accumulator hT hl s
  exact ⟨hx.trans hp,hy.trans hp⟩

section Field

variable [Fact p.Prime] (R : FieldInput p m)
local notation "size" => FieldInput.bits p m

/-- Cap on the indices used to regenerate the primes, including the
sentinel one position past the last prime. -/
theorem cursor_bits (hn : 32 ≤ size) :
    R.input.stock.cap + 1 ≤ 2^(14*size+1) := by
  have hq : p^m ≤ 2^size := Nat.le_pow_clog (by decide) _
  have hcap := R.input.searchLimit_quota_le hn hq R.digit_bounds.2 R.radix_le R.growth
  have hb := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (R.input.paperCap_bits R.digit_bounds.2 R.radix_le))
  change R.input.searchLimit R.input.quota + 1 ≤ _
  rw [pow_succ]
  have hp : 0 < 2^(14*size) := by positivity
  have hc := hcap.trans hb
  omega

omit [Fact p.Prime] in
theorem field_bits : p^m ≤ 2^(14*size+1) :=
  (Nat.le_pow_clog (by decide : 1 < 2) (p^m)).trans
    (Nat.pow_le_pow_right (by decide) (by unfold FieldInput.bits; omega))

/-- For any scalar residues and any prefix of the outer CRT pass,
including the actual scalar output, the unsigned correction is small. -/
theorem crt (hn : 32 ≤ size) (j : ℕ) (w : (r : ℕ) → ZMod r)
    {k : ℕ} (hk : k ≤ BlockStream.total (R.input.shift R.input.selected)) :
    let z := BlockStream.outer (R.input.shift R.input.selected) R.input.stock.cap j w k
    z.1 ≤ 2^(14*size+1) ∧ z.2.trunc ∈ Set.Icc (0 : ℤ) (2^(28*size+6)) ∧
    z.2.weighted.val < 2^(14*size+1) ∧ z.2.modulus.val < 2^(14*size+1) := by
  rw [show 28*size+6 = 4+2*(14*size+1) by omega]
  exact BlockStream.outer_bits R.input.stock (cursor_bits R hn) field_bits j w hk

/-- All actual positive-frequency tasks obey the hypotheses of the
counter and the local numerical bounds. -/
theorem requests (hn : 32 ≤ size) {u r : ℕ} (hu : u < p^m)
    (hr : r ∈ R.input.prepared.primes)
    {k : Fin R.input.d × Fin R.input.d}
    (hk : k ∈ (R.input.shift R.input.selected).indices u) (t A : ℕ) :
    let T := R.input.prepared.task u r k t
    T.Valid ∧ prec T ≤ 80*size ∧ r ≤ limit size ∧
    LeafWork.taskMeasured A T (termWith T) =
      (StreamTransform.total T, taskBudget (n := size) A rfl r T) := by
  intro T
  have ht : T.Valid := R.input.prepared.task_valid R.fits hu hr hk t
  have hc := R.prime_limit hn r hr
  have h₂ : 2 ≤ size := by omega
  have hb : T.b = bits size r := rfl
  exact ⟨ht, precision_bound h₂ hc rfl T hb, hc, instrumented h₂ A rfl T hb⟩

end Field

end DLog.Resources
