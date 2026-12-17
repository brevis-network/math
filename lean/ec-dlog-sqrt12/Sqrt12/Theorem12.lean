import Sqrt12.OuterMachine

/-!
# Theorem 1.2: Deterministic `L_{1/2}(\sqrt{12})` Elliptic-Curve Order & Discrete Logarithm

Unconditional end-to-end Turing machine theorem establishing:
- `theorem_1_2_order_and_search : ECSolve.Specification.OrderAndSearchAt (Real.sqrt 12)`
- `theorem_1_2_search : ECSolve.Specification.SearchAt (Real.sqrt 12)`
- `theorem_1_2_all_fields.{u} : ECSolve.Specification.AllFieldsAt.{u} (Real.sqrt 12)`

using the single fixed two-zone single-tape Turing machine systems
`Sqrt12.OuterMachine.outerSystemPair` and `Sqrt12.OuterMachine.outerSystemLog`
lowered to Mathlib `TM0` via `Sqrt12.TwoZoneTape.twoZone_orderAndSearchAt_sqrt12` and
`Sqrt12.TwoZoneTape.twoZone_searchAt_sqrt12`.
-/

namespace Sqrt12.Theorem12

open Sqrt12.OuterMachine Sqrt12.TwoZoneTape

/-- **Theorem 1.2 (Order and Discrete Logarithm):**
There is a single fixed deterministic Turing machine (`TM0`) that unconditionally computes
both the exact order `r = addOrderOf D.P` and the least nonnegative discrete logarithm
`z : Option ℕ` for every finite field presentation, smooth Weierstrass curve, and pair of
points `D : ECSolve.Primary.CurveInput` in deterministic time
`exp((√12 + o(1)) * √(log q * log log q))`. -/
theorem theorem_1_2_order_and_search :
    ECSolve.Specification.OrderAndSearchAt (Real.sqrt 12) := by
  obtain ⟨hG, hS, hN, hL, hS₀⟩ := outerSystemPair_bounds
  exact twoZone_orderAndSearchAt_sqrt12
    outerSystemPair G_pair S_pair N₀_pair L₀_pair S₀_pair
    outerSystemPair_runs_all hG hS hN hL hS₀

/-- **Theorem 1.2 (Discrete Logarithm Search):**
There is a single fixed deterministic Turing machine (`TM0`) that unconditionally solves
the elliptic-curve discrete logarithm problem over every `D : ECSolve.Primary.CurveInput`
in deterministic time `exp((√12 + o(1)) * √(log q * log log q))`. -/
theorem theorem_1_2_search :
    ECSolve.Specification.SearchAt (Real.sqrt 12) := by
  obtain ⟨hG, hS, hN, hL, hS₀⟩ := outerSystemLog_bounds
  exact twoZone_searchAt_sqrt12
    outerSystemLog G_log S_log N₀_pair L₀_pair S₀_pair
    outerSystemLog_runs_all hG hS hN hL hS₀

/-- **Theorem 1.2 (All Finite Fields in Universe `u`):**
The same fixed deterministic Turing machine solves order and discrete logarithm over
every finite field `K : Type u`, every smooth affine Weierstrass curve over `K`, and
every pair of points, with no curve, subgroup, or characteristic restrictions. -/
theorem theorem_1_2_all_fields.{u} :
    ECSolve.Specification.AllFieldsAt.{u} (Real.sqrt 12) :=
  ECSolve.Specification.OrderAndSearchAt.all_fields.{u} theorem_1_2_order_and_search

end Sqrt12.Theorem12
