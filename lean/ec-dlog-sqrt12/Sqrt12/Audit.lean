import Sqrt12.Theorem12

/-!
# Final Axiom & Signature Audit for Theorem 1.2

Verifies the exact Lean 4 types and axiom dependencies of all three top-level
Theorem 1.2 results (`OrderAndSearchAt`, `SearchAt`, and `AllFieldsAt`).
Expected axioms: only Lean's standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

#check (Sqrt12.Theorem12.theorem_1_2_order_and_search :
  ECSolve.Specification.OrderAndSearchAt (Real.sqrt 12))

#check (Sqrt12.Theorem12.theorem_1_2_search :
  ECSolve.Specification.SearchAt (Real.sqrt 12))

universe u

#check (Sqrt12.Theorem12.theorem_1_2_all_fields.{u} :
  ECSolve.Specification.AllFieldsAt.{u} (Real.sqrt 12))

#print axioms Sqrt12.Theorem12.theorem_1_2_order_and_search
#print axioms Sqrt12.Theorem12.theorem_1_2_search
#print axioms Sqrt12.Theorem12.theorem_1_2_all_fields
