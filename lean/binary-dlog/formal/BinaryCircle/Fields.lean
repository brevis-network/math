import BinaryCircle.Engine

/-!
# Field presentation for the concrete circle algorithm

The ambient field is indexed by its binary basis, not by an enumeration
of its elements. The two smaller fields carry enumerations. A trace-dual
coordinate system can be constructed from a binary spanning list.
-/

namespace BinaryCircle

open BinaryTwo.Parameters (q)
open BinaryHecke.BinaryRoots (Coordinates)

/-- The operations, embeddings and label maps that a field presentation
provides. There is no curve, matrix, or logarithm table in these data. -/
structure Fields (n : ℕ) (G : Type*) [Field G] where
  base : Type
  quadratic : Type
  ambient : Type
  [bField : Field base]
  [jField : Field quadratic]
  [kField : Field ambient]
  [bChar : CharP base 2]
  [jChar : CharP quadratic 2]
  [kChar : CharP ambient 2]
  [bFinite : Fintype base]
  [jFinite : Fintype quadratic]
  [bDecide : DecidableEq base]
  [jDecide : DecidableEq quadratic]
  [kDecide : DecidableEq ambient]
  [baseQuadratic : Algebra base quadratic]
  [quadraticAmbient : Algebra quadratic ambient]
  [baseAmbient : Algebra base ambient]
  [tower : IsScalarTower base quadratic ambient]
  enc : base ≃ Fin (q (2*n))
  labels : quadratic ≃ Fin ((q (2*n))^2)
  inject : G →+* ambient
  card : Nat.card ambient = (q (2*n))^(2*n)
  basis : Coordinates ambient ((q (2*n)).log2*(2*n))

attribute [instance] Fields.bField Fields.jField Fields.kField Fields.bChar Fields.jChar
  Fields.kChar Fields.bFinite Fields.jFinite Fields.bDecide Fields.jDecide
  Fields.kDecide Fields.baseQuadratic Fields.quadraticAmbient Fields.baseAmbient Fields.tower

end BinaryCircle
