import BinaryCircle.Rabin
import BinaryCircle.VectorField

/-!
# Certified coefficient lists for finite extensions

A modulus supplies exactly the instances needed by VectorField. The
field operations read the coefficient list. All correctness properties
are proof fields and are erased.
-/

namespace BinaryCircle.Rabin

open BinaryTwo.Synthetic Polynomial

structure Modulus (K : Type*) [Field K] (d : ℕ) where
  cs : List K
  monic : (poly cs).Monic
  irreducible : Irreducible (poly cs)
  degree : (poly cs).natDegree = d
  length : cs.length = d+1

namespace Modulus

variable {K : Type*} [Field K] {d : ℕ} (M : Modulus K d)

instance : Fact (poly M.cs).Monic := ⟨M.monic⟩
instance : Fact (Irreducible (poly M.cs)) := ⟨M.irreducible⟩
instance : Fact ((poly M.cs).natDegree=d) := ⟨M.degree⟩

abbrev Extension := VectorField.E M.cs d

theorem card [Fintype K] : Fintype.card M.Extension = Fintype.card K ^ d :=
  VectorField.card M.cs d

include M in
theorem pos : 0 < d := M.irreducible.natDegree_pos.trans_eq M.degree

variable [DecidableEq K] [Fintype K]

def gen : M.Extension := VectorField.gen M.cs d

theorem root : aeval M.gen (poly M.cs) = 0 := VectorField.aeval_gen M.cs d

theorem power_basis (x : M.Extension) :
    aeval M.gen (poly (List.ofFn x.coeffs)) = x := VectorField.aeval_coeffs x

end Modulus

end BinaryCircle.Rabin
