import BinaryHecke.OddPairing
import BinaryHecke.OldNorm

/-!
# The odd pairing on an integral old system

This specialization applies when the two lifts belong to the given
integral lattice. For arbitrary rectangular rows the separate mixed
identities in `BinaryHecke.OddRows` avoid this restriction.
-/

noncomputable section

namespace BinaryHecke.Old.IntegralSystem

open BinaryHecke.Parameters BinaryHecke.Dihedral
open scoped BinaryHecke.Old.IntegralSystem

variable {n a s q N C p e : ℕ} [Fact p.Prime]
  {T : Type*} [CommRing T] [Algebra ℤ_[p] T]
  {g : Good n a s q N C} {he : 0 < e} {hd : p^e ∣ remaining n q C}
  (A : IntegralSystem g he hd T) {I : Type*} (sel : I → A.I)

/-- Pull back the weighted flag pairing. -/
def oddForm : LinearMap.BilinForm ℤ_[p] A.S :=
  (weighted A.P.w).compl₁₂ (A.ι.comp A.j) (A.ι.comp A.j)

/-- The chosen subfamily of generators acting on the old lattice. -/
def oddOp (i : I) : Module.End ℤ_[p] A.S :=
  Algebra.lsmul ℤ_[p] ℤ_[p] A.S (A.v (sel i))

theorem odd_hyp (hzero : ∀ i, A.values (sel i) = 0) (hhi : ¬p^(e+1) ∣ q^N-1)
    (hB : IsUnit (weighted A.P.b A.P.F A.P.F)) :
    OddPairing.Hyp A.oddForm (A.oddOp sel) A.h ((p:ℤ_[p])^e) := by
  refine ⟨fun i => A.adjoint (sel i), ?_, ?_, ?_, A.self_unit hhi hB⟩
  · intro i j x
    change A.v (sel i) • A.v (sel j) • x = A.v (sel j) • A.v (sel i) • x
    rw [← mul_smul, mul_comm, mul_smul]
  · intro i
    change A.v (sel i) • A.h = 0
    rw [A.old, hzero, zero_smul]
  · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] {c : ℤ_[p]}
  (D : Spherical.Table Γ (q:ℤ_[p]) c A.P.b A.P.F)
  (hΓ : Fintype.card Γ ≤ q^C) {z : Γ}
  (hz : D.η z = (PadicCharacter.lift g he hd).u^2 ∨
    (D.η z)⁻¹ = (PadicCharacter.lift g he hd).u^2)

include hΓ hz

theorem odd_hyp_of_table (hzero : ∀ i, A.values (sel i) = 0) (hhi : ¬p^(e+1) ∣ q^N-1) :
    OddPairing.Hyp A.oddForm (A.oddOp sel) A.h ((p:ℤ_[p])^e) :=
  A.odd_hyp sel hzero hhi (A.spherical_norm_unit D hΓ hz)

theorem odd_cross_of_table (hzero : ∀ i, A.values (sel i) = 0) (hhi : ¬p^(e+1) ∣ q^N-1)
    {x y : I → ZMod (p^e)}
    (hx : OddPairing.Lifted (A.oddOp sel) A.h ((p:ℤ_[p])^e) (PadicInt.toZModPow e) x)
    (hy : OddPairing.Lifted (A.oddOp sel) A.h ((p:ℤ_[p])^e) (PadicInt.toZModPow e) y) :
    OddPairing.Cross x y := by
  refine (A.odd_hyp_of_table sel D hΓ hz hzero hhi).cross_of_lifts (PadicInt.toZModPow e)
    ?_ hx hy
  rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]

end BinaryHecke.Old.IntegralSystem
