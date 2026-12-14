import BinaryPT.BitMultiply

/-! Signed arithmetic, now proved using only the four elementary operations. -/
namespace BinaryPT.BP

variable {I : Type} {B X : I → Tree} {a b : I → ℕ} {x y : I → ℤ}

theorem inatAbs (hx : BP B X x) : BP B X (fun i => (x i).natAbs) := hx.raw.right

theorem isNeg (hx : BP B X x) : BP B X (fun i => decide (x i < 0)) := hx.raw.left

theorem icast (ha : BP B X a) : BP B X (fun i => (a i : ℤ)) := by
  apply ((BP.const ha.base false).pair ha).of_encode
  intro i
  simp [show ¬(a i : ℤ) < 0 by omega]

/-- Signed difference of natural numbers. -/
theorem idiff (ha : BP B X a) (hb : BP B X b) : BP B X (fun i => (a i : ℤ) - b i) := by
  apply ((ha.nlt hb).pair ((ha.nsub hb).nadd (hb.nsub ha))).of_encode
  intro i
  have hs : decide (a i < b i) = decide ((a i : ℤ) - b i < 0) :=
    decide_eq_decide.mpr (by omega)
  have hv : a i - b i + (b i - a i) = ((a i : ℤ) - b i).natAbs := by omega
  rw [encode_prod, encode_bool, encode_nat, encode_int, hs, hv]

theorem itoNat (hx : BP B X x) : BP B X (fun i => (x i).toNat) := by
  apply (hx.isNeg.ite (BP.const hx.base (0 : ℕ)) hx.inatAbs).congr
  intro i
  split <;> omega

theorem inegToNat (hx : BP B X x) : BP B X (fun i => (-x i).toNat) := by
  apply (hx.isNeg.ite hx.inatAbs (BP.const hx.base (0 : ℕ))).congr
  intro i
  split <;> omega

theorem ineg (hx : BP B X x) : BP B X (fun i => -x i) :=
  (hx.inegToNat.idiff hx.itoNat).congr fun _ => by omega

theorem iadd (hx : BP B X x) (hy : BP B X y) : BP B X (fun i => x i + y i) :=
  ((hx.itoNat.nadd hy.itoNat).idiff (hx.inegToNat.nadd hy.inegToNat)).congr
    fun _ => by omega

theorem isub (hx : BP B X x) (hy : BP B X y) : BP B X (fun i => x i - y i) :=
  (hx.iadd hy.ineg).congr fun _ => (sub_eq_add_neg _ _).symm

private theorem mul_parts (x y : ℤ) :
    ((x.toNat * y.toNat + (-x).toNat * (-y).toNat : ℕ) : ℤ) -
      ((x.toNat * (-y).toNat + (-x).toNat * y.toNat : ℕ) : ℤ) = x * y := by
  simp only [Int.natCast_add, Int.natCast_mul]
  calc
    _ = (↑x.toNat - ↑(-x).toNat : ℤ) * (↑y.toNat - ↑(-y).toNat : ℤ) := by
      rw [sub_mul, mul_sub, mul_sub]
      omega
    _ = _ := by rw [Int.toNat_sub_toNat_neg, Int.toNat_sub_toNat_neg]

theorem imul (hx : BP B X x) (hy : BP B X y) : BP B X (fun i => x i * y i) := by
  have hp := (hx.itoNat.nmul hy.itoNat).nadd (hx.inegToNat.nmul hy.inegToNat)
  have hn := (hx.itoNat.nmul hy.inegToNat).nadd (hx.inegToNat.nmul hy.itoNat)
  exact (hp.idiff hn).congr fun _ => mul_parts _ _

end BinaryPT.BP
