import BinaryPT.Basic
import BinaryPT.NatBounds

/-!
# Polynomial-time computation on binary naturals

For ordinary powers, the exponent must be polynomially bounded in value.
The other arithmetic operations only require bounds on input bit lengths.
-/

namespace BinaryPT

variable {I : Type} {X : I → Tree} {x y : I → ℕ}

/-- Every primitive preserves polynomial bit length. For exponentiation
we additionally bound the value of the second operand. -/
theorem Op.small_size (op : Op) (hx : Small X (fun i => (x i).size))
    (hy : Small X (fun i => (y i).size)) (hp : op = .pow → Small X y) :
    Small X (fun i => (op.act (x i) (y i)).size) := by
  have one := Small.const X 1
  cases op with
  | add => exact ((hx.max hy).add one).mono fun _ => size_add_le _ _
  | sub => exact hx.mono fun _ => size_sub_le _ _
  | mul => exact (hx.add hy).mono fun _ => size_mul_le _ _
  | div => exact hx.mono fun _ => size_div_le _ _
  | mod => exact hx.mono fun _ => size_mod_le _ _
  | pow => exact ((hx.mul (hp rfl)).add one).mono fun _ => size_pow_le _ _
  | size => exact hx.mono fun _ => size_size_le _
  | log2 => exact hx.mono fun _ => size_log2_le _
  | gcd => exact (hx.max hy).mono fun _ => size_gcd_le _ _
  | magA => exact (one.max hy).mono fun _ => size_gcdA_le _ _
  | magB => exact (one.max hx).mono fun _ => size_gcdB_le _ _
  | lt | le | bit | negA | negB => exact one.mono fun _ => size_toNat_le _

namespace P

theorem natOp (op : Op) (hx : P X x) (hy : P X y)
    (hp : op = .pow → Small X y := by intro h; cases h) :
    P X (fun i => op.act (x i) (y i)) :=
  nat_op op hx hy (op.small_size hx.bitSize hy.bitSize hp)

theorem nadd (hx : P X x) (hy : P X y) : P X (fun i => x i + y i) :=
  natOp .add hx hy

theorem nsub (hx : P X x) (hy : P X y) : P X (fun i => x i - y i) :=
  natOp .sub hx hy

theorem nmul (hx : P X x) (hy : P X y) : P X (fun i => x i * y i) :=
  natOp .mul hx hy

theorem ndiv (hx : P X x) (hy : P X y) : P X (fun i => x i / y i) :=
  natOp .div hx hy

theorem nmod (hx : P X x) (hy : P X y) : P X (fun i => x i % y i) :=
  natOp .mod hx hy

theorem npow (hx : P X x) (hy : P X y) (hs : Small X y) :
    P X (fun i => x i ^ y i) :=
  natOp .pow hx hy (fun _ => hs)

theorem npow_const (hx : P X x) (k : ℕ) : P X (fun i => x i ^ k) :=
  hx.npow (const X k) (Small.const X k)

/-- For bases at least two, the numerical restriction on the exponent
is necessary as well. Every realization must store the full result. -/
theorem npow_iff (hx : P X x) (hy : P X y) (hbase : ∀ i, 2 ≤ x i) :
    P X (fun i => x i ^ y i) ↔ Small X y := by
  refine ⟨fun hp => hp.bitSize.mono fun i => ?_, hx.npow hy⟩
  exact (Nat.lt_size.mpr (Nat.pow_le_pow_left (hbase i) (y i))).le

theorem nlt (hx : P X x) (hy : P X y) : P X (fun i => decide (x i < y i)) :=
  natOp .lt hx hy

theorem nle (hx : P X x) (hy : P X y) : P X (fun i => decide (x i ≤ y i)) :=
  natOp .le hx hy

theorem size (hx : P X x) : P X (fun i => (x i).size) :=
  natOp .size hx (const X 0)

theorem log2 (hx : P X x) : P X (fun i => (x i).log2) :=
  natOp .log2 hx (const X 0)

theorem small_log2 (hx : P X x) : Small X (fun i => (x i).log2) :=
  hx.bitSize.mono fun _ => log2_le_size _

theorem log_two (hx : P X x) : P X (fun i => Nat.log 2 (x i)) :=
  hx.log2.congr fun _ => Nat.log2_eq_log_two

theorem testBit (hx : P X x) (hy : P X y) : P X (fun i => (x i).testBit (y i)) :=
  natOp .bit hx hy

theorem gcd (hx : P X x) (hy : P X y) : P X (fun i => (x i).gcd (y i)) :=
  natOp .gcd hx hy

theorem gcdA (hx : P X x) (hy : P X y) : P X (fun i => (x i).gcdA (y i)) :=
  (natOp .negA hx hy).pair (natOp .magA hx hy)

theorem gcdB (hx : P X x) (hy : P X y) : P X (fun i => (x i).gcdB (y i)) :=
  (natOp .negB hx hy).pair (natOp .magB hx hy)

theorem lcm (hx : P X x) (hy : P X y) : P X (fun i => (x i).lcm (y i)) :=
  (hx.nmul hy).ndiv (hx.gcd hy)

theorem succ (hx : P X x) : P X (fun i => (x i).succ) :=
  hx.nadd (const X 1)

theorem pred (hx : P X x) : P X (fun i => (x i).pred) :=
  (hx.nsub (const X 1)).congr fun _ => Nat.pred_eq_sub_one.symm

theorem clog_two (hx : P X x) : P X (fun i => Nat.clog 2 (x i)) :=
  hx.pred.size.congr fun _ => (clog_two_eq_size_pred _).symm

theorem small_clog_two (hx : P X x) : Small X (fun i => Nat.clog 2 (x i)) :=
  hx.bitSize.mono fun _ => Nat.clog_le_of_le_pow (Nat.lt_size_self _).le

theorem nmin (hx : P X x) (hy : P X y) : P X (fun i => min (x i) (y i)) :=
  (hx.nsub (hx.nsub hy)).congr fun _ => by omega

theorem nmax (hx : P X x) (hy : P X y) : P X (fun i => max (x i) (y i)) :=
  ((hx.nsub hy).nadd hy).congr fun _ => by omega

theorem shiftLeft (hx : P X x) (hy : P X y) (hs : Small X y) :
    P X (fun i => x i <<< y i) :=
  (hx.nmul ((const X 2).npow hy hs)).congr fun _ => (Nat.shiftLeft_eq_mul_pow _ _).symm

/-- A shift beyond the most significant bit returns zero. Capping the
shift at the operand's width bounds the power constructed for division. -/
theorem shiftRight (hx : P X x) (hy : P X y) : P X (fun i => x i >>> y i) := by
  have hp := (const X 2).npow (hy.nmin hx.size) (hx.bitSize.min_right y)
  apply (hx.ndiv hp).congr
  intro i
  rw [Nat.shiftRight_eq_div_pow]
  rcases le_total (y i) (x i).size with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.div_eq_of_lt (Nat.lt_size_self _),
      Nat.div_eq_of_lt (Nat.size_le.mp h)]

end P
end BinaryPT
