import BinaryPT.Nat
import BinaryPT.Pack

/-!
# Uniform arithmetic on signed binary integers

The sign bit and the magnitude are separately accessible. Differences of
natural numbers provide canonical encodings, including zero. The quotient
uses Euclidean rounding for negative numerators and Lean's convention at
a zero denominator.
-/

namespace BinaryPT.P

variable {I : Type} {X : I → Tree} {a b n m : I → ℕ} {x y : I → ℤ}

theorem natAbs (hx : P X x) : P X (fun i => (x i).natAbs) := hx.raw.right

theorem isNeg (hx : P X x) : P X (fun i => decide (x i < 0)) := hx.raw.left

theorem intCast (ha : P X a) : P X (fun i => (a i : ℤ)) := by
  apply ((P.const X false).pair ha).of_encode
  intro i
  simp [show ¬(a i : ℤ) < 0 by omega]

/-- Signed difference of natural numbers. -/
theorem idiff (ha : P X a) (hb : P X b) : P X (fun i => (a i : ℤ) - b i) := by
  apply ((ha.nlt hb).pair ((ha.nsub hb).nadd (hb.nsub ha))).of_encode
  intro i
  have hs : decide (a i < b i) = decide ((a i : ℤ) - b i < 0) :=
    decide_eq_decide.mpr (by omega)
  have hv : a i - b i + (b i - a i) = ((a i : ℤ) - b i).natAbs := by omega
  rw [encode_prod, encode_bool, encode_nat, encode_int, hs, hv]

theorem itoNat (hx : P X x) : P X (fun i => (x i).toNat) := by
  apply (hx.isNeg.ite (P.const X (0 : ℕ)) hx.natAbs).congr
  intro i
  split <;> omega

theorem inegToNat (hx : P X x) : P X (fun i => (-x i).toNat) := by
  apply (hx.isNeg.ite hx.natAbs (P.const X (0 : ℕ))).congr
  intro i
  split <;> omega

theorem ineg (hx : P X x) : P X (fun i => -x i) :=
  (hx.inegToNat.idiff hx.itoNat).congr fun _ => by omega

theorem iadd (hx : P X x) (hy : P X y) : P X (fun i => x i + y i) :=
  ((hx.itoNat.nadd hy.itoNat).idiff (hx.inegToNat.nadd hy.inegToNat)).congr
    fun _ => by omega

theorem isub (hx : P X x) (hy : P X y) : P X (fun i => x i - y i) :=
  (hx.iadd hy.ineg).congr fun _ => (sub_eq_add_neg _ _).symm

theorem ilt (hx : P X x) (hy : P X y) : P X (fun i => decide (x i < y i)) :=
  (hx.isub hy).isNeg.congr fun _ => decide_eq_decide.mpr (by omega)

theorem ile (hx : P X x) (hy : P X y) : P X (fun i => decide (x i ≤ y i)) :=
  ((hx.itoNat.nadd hy.inegToNat).nle (hy.itoNat.nadd hx.inegToNat)).congr
    fun _ => decide_eq_decide.mpr (by omega)

private theorem mul_parts (x y : ℤ) :
    ((x.toNat * y.toNat + (-x).toNat * (-y).toNat : ℕ) : ℤ) -
      ((x.toNat * (-y).toNat + (-x).toNat * y.toNat : ℕ) : ℤ) = x * y := by
  simp only [Int.natCast_add, Int.natCast_mul]
  calc
    _ = (↑x.toNat - ↑(-x).toNat : ℤ) * (↑y.toNat - ↑(-y).toNat : ℤ) := by
      rw [sub_mul, mul_sub, mul_sub]
      omega
    _ = _ := by rw [Int.toNat_sub_toNat_neg, Int.toNat_sub_toNat_neg]

theorem imul (hx : P X x) (hy : P X y) : P X (fun i => x i * y i) := by
  have hp := (hx.itoNat.nmul hy.itoNat).nadd (hx.inegToNat.nmul hy.inegToNat)
  have hn := (hx.itoNat.nmul hy.inegToNat).nadd (hx.inegToNat.nmul hy.itoNat)
  exact (hp.idiff hn).congr fun _ => mul_parts _ _

private theorem div_nat (x : ℤ) (n : ℕ) :
    (if x < 0 then -((x.natAbs/n : ℕ) : ℤ) -
      (if x.natAbs % n = 0 then 0 else if n = 0 then 0 else 1)
     else ((x.natAbs/n : ℕ) : ℤ)) = x / ↑n := by
  rw [Int.natCast_ediv]
  split
  next h =>
    conv => rhs; rw [show x = -(x.natAbs : ℤ) by omega]
    simp only [Int.neg_ediv, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
    have hs : (↑n : ℤ).sign = if n = 0 then 0 else 1 := by
      split
      next h => rw [h]; rfl
      next h => exact Int.sign_eq_one_of_pos (by omega)
    rw [hs]
  next h => rw [Int.natAbs_of_nonneg (by omega : 0 ≤ x)]

private theorem div_sign (x y : ℤ) :
    (if y < 0 then -(x / ↑y.natAbs) else x / ↑y.natAbs) = x / y := by
  split
  next h =>
    have hneg : (y.natAbs : ℤ) = -y := by omega
    rw [hneg, Int.ediv_neg, neg_neg]
  next h => rw [Int.natAbs_of_nonneg (by omega : 0 ≤ y)]

theorem idivNat (hx : P X x) (hn : P X n) : P X (fun i => x i / ↑(n i)) := by
  have hq := (hx.natAbs.ndiv hn).intCast
  have h0 := P.const X (0 : ℤ)
  have h1 := P.const X (1 : ℤ)
  have hs := (hn.eq (P.const X 0)).ite h0 h1
  have hr := ((hx.natAbs.nmod hn).eq (P.const X 0)).ite h0 hs
  exact (hx.isNeg.ite (hq.ineg.isub hr) hq).congr fun _ => div_nat _ _

theorem idiv (hx : P X x) (hy : P X y) : P X (fun i => x i / y i) := by
  have hq := hx.idivNat hy.natAbs
  exact (hy.isNeg.ite hq.ineg hq).congr fun _ => div_sign _ _

theorem imod (hx : P X x) (hy : P X y) : P X (fun i => x i % y i) :=
  (hx.isub (hy.imul (hx.idiv hy))).congr fun _ => (Int.emod_def _ _).symm

theorem ipow (hx : P X x) (hn : P X n) (hs : Small X n) :
    P X (fun i => x i ^ n i) := by
  have hp := (hx.natAbs.npow hn hs).intCast
  have he := (hn.nmod (P.const X 2)).eq (P.const X 0)
  apply (hx.isNeg.ite (he.ite hp hp.ineg) hp).congr
  intro i
  rw [Int.natCast_pow]
  split
  next h =>
    conv => rhs; rw [show x i = -((x i).natAbs : ℤ) by omega, neg_pow, neg_one_pow_eq_ite]
    simp only [Nat.even_iff]
    split <;> simp
  next h => rw [Int.natAbs_of_nonneg (by omega : 0 ≤ x i)]

private theorem chineseRemainder_val {n m : ℕ} (hc : n.Coprime m) (a b : ℕ) :
    (if n = 0 then a else if m = 0 then b else
      (((n : ℤ) * n.gcdA m * b + (m : ℤ) * n.gcdB m * a) % ↑(n*m)).toNat) =
      (Nat.chineseRemainder hc a b).val := by
  unfold Nat.chineseRemainder Nat.chineseRemainder'
  by_cases hn : n = 0
  · rw [if_pos hn, dif_pos hn]
  rw [if_neg hn, dif_neg hn]
  by_cases hm : m = 0
  · rw [if_pos hm, dif_pos hm]
  rw [if_neg hm, dif_neg hm, Subtype.coe_mk, Nat.xgcd_val, hc.gcd_eq_one, hc.lcm_eq_mul]
  simp

/-- Bézout reconstruction of the representative chosen by Mathlib.
The zero-modulus branches are part of the same program. -/
theorem chineseRemainder (hn : P X n) (hm : P X m) (ha : P X a) (hb : P X b)
    (hc : ∀ i, (n i).Coprime (m i)) :
    P X (fun i => (Nat.chineseRemainder (hc i) (a i) (b i)).val) := by
  have hl := (hn.intCast.imul (hn.gcdA hm)).imul hb.intCast
  have hr := (hm.intCast.imul (hn.gcdB hm)).imul ha.intCast
  have hu := ((hl.iadd hr).imod (hn.nmul hm).intCast).itoNat
  have h0 := P.const X (0 : ℕ)
  exact ((hn.eq h0).ite ha ((hm.eq h0).ite hb hu)).congr fun i =>
    chineseRemainder_val (hc i) _ _

end BinaryPT.P
