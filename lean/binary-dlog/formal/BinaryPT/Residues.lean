import BinaryPT.ResiduesPower
import BinaryPT.Fold

/-!
# Uniform arithmetic on residues with a binary modulus

A residue is stored by its least natural representative. For a positive
modulus its code fits within the width of the modulus, including for the
trivial ring. Inversion agrees with Mathlib on every input, including
nonunits in composite rings.
-/

namespace BinaryPT

variable {I : Type} {X : I → Tree} {m n a : I → ℕ}
  {x y : ∀ i, ZMod (m i)}

theorem width_encode_zmod_le {k : ℕ} [NeZero k] (z : ZMod k) :
    (encode z).width ≤ (encode k).width :=
  Nat.succ_le_succ (Nat.size_le_size (ZMod.val_le z))

theorem Bounded.zmod [∀ i, NeZero (m i)] (hm : P X m) :
    Bounded X (fun i => ZMod (m i)) := by
  obtain ⟨k,hk⟩ := hm.width
  exact ⟨k, fun i z => (width_encode_zmod_le z).trans (hk i)⟩

namespace P

theorem zval (hx : P X x) : P X (fun i => (x i).val) := hx

theorem znatCast (hm : P X m) (ha : P X a) :
    P X (fun i => (a i : ZMod (m i))) := by
  apply (ha.nmod hm).of_encode
  intro i
  rw [encode_zmod, ZMod.val_natCast, encode_nat]

theorem zzero (hm : P X m) : P X (fun i => (0 : ZMod (m i))) :=
  (hm.znatCast (P.const X 0)).congr fun _ => Nat.cast_zero

theorem zone (hm : P X m) : P X (fun i => (1 : ZMod (m i))) :=
  (hm.znatCast (P.const X 1)).congr fun _ => Nat.cast_one

theorem zmul (hm : P X m) (hx : P X x) (hy : P X y) :
    P X (fun i => x i * y i) := by
  apply ((hx.zval.nmul hy.zval).nmod hm).of_encode
  intro i
  rw [encode_zmod, ZMod.val_mul, encode_nat]

theorem zmulFn (hm : P X m) : PF₂ X (fun i (u v : ZMod (m i)) => u * v) := by
  intro J Y σ hs u v hu hv
  exact (hm.pull hs).zmul hu hv

theorem znsmul (hm : P X m) (ha : P X a) (hx : P X x) :
    P X (fun i => a i • x i) :=
  (hm.zmul (hm.znatCast ha) hx).congr fun _ => (nsmul_eq_mul _ _).symm

variable [∀ i, NeZero (m i)]

theorem zadd (hm : P X m) (hx : P X x) (hy : P X y) :
    P X (fun i => x i + y i) := by
  apply ((hx.zval.nadd hy.zval).nmod hm).of_encode
  intro i
  rw [encode_zmod, ZMod.val_add, encode_nat]

theorem zneg (hm : P X m) (hx : P X x) : P X (fun i => -x i) := by
  apply (hm.znatCast (hm.nsub hx.zval)).congr
  intro i
  rw [Nat.cast_sub (ZMod.val_le _), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]

theorem zsub (hm : P X m) (hx : P X x) (hy : P X y) :
    P X (fun i => x i - y i) :=
  (hm.zadd hx (hm.zneg hy)).congr fun _ => (sub_eq_add_neg _ _).symm

theorem zintCast {z : I → ℤ} (hm : P X m) (hz : P X z) :
    P X (fun i => (z i : ZMod (m i))) := by
  have hu := hm.znatCast hz.natAbs
  apply (hz.isNeg.ite (hm.zneg hu) hu).congr
  intro i
  split
  next h =>
    rw [← Int.cast_natCast, ← Int.cast_neg, show -((z i).natAbs : ℤ) = z i by omega]
  next h => rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega : 0 ≤ z i)]

private theorem inv_eq_gcdA {k : ℕ} [NeZero k] (z : ZMod k) :
    ((z.val.gcdA k : ℤ) : ZMod k) = z⁻¹ := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ _ => rfl

theorem zinv (hm : P X m) (hx : P X x) : P X (fun i => (x i)⁻¹) :=
  (hm.zintCast (hx.zval.gcdA hm)).congr fun _ => inv_eq_gcdA _

theorem zcast (hn : P X n) (hx : P X x) :
    P X (fun i => (ZMod.cast (x i) : ZMod (n i))) :=
  (hn.znatCast hx.zval).congr fun _ => (ZMod.cast_eq_val _).symm

theorem zcastHom (hn : P X n) (hx : P X x) (hd : ∀ i, n i ∣ m i) :
    P X (fun i => ZMod.castHom (hd i) (ZMod (n i)) (x i)) :=
  hn.zcast hx

theorem zunit [∀ i, Decidable (IsUnit (x i))] (hm : P X m) (hx : P X x) :
    P X (fun i => decide (IsUnit (x i))) := by
  apply ((hx.zval.gcd hm).eq (P.const X 1)).congr
  intro i
  apply decide_eq_decide.mpr
  exact (ZMod.isUnit_iff_coprime (x i).val (m i)).symm.trans
    (by rw [ZMod.natCast_zmod_val])

theorem zsmul {z : I → ℤ} (hm : P X m) (hz : P X z) (hx : P X x) :
    P X (fun i => z i • x i) :=
  (hm.zmul (hm.zintCast hz) hx).congr fun _ => (zsmul_eq_mul _ _).symm

theorem zaddFn (hm : P X m) : PF₂ X (fun i (u v : ZMod (m i)) => u + v) := by
  intro J Y σ hs u v hu hv
  exact (hm.pull hs).zadd hu hv

theorem znegFn (hm : P X m) : PF X (fun i (u : ZMod (m i)) => -u) := by
  intro J Y σ hs u hu
  exact (hm.pull hs).zneg hu

theorem zinvFn (hm : P X m) : PF X (fun i (u : ZMod (m i)) => u⁻¹) := by
  intro J Y σ hs u hu
  exact (hm.pull hs).zinv hu

theorem zpow (hm : P X m) (hx : P X x) (hn : P X n) :
    P X (fun i => x i ^ n i) :=
  monoidPow hm.zone hm.zmulFn (Bounded.zmod hm) hx hn

variable {xs : ∀ i, List (ZMod (m i))}

theorem zsum (hm : P X m) (hxs : P X xs) : P X (fun i => (xs i).sum) :=
  hxs.sum_bounded hm.zzero hm.zaddFn (Bounded.zmod hm)

theorem zprod (hm : P X m) (hxs : P X xs) : P X (fun i => (xs i).prod) :=
  hxs.prod_bounded hm.zone hm.zmulFn (Bounded.zmod hm)

end P
end BinaryPT
