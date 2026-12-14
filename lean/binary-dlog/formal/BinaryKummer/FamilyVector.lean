import BinaryKummer.FamilyModel
import Mathlib.Algebra.Field.MinimalAxioms

/-!
# Arithmetic in the Kummer extension by coefficient vectors

A stored vector has `d` entries in the coefficient field. Multiplication
uses convolution with `X^d=z` for reduction. The abstract quotient is used
only as a proof model for the arithmetic.
-/

namespace BinaryKummer.Family

open Polynomial

/-- Coordinates in the basis of powers of the Kummer root. -/
structure Element {L : Type*} (d : ℕ) (z : L) where
  data : Vector L d
  deriving DecidableEq

namespace Element

variable {L : Type*} {d : ℕ} {z : L}

def ofFn (f : Fin d → L) : Element d z := ⟨Vector.ofFn f⟩

def coeff (x : Element d z) (i : Fin d) : L := x.data[i.val]

@[simp] theorem coeff_ofFn (f : Fin d → L) (i : Fin d) :
    coeff (ofFn (z := z) f) i = f i := by
  simp [coeff,ofFn]

@[ext] theorem ext {x y : Element d z} (h : ∀ i, x.coeff i = y.coeff i) : x = y := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  exact congrArg Element.mk (Vector.ext fun i hi => h ⟨i,hi⟩)

def coordinates (d : ℕ) (z : L) : Element d z ≃ (Fin d → L) where
  toFun := coeff
  invFun := ofFn
  left_inv x := ext fun i => coeff_ofFn x.coeff i
  right_inv f := funext fun i => coeff_ofFn f i

theorem card (d : ℕ) (z : L) : Nat.card (Element d z) = Nat.card L ^ d := by
  rw [Nat.card_congr (coordinates d z),Nat.card_fun,Nat.card_fin]

variable [Field L]

def term (i : ℕ) (a : L) : Element d z := ofFn fun j => if i = j.val then a else 0

instance : Zero (Element d z) := ⟨ofFn fun _ => 0⟩
instance : One (Element d z) := ⟨term 0 1⟩
instance : Neg (Element d z) := ⟨fun x => ofFn fun i => -x.coeff i⟩
instance : Add (Element d z) := ⟨fun x y => ofFn fun i => x.coeff i + y.coeff i⟩

/-- One convolution output coordinate. The exponent of `z` is zero or one. -/
def product (x y : Element d z) : Element d z :=
  ofFn fun k =>
    ∑ ij : Fin d × Fin d,
      let r := ij.1.val + ij.2.val
      if r % d = k.val then x.coeff ij.1 * y.coeff ij.2 * z^(r/d) else 0

instance : Mul (Element d z) := ⟨product⟩

theorem reduction_power (i j : Fin d) : (i.val+j.val)/d ≤ 1 := by
  have hi := i.isLt
  have hj := j.isLt
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < d)]
  omega

/-- Evaluation in the proof model, which does not enter the algorithms. -/
noncomputable def value (x : Element d z) : AdjoinRoot (X^d - C z) :=
  ∑ i, AdjoinRoot.of (X^d - C z) (x.coeff i) * (AdjoinRoot.root (X^d - C z))^i.val

theorem independent (hd : 0 < d) (z : L) :
    LinearIndependent L (fun i : Fin d => AdjoinRoot.root (X^d - C z)^i.val) := by
  let B := AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero hd z)
  have h : LinearIndependent L (fun i : Fin B.dim => B.gen^i.val) := by
    simp_rw [← B.basis_eq_pow]
    exact B.basis.linearIndependent
  have he : d = B.dim := by
    unfold B
    rw [AdjoinRoot.powerBasis_dim,natDegree_X_pow_sub_C]
  exact h.comp (Fin.cast he) (Fin.cast_injective he)

theorem value_injective (hd : 0 < d) (z : L) :
    Function.Injective (value (d := d) (z := z)) := by
  intro x y he
  have hz : ∑ i : Fin d, (x.coeff i - y.coeff i) •
      (AdjoinRoot.root (X^d - C z)^i.val) = 0 := by
    simp only [Algebra.smul_def,AdjoinRoot.algebraMap_eq,map_sub,sub_mul,
      Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
  exact ext fun i => sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp (independent hd z)
      (fun j => x.coeff j - y.coeff j) hz i)

theorem value_term {i : ℕ} (hi : i < d) (a : L) :
    value (term (d := d) (z := z) i a) =
      AdjoinRoot.of (X^d - C z) a * AdjoinRoot.root (X^d - C z)^i := by
  rw [value,Fintype.sum_eq_single (⟨i,hi⟩ : Fin d)]
  · simp [term]
  · intro k hk
    have h : i ≠ k.val := fun he => hk (Fin.ext he.symm)
    simp [term,h]

theorem value_zero : value (0 : Element d z) = 0 := by
  change value (ofFn (d := d) (z := z) fun _ => (0:L)) = _
  simp [value]

theorem value_one (hd : 0 < d) (z : L) : value (1 : Element d z) = 1 := by
  change value (term (d := d) (z := z) 0 1) = _
  rw [value_term hd,map_one,pow_zero,mul_one]

theorem value_neg (x : Element d z) : value (-x) = -value x := by
  change value (ofFn (z := z) fun i => -x.coeff i) = _
  simp [value,Finset.sum_neg_distrib]

theorem value_add (x y : Element d z) : value (x+y) = value x + value y := by
  change value (ofFn (z := z) fun i => x.coeff i + y.coeff i) = _
  simp [value,add_mul,Finset.sum_add_distrib]

private theorem reduce (hd : 0 < d) (a z : L) (r : ℕ) :
    (∑ k : Fin d, AdjoinRoot.of (X^d-C z) (if r%d = k.val then a*z^(r/d) else 0)
      * AdjoinRoot.root (X^d-C z)^k.val) =
      AdjoinRoot.of (X^d-C z) a * AdjoinRoot.root (X^d-C z)^r := by
  have ht := value_term (z := z) (Nat.mod_lt r hd) (a*z^(r/d))
  simp only [value,term,coeff_ofFn] at ht
  rw [ht,map_mul,map_pow,← root_X_pow_sub_C_pow,← pow_mul,mul_assoc,
    ← pow_add,Nat.div_add_mod]

theorem value_mul (hd : 0 < d) (x y : Element d z) :
    value (x*y) = value x * value y := by
  change value (product x y) = _
  simp only [value,product,coeff_ofFn,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [reduce hd, Fintype.sum_prod_type, Finset.mul_sum, map_mul, pow_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Element

end BinaryKummer.Family
