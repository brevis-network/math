import BinaryPT.Residues
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Uniform arithmetic in families of fields

The representation may vary with the input. The bounds and programs
for each operation are uniform over all inputs and reindexings.
No enumeration of the field is required.
-/

namespace BinaryPT

variable {I J : Type} {X : I → Tree} {Y : J → Tree} {σ : J → I}

/-- Arithmetic and representation certificates for a family of fields. -/
structure PField (X : I → Tree) (K : I → Type) [∀ i, Field (K i)] [∀ i, Pack (K i)] : Prop where
  bounded : Bounded X K
  faithful : ∀ i, FaithfulPack (K i)
  zero : P X (fun i => (0 : K i))
  one : P X (fun i => (1 : K i))
  addFn : PF₂ X (fun i (x y : K i) => x + y)
  mulFn : PF₂ X (fun i (x y : K i) => x * y)
  negFn : PF X (fun i (x : K i) => -x)
  invFn : PF X (fun i (x : K i) => x⁻¹)

namespace PField

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    {x y : ∀ i, K i}

theorem pull (h : PField X K) (s : Sub X Y σ) : PField Y (fun j => K (σ j)) where
  bounded := h.bounded.pull s
  faithful j := h.faithful (σ j)
  zero := h.zero.pull s
  one := h.one.pull s
  addFn := fun {_ _ _} t {_ _} hx hy => h.addFn (s.trans t) hx hy
  mulFn := fun {_ _ _} t {_ _} hx hy => h.mulFn (s.trans t) hx hy
  negFn := fun {_ _ _} t {_} hx => h.negFn (s.trans t) hx
  invFn := fun {_ _ _} t {_} hx => h.invFn (s.trans t) hx

theorem reindex (h : PField X K) (σ : J → I) :
    PField (fun j => X (σ j)) (fun j => K (σ j)) :=
  h.pull (.reindex X σ)

theorem restrict (h : PField X K) (p : I → Prop) :
    PField (fun j : Subtype p => X j.val) (fun j => K j.val) :=
  h.reindex Subtype.val

theorem add (h : PField X K) (hx : P X x) (hy : P X y) :
    P X (fun i => x i + y i) :=
  h.addFn (.self X) hx hy

theorem mul (h : PField X K) (hx : P X x) (hy : P X y) :
    P X (fun i => x i * y i) :=
  h.mulFn (.self X) hx hy

theorem neg (h : PField X K) (hx : P X x) : P X (fun i => -x i) :=
  h.negFn (.self X) hx

theorem inv (h : PField X K) (hx : P X x) : P X (fun i => (x i)⁻¹) :=
  h.invFn (.self X) hx

theorem sub (h : PField X K) (hx : P X x) (hy : P X y) :
    P X (fun i => x i - y i) :=
  (h.add hx (h.neg hy)).congr fun _ => (sub_eq_add_neg _ _).symm

theorem div (h : PField X K) (hx : P X x) (hy : P X y) :
    P X (fun i => x i / y i) :=
  (h.mul hx (h.inv hy)).congr fun _ => (div_eq_mul_inv _ _).symm

theorem eq [∀ i, DecidableEq (K i)] (h : PField X K) (hx : P X x) (hy : P X y) :
    P X (fun i => decide (x i = y i)) := by
  have := h.faithful
  exact hx.eq hy

theorem isZero [∀ i, DecidableEq (K i)] (h : PField X K) (hx : P X x) :
    P X (fun i => decide (x i = 0)) :=
  h.eq hx h.zero

theorem pow {n : I → ℕ} (h : PField X K) (hx : P X x) (hn : P X n) :
    P X (fun i => x i ^ n i) :=
  P.monoidPow h.one h.mulFn h.bounded hx hn

theorem zpow {n : I → ℤ} (h : PField X K) (hx : P X x) (hn : P X n) :
    P X (fun i => x i ^ n i) :=
  P.groupZPow h.one h.mulFn h.invFn h.bounded hx hn

theorem sum {xs : ∀ i, List (K i)} (h : PField X K) (hxs : P X xs) :
    P X (fun i => (xs i).sum) :=
  hxs.sum_bounded h.zero h.addFn h.bounded

theorem prod {xs : ∀ i, List (K i)} (h : PField X K) (hxs : P X xs) :
    P X (fun i => (xs i).prod) :=
  hxs.prod_bounded h.one h.mulFn h.bounded

/-- The prime can vary with the input. Only its binary digits are needed. -/
theorem zmod {p : I → ℕ} [∀ i, Fact (p i).Prime] (hp : P X p) :
    PField X (fun i => ZMod (p i)) where
  bounded := Bounded.zmod hp
  faithful _ := inferInstance
  zero := hp.zzero
  one := hp.zone
  addFn := hp.zaddFn
  mulFn := hp.zmulFn
  negFn := hp.znegFn
  invFn := hp.zinvFn

theorem zmodTwo (X : I → Tree) : PField X (fun _ => ZMod 2) :=
  zmod (P.const X 2)

end PField

namespace P

variable {A : I → Type} [∀ i, Pack (A i)] {x : ∀ i, A i}

/-- The multiplicative presentation of an additive monoid uses the original
encoding. This instance is local to the scalar multiplication proofs. -/
local instance {B : Type} [Pack B] : Pack (Multiplicative B) := ⟨fun u => encode u.toAdd⟩

/-- Binary double and add with a uniform width bound on the accumulator. -/
theorem addMonoidNSMul [∀ i, AddMonoid (A i)] {n : I → ℕ}
    (hZero : P X (fun i => (0 : A i)))
    (hAdd : PF₂ X (fun i (u v : A i) => u + v)) (hB : Bounded X A)
    (hn : P X n) (hx : P X x) : P X (fun i => n i • x i) :=
  monoidPow (A := fun i => Multiplicative (A i)) (x := fun i => Multiplicative.ofAdd (x i))
    hZero hAdd hB hx hn

/-- The signed variant also applies when only a subtraction monoid is given. -/
theorem addGroupZSMul [∀ i, SubNegMonoid (A i)] {n : I → ℤ}
    (hZero : P X (fun i => (0 : A i)))
    (hAdd : PF₂ X (fun i (u v : A i) => u + v))
    (hNeg : PF X (fun i (u : A i) => -u)) (hB : Bounded X A)
    (hn : P X n) (hx : P X x) : P X (fun i => n i • x i) :=
  groupZPow (A := fun i => Multiplicative (A i)) (x := fun i => Multiplicative.ofAdd (x i))
    hZero hAdd hNeg hB hx hn

end P

namespace PField

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    {x : ∀ i, K i}

theorem nsmul {n : I → ℕ} (h : PField X K) (hn : P X n) (hx : P X x) :
    P X (fun i => n i • x i) :=
  P.addMonoidNSMul h.zero h.addFn h.bounded hn hx

theorem zsmul {n : I → ℤ} (h : PField X K) (hn : P X n) (hx : P X x) :
    P X (fun i => n i • x i) :=
  P.addGroupZSMul h.zero h.addFn h.negFn h.bounded hn hx

theorem natCast {n : I → ℕ} (h : PField X K) (hn : P X n) :
    P X (fun i => (n i : K i)) :=
  (h.nsmul hn h.one).congr fun _ => by rw [nsmul_eq_mul, mul_one]

theorem intCast {n : I → ℤ} (h : PField X K) (hn : P X n) :
    P X (fun i => (n i : K i)) :=
  (h.zsmul hn h.one).congr fun _ => by rw [zsmul_eq_mul, mul_one]

end PField
end BinaryPT
