import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel

/-!
# Linear equations on the finite support

The vector of unknown values belongs to `V`. Each operator equation is imposed
in the larger module `W` which also contains all its one-step neighbors. The
extra rows in `Z` impose the specified Atkin-Lehner sign.
-/

namespace BinaryHecke.Support

/-- Operator rows and the normalization functional on a finite support. -/
structure Frame (A V W Z I : Type*) [CommRing A] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] [AddCommGroup Z] [Module A Z] where
  extend : V →ₗ[A] W
  sign : V →ₗ[A] Z
  op : I → V →ₗ[A] W
  coeff : V →ₗ[A] A
  eig : I → A

variable {A V W Z I : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup Z] [Module A Z]

/-- An eigenfunction with first coefficient one. -/
def Normalized (D : Frame A V W Z I) (x : V) : Prop :=
  D.sign x = 0 ∧ D.coeff x = 1 ∧ ∀ i, D.op i x = D.eig i • D.extend x

/-- The derivative equations, including vanishing of the first coefficient. -/
def Tangent (D : Frame A V W Z I) (x y : V) (a : I → A) : Prop :=
  D.sign y = 0 ∧ D.coeff y = 0 ∧
    ∀ i, D.op i y - D.eig i • D.extend y = a i • D.extend x

/-- The solution module with its scalar coordinates. -/
def directions (D : Frame A V W Z I) (x : V) : Submodule A (V × (I → A)) where
  carrier := {p | Tangent D x p.1 p.2}
  zero_mem' := by simp [Tangent]
  add_mem' := by
    rintro ⟨y,a⟩ ⟨z,b⟩ hy hz
    change Tangent D x y a at hy
    change Tangent D x z b at hz
    change Tangent D x (y+z) (a+b)
    refine ⟨by rw [map_add, hy.1, hz.1, zero_add],
      by rw [map_add, hy.2.1, hz.2.1, zero_add], ?_⟩
    intro i
    rw [map_add, map_add, smul_add, Pi.add_apply, add_smul, ← hy.2.2 i, ← hz.2.2 i]
    abel
  smul_mem' := by
    rintro r ⟨y,a⟩ hy
    change Tangent D x y a at hy
    change Tangent D x (r • y) (r • a)
    refine ⟨by rw [map_smul, hy.1, smul_zero], by rw [map_smul, hy.2.1, smul_zero], ?_⟩
    intro i
    rw [map_smul, map_smul, smul_comm (D.eig i) r, ← smul_sub, hy.2.2 i,
      Pi.smul_apply, smul_eq_mul, mul_smul]

@[simp] theorem mem_directions {D : Frame A V W Z I} {x y : V} {a : I → A} :
    (y,a) ∈ directions D x ↔ Tangent D x y a := Iff.rfl

end BinaryHecke.Support
