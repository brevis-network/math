import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Circle data and the three kinds of homogeneous equations

T is the twist group, Γ the group over the quadratic extension, X the
projective line, I an enumeration of effective divisors with prescribed
sum. The character χ has the convention χ(t) = u^{-j(t)}.
-/

namespace BinaryCircle

structure Geometry (T Γ : Type*) [AddCommGroup T] [AddCommGroup Γ] where
  ι : T →+ Γ
  σ : Γ →+ Γ
  tr : Γ →+ T
  inj : Function.Injective ι
  invol : Function.Involutive σ
  fixed : ∀ t, σ t=t ↔ ∃ x, ι x=t
  tr_spec : ∀ t, ι (tr t) = t + σ t

structure Data (T Γ X I R : Type*) [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
    extends Geometry T Γ where
  A : Γ
  b : Bool → T
  χ : Γ → Rˣ
  label : Bool → Γ → X
  pair : T → I → Γ × Γ
  mult : Bool → T → I → I → X → ℕ

namespace Data

variable {T Γ X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  (D : Data T Γ X I R)

def z (j : Bool) (t : T) : X := D.label j (D.ι t)

def partner (j : Bool) (t : Γ) : Γ := D.ι (D.b j) + D.A - t

def theta (d : T → R) (j : Bool) (t : Γ) : R :=
  (D.χ t).val * d (D.b j - D.tr t)

def total (d : T → R) (j : Bool) (a : T) (i : I) : R :=
  D.theta d j (D.pair a i).1 + D.theta d j (D.pair a i).2

/-- The actual row conditions use only finite data. -/
structure Solves [Fintype X] (d : T → R) (p : Bool → X → R) : Prop where
  even : ∀ a, d (-a) = d a
  fiber : ∀ j t, p j (D.label j t) = D.theta d j t + D.theta d j (D.partner j t)
  circle : ∀ j a i k, (∑ x : X, (D.mult j a i k x : R) * p j x) =
    D.total d j (D.b j - a) i + D.total d j (D.b j + a) k

/-- Relations between the twist, the distinguished point, character
and fibers that are needed by the comparison argument. -/
structure Valid (q : ℕ) (u : Rˣ) : Prop where
  square : u.val ^ 2 = (q:R)
  anti : D.σ D.A = -D.A
  distinct : D.A ≠ -D.A
  add : ∀ t w, D.χ (t+w) = D.χ t * D.χ w
  trivial : ∀ t, D.χ (D.ι t) = 1
  marked : D.χ D.A = (u⁻¹)^2
  labels : ∀ j t w, D.label j t = D.label j w ↔ w = t ∨ w = D.partner j t
  sum : ∀ a i, (D.pair a i).1 + (D.pair a i).2 = D.ι a

end Data
end BinaryCircle
