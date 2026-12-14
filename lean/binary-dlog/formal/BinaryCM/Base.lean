import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs

/-! Data for normalized homogeneous maps in the trace construction. -/
noncomputable section
namespace BinaryCM

open Polynomial
open scoped WeierstrassCurve.Affine

variable {K : Type*} [CommRing K]

/-- A Weierstrass equation with good reduction when a³−27 is a unit. -/
def model (a : K) : WeierstrassCurve K := ⟨a,0,1,0,0⟩

/-- Homogeneous duplication formula on the projective x-coordinate. -/
def dup (a : K) (v : K × K) : K × K :=
  (v.1^4 - a*v.1^2*v.2^2 - 2*v.1*v.2^3,
   4*v.1^3*v.2 + a^2*v.1^2*v.2^2 + 2*a*v.1*v.2^3 + v.2^4)

def homogen (n : ℕ) (p : K[X]) (v : K × K) : K :=
  ∑ i ∈ Finset.range (n + 1), p.coeff i * v.1^i * v.2^(n-i)

structure Pair (K : Type*) [CommRing K] where
  p : K[X]
  d : K[X]

namespace Pair

def ev (F : Pair K) (n : ℕ) (v : K × K) : K × K :=
  (homogen n F.p v, homogen n F.d v)

def map {K' : Type*} [CommRing K'] (F : Pair K) (f : K →+* K') : Pair K' :=
  ⟨F.p.map f, F.d.map f⟩

def Good (F : Pair K) (n : ℕ) (h : K) : Prop :=
  F.p.Monic ∧ F.p.natDegree = n ∧ F.d.natDegree < n ∧ F.d.coeff (n-1) = h

def Free (F : Pair K) (n : ℕ) : Prop :=
  ∀ v : K × K, v ≠ 0 → F.ev n v ≠ 0

def Commutes (F : Pair K) (n : ℕ) (a : K) : Prop :=
  ∀ v : K × K, F.ev n (dup a v) = dup a (F.ev n v)

def Composes (G F : Pair K) (e : ℕ) (a : K) : Prop :=
  ∀ v : K × K, G.ev (2^e) (F.ev (2^e) v) = (dup a)^[e] v

end Pair

variable {k : Type*} [Field k] [DecidableEq k]

def xcoord {W : WeierstrassCurve k} : W.toAffine.Point → k
  | .zero => 0
  | .some x _ _ => x

def ycoord {W : WeierstrassCurve k} : W.toAffine.Point → k
  | .zero => 0
  | .some _ y _ => y

/-- The subgroup is cyclic, and every finite x-coordinate is fixed. -/
def FixedGroup (a : k) (m : ℕ) (F : Pair k) : Prop :=
  ∃ P : (model a).toAffine.Point, addOrderOf P = m ∧
    ∀ i : ℕ, i • P ≠ 0 →
      F.p.eval (xcoord (i • P)) = xcoord (i • P) * F.d.eval (xcoord (i • P))

end BinaryCM
