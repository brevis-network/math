import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Public polynomial notation for the one-variable Hermite reconstruction -/

noncomputable section
namespace BinaryHermite
open Polynomial Finset

structure Size (d r Q h : ℕ) : Prop where
  hd : 3 ≤ d
  hr : 1024*d ≤ r
  hQ : 256*d ≤ Q
  low : 2*d+2 ≤ h
  high : h ≤ 5*d
  rpow : ∃ k : ℕ, r = 2^k
  Qpow : ∃ k : ℕ, Q = 2^k
  hpow : ∃ k : ℕ, h = 2^k

variable {K : Type*} [Field K] {d : ℕ}

def W (Q h : ℕ) (P : K[X]) : Prop :=
  ∀ n, P.coeff n ≠ 0 → n % Q < h

/-- The low trace sum has been multiplied by X^Q. -/
def U (Q : ℕ) (η c : K) : K[X] :=
  C η * X^Q + ∑ i ∈ range Q.log2, (X^(Q+2^i) + C (c^(2^i)) * X^(Q-2^i))

/-- Negative powers use the congruence X^(rQ-1)=1 on nonzero elements. -/
def V (r Q : ℕ) (c : K) : K[X] :=
  ∑ i ∈ range r.log2, (X^(2^i*Q) + C (c^(2^i*Q)) * X^(r*Q-1-2^i*Q))

def Δ (h : ℕ) (c : K) : K[X] := X^(8*h)+X^(6*h)+C (c^(4*h))

def E (h : ℕ) (P : K[X]) : K[X] :=
  X^(4*h) * (X^(4*h) * hasseDeriv (4*h) P + X^(2*h) * hasseDeriv (2*h) P)

def M₂ (h : ℕ) (J Z : K[X]) : K[X] := E h (J * Z)

def M₁ (Q h : ℕ) (η c : K) (J Z : K[X]) : K[X] :=
  X^Q * Δ h c * (J * Z) - U Q η c * M₂ h J Z

def factor (β : K) : K[X] := 1 + C β * X

def F (b : Fin d → K) : K[X] := ∏ i, factor (b i)

def powers (b : Fin d → K) (y : Fin d → ℕ) : K[X] :=
  ∏ i, factor (b i) ^ y i

def actual (b : Fin d → K) (y : Fin d → ℕ) (u : K) : K[X] :=
  C u * powers b y

/-- Equations at all tabulated points, with no conditions on A outside [0,r). -/
structure Equations (r : ℕ) (b : Fin d → K) (Ω : Finset K) (R : K → K)
    (P : K[X]) (A : ℕ → K[X]) : Prop where
  first : A 0 = 1
  degree : ∀ j < r, (A j).natDegree ≤ j*(d-1)
  value : ∀ z ∈ Ω, ∀ j < r, ((F b).eval z)^j * (hasseDeriv j P).eval z =
    R z * (A j).eval z

def Solves (r : ℕ) (b : Fin d → K) (Ω : Finset K) (R : K → K) (P : K[X]) : Prop :=
  ∃ A, Equations r b Ω R P A

/-- A set of all nonzero base-field elements, represented in the ambient field. -/
structure UnitsAt (q : ℕ) (μ : Finset K) : Prop where
  card : μ.card = q-1
  nz : ∀ z ∈ μ, z ≠ 0
  fixed : ∀ z ∈ μ, z^q = z

end BinaryHermite
