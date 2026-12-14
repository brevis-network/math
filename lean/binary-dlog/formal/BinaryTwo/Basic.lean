import BinaryHermite.Basic
import BinaryLog.RadixBasic

/-! # The two-polynomial method over a square binary field -/

namespace BinaryTwo

open BinaryHermite BinaryLog.Radix Polynomial

structure Size (d s : ℕ) : Prop where
  hd : 2 ≤ d
  hs : 32*d ≤ s
  spow : ∃ k : ℕ, s = 2^k

variable {K : Type*} [Field K] {d s : ℕ}

def high (s d x : ℕ) (i : Fin d) : ℕ := unpack (s*s) d x i / s
def low (s d x : ℕ) (i : Fin d) : ℕ := unpack (s*s) d x i % s

/-- The single affine interpolation problem used twice. -/
structure Fits (d s : ℕ) (Ω : Finset K) (R : K → K) (D A : K[X]) : Prop where
  left : D.natDegree ≤ d*s
  right : A.natDegree ≤ d*s
  one : D.eval 0 = 1
  value : ∀ z ∈ Ω, D.eval (z^s) = R z * A.eval z

/-- All multiplicity bounds needed for the digit shift. -/
def Approximate (s d x : ℕ) (ν μ : Fin d → ℕ) : Prop :=
  ∀ i, (ν i + s - high s d x i) % s ≤ 4*d+4 ∧
    (μ i + low s d x i + 1) % s ≤ 4*d+4

def Central (s d x : ℕ) : Prop :=
  ∀ i, s/2-(4*d+4) ≤ high s d x i ∧ high s d x i ≤ s/2+1 ∧
    s/2 ≤ low s d x i ∧ low s d x i ≤ s/2+(4*d+4)+1

def movement (s : ℕ) (ν μ : Fin d → ℕ) : ℕ :=
  pack (s*s) (fun i => s*((s/2+s-ν i%s)%s) + ((s/2+μ i+1)%s))

end BinaryTwo
