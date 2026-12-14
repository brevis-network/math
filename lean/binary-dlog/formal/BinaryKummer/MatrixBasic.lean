import BinaryKummer.GeometryBasic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Circle matrices and the four-index correlation -/

namespace BinaryKummer

variable {F K U R : Type*} [Field F] [Field K] [CommGroup U] [CommRing R] {q : ℕ}

def J (U R : Type*) [CommGroup U] [DecidableEq U] [CommRing R] : Matrix U U R :=
  Matrix.of fun i a => if a = i⁻¹ then 1 else 0

def P (A : Circle F K U q) (c : Fˣ) (χ : F →*₀ R) : Matrix U U R :=
  Matrix.of fun i a => χ (A.X c i a)

def N (A : Circle F K U q) (c : Fˣ) (χ : F →*₀ R) : Matrix U U R :=
  Matrix.of fun i a => χ ((A.X c i a)⁻¹)

def H [Fintype F] [DecidableEq F] (χ : F →*₀ R) (z : F) : R :=
  ∑ s : Fˣ, if tau (s:F) = z then χ (s:F) else 0

def T [Fintype F] [DecidableEq F] (A : Circle F K U q) (c : Fˣ) (χ : F →*₀ R)
    (t : Fˣ) : Matrix U U R :=
  Matrix.of fun i a => H χ (jac t (A.X c i a) (A.Y c i a))

def μ (χ : F →*₀ R) (h ε : R) (t : Fˣ) : R :=
  h * (χ t.val + ε * χ (t⁻¹).val)

def M [DecidableEq U] [DecidableEq F] (T : Fˣ → Matrix U U R) (q : ℕ) (c t : Fˣ) :
    Matrix U U R :=
  T t + (if t = c then (q:R) • (1 : Matrix U U R) else 0) +
    (if t = c⁻¹ then (q:R) • J U R else 0)

def correlation [DecidableEq U] [Fintype U] [Fintype F] [DecidableEq F] (P N : Matrix U U R)
    (T : Fˣ → Matrix U U R) (q : ℕ) (i j a b : U) : R :=
  (∑ t, T t i a * T t j b) + P i a * N j b + N i a * P j b +
    (P * J U R) i a * (N * J U R) j b + (N * J U R) i a * (P * J U R) j b +
    (q:R) * ((1 : Matrix U U R) i a * (1 : Matrix U U R) j b +
      J U R i a * J U R j b)

end BinaryKummer
