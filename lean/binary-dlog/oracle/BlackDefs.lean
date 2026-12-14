import BinaryPT.PublicStatement
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot

/-!
# Frobenius interpolation over an opaque binary field

The algebraic specification of the reduction. A return after d squarings
gives d distinct conjugates. The first polynomial vanishes on all of
them. The second polynomial is the numerator in Lagrange interpolation.
-/

namespace BlackDLP

open Polynomial

variable {K : Type} [Field K]

def orb (x : K) (i : ℕ) : K := x ^ (2 ^ i)

structure Orbit (g : K) (d : ℕ) : Prop where
  pos : 0 < d
  back : orb g d = g
  first : ∀ i : ℕ, 0 < i → i < d → orb g i ≠ g

noncomputable def modulus (g : K) (d : ℕ) : K[X] :=
  ∏ i ∈ Finset.range d, (X + C (orb g i))

noncomputable def numerator (g c : K) (d : ℕ) : K[X] :=
  ∑ i ∈ Finset.range d, C (orb c i) *
    ∏ j ∈ (Finset.range d).erase i, (X + C (orb g j))

def weight (g : K) (d : ℕ) : K :=
  ∏ i ∈ Finset.range (d-1), (g + orb g (i+1))

def scale (g h : K) (d : ℕ) : K := h * weight g d ^ (2^d - 2)

def Binary (p : K[X]) : Prop := ∀ i : ℕ, p.coeff i = 0 ∨ p.coeff i = 1

def baseWord (d : ℕ) : List Bool :=
  List.ofFn fun i : Fin d => decide (i.val = if d = 1 then 0 else 1)

end BlackDLP
