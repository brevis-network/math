import BinaryTwo.FitBasic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Multiplicities by synthetic division

The input is the coefficient vector produced by the interpolation solver.
A pass over a list of length `n+1` computes the remainder upon division
by `X-ξ` and a zero-padded quotient of the same length. The executable
reader uses only additions, multiplications and zero tests in the field.
-/

namespace BinaryTwo.Synthetic

open Polynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- Coefficients are in ascending order. The last quotient coefficient
is zero, so all passes have the same length. -/
def divide (ξ : K) : List K → K × List K
  | [] => (0,[])
  | c :: cs =>
    let z := divide ξ cs
    (c + ξ*z.1, z.1 :: z.2)

theorem length_divide (ξ : K) (cs : List K) : (divide ξ cs).2.length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [divide, ih]

/-- The polynomial interpretation is used only in the proof. -/
noncomputable def poly : List K → K[X]
  | [] => 0
  | c :: cs => C c + X * poly cs

theorem coeff_poly (cs : List K) (i : ℕ) :
    (poly cs).coeff i = (cs[i]?).getD 0 := by
  induction cs generalizing i with
  | nil => simp [poly]
  | cons c cs ih =>
    cases i with
    | zero => simp [poly]
    | succ i => simp [poly,coeff_X_mul,ih]

theorem poly_ofFn (v : Fin (n+1) → K) : poly (List.ofFn v) = BinaryHermite.polynomial v := by
  ext i
  rw [coeff_poly, List.getElem?_ofFn]
  split
  · next hi => exact (BinaryHermite.polynomial_coeff v ⟨i,hi⟩).symm
  · next hi =>
    exact (coeff_eq_zero_of_natDegree_lt ((BinaryHermite.polynomial_degree v).trans_lt
      (by omega : n < i))).symm

theorem divide_spec (ξ : K) (cs : List K) :
    poly cs = C (divide ξ cs).1 + (X - C ξ) * poly (divide ξ cs).2 := by
  induction cs with
  | nil => simp [poly,divide]
  | cons c cs ih =>
    simp only [poly,divide,map_add,map_mul]
    rw [ih]
    ring

theorem remainder (ξ : K) (cs : List K) : (poly cs).eval ξ = (divide ξ cs).1 := by
  rw [divide_spec ξ cs]
  simp

theorem order_le (ξ : K) {P : K[X]} (hp : P ≠ 0) : P.rootMultiplicity ξ ≤ P.natDegree := by
  have h := natDegree_le_of_dvd (P.pow_rootMultiplicity_dvd ξ) hp
  rwa [natDegree_pow,natDegree_X_sub_C,mul_one] at h

variable [DecidableEq K]

/-- Count successive zero remainders. The bound is the degree cap, so
the count is defined even on the zero vector. -/
def count (ξ : K) : ℕ → List K → ℕ
  | 0, _ => 0
  | n+1, cs =>
    let z := divide ξ cs
    if z.1 = 0 then 1 + count ξ n z.2 else 0

theorem count_eq (ξ : K) (cs : List K) (hne : poly cs ≠ 0)
    (h : (poly cs).rootMultiplicity ξ ≤ n) :
    count ξ n cs = (poly cs).rootMultiplicity ξ := by
  induction n generalizing cs with
  | zero => exact (Nat.eq_zero_of_le_zero h).symm
  | succ n ih =>
    by_cases hz : (divide ξ cs).1 = 0
    · have hd := divide_spec ξ cs
      rw [hz, map_zero, zero_add] at hd
      have hq : poly (divide ξ cs).2 ≠ 0 := by
        intro he
        exact hne (by rw [hd,he,mul_zero])
      have he : (poly cs).rootMultiplicity ξ =
          1 + (poly (divide ξ cs).2).rootMultiplicity ξ := by
        rw [hd,rootMultiplicity_mul (hd ▸ hne),rootMultiplicity_X_sub_C_self]
      rw [count,if_pos hz,he,ih _ hq (by omega)]
    · have hroot : ¬ IsRoot (poly cs) ξ := by rwa [IsRoot.def,remainder]
      rw [count, if_neg hz, rootMultiplicity_eq_zero hroot]

def read (v : Fin (n+1) → K) (ξ : K) : ℕ :=
  count ξ n (List.ofFn v)

theorem read_eq (v : Fin (n+1) → K) (ξ : K) (hne : BinaryHermite.polynomial v ≠ 0) :
    read v ξ = (BinaryHermite.polynomial v).rootMultiplicity ξ := by
  have h : poly (List.ofFn v) ≠ 0 := by rw [poly_ofFn]; exact hne
  rw [read, count_eq ξ _ h, poly_ofFn]
  exact (order_le ξ h).trans (by rw [poly_ofFn]; exact BinaryHermite.polynomial_degree _)

end BinaryTwo.Synthetic
