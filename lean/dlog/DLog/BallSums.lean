import DLog.BallPhase

/-!
# Signed rational phases for the positive frequencies

A task contains the numerical data for a ball and an integer interval box.
Only its mathematical target involves real or complex numbers. The offset
of the lifted monomial contributes to the linear term after summing the
coefficient matrix down each column.
-/

namespace DLog.BallPhase

open Finset Matrix
open DLog.BallCRT (Query)
open DLog.IntegerBall (ball)
open DLog.FiniteField (radix)
open DLog.DigitPhase (start sideLength)

variable {k d r p W : ℕ}

def castDigits (y : Fin d → ℕ) : Fin d → ℤ := fun j => y j

theorem castDigits_injective : Function.Injective (castDigits (d := d)) := by
  intro x y h
  funext j
  exact Int.ofNat_injective (congrFun h j)

def turn (A : Matrix (Fin k) (Fin d) ℚ) (c : Fin d → ℚ)
    (x : Fin k → ℤ) (y : Fin d → ℤ) : ℚ :=
  let X := fun i => (x i : ℚ)
  let Y := fun j => (y j : ℚ)
  X ⬝ᵥ A *ᵥ Y + c ⬝ᵥ Y

/-- The character is periodic for signed numerators. -/
theorem term_of_int_modEq {q t a : ℕ} {u : ℤ} (hq : 0 < q)
    (h : ((t * a : ℕ) : ℤ) ≡ u [ZMOD (q : ℤ)]) :
    Fourier.term q a 0 t = Complex.exp (2 * Real.pi * Complex.I * ((u : ℂ) / q)) := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp h
  have hu : (u : ℂ) = ((t * a : ℕ) : ℂ) + (q : ℂ) * m := by
    exact_mod_cast (show u = ((t * a : ℕ) : ℤ) + (q : ℤ) * m by omega)
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Auxiliary.term_of_modEq hq (Nat.ModEq.refl (t * a)), hu,
    show 2 * Real.pi * Complex.I * ((((t * a : ℕ) : ℂ) + (q : ℂ) * m) / q) =
      2 * Real.pi * Complex.I * (((t * a : ℕ) : ℂ) / q) +
      (m : ℂ) * (2 * Real.pi * Complex.I) by field_simp,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

namespace Data

variable (D : Data k d r)

/-- Absorb the shift in the linear coefficients before frequency reduction. -/
theorem exponent_signed (x : Fin k → ℤ) (y : Fin d → ℕ)
    (hx : ∀ i, (x i).natAbs ≤ W) :
    (D.exponent W x y : ℤ) =
      (∑ i, ∑ j, (D.A i j : ℤ) * (x i * y j)) + ∑ j, (D.linearLog W j : ℤ) * y j := by
  simp only [exponent, linearLog, Nat.cast_add, Nat.cast_sum, Nat.cast_mul,
    BallLift.shifted_cast (hx _), mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
  have h : (∑ i, ∑ j, (D.A i j : ℤ) * ((W : ℤ) * y j)) =
      ∑ j, ∑ i, (W : ℤ) * D.A i j * y j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    ring
  rw [h]
  abel

def numerator (W t : ℕ) (x : Fin k → ℤ) (y : Fin d → ℕ) : ℤ :=
  (∑ i, ∑ j, ((t * D.A i j % (r - 1) : ℕ) : ℤ) * (x i * y j)) +
    ∑ j, ((t * D.linearLog W j % (r - 1) : ℕ) : ℤ) * y j

theorem numerator_mod (t : ℕ) (x : Fin k → ℤ) (y : Fin d → ℕ)
    (hx : ∀ i, (x i).natAbs ≤ W) :
    ((t * D.exponent W x y : ℕ) : ℤ) ≡ D.numerator W t x y [ZMOD ((r - 1 : ℕ) : ℤ)] := by
  rw [Nat.cast_mul, D.exponent_signed x y hx]
  simp only [numerator, mul_add, mul_sum]
  apply Int.ModEq.add
  · refine Int.ModEq.sum fun i _ => Int.ModEq.sum fun j _ => ?_
    rw [← mul_assoc, ← Nat.cast_mul]
    exact (Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _).symm).mul_right _
  · refine Int.ModEq.sum fun j _ => ?_
    rw [← mul_assoc, ← Nat.cast_mul]
    exact (Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _).symm).mul_right _

theorem turn_eq (W t : ℕ) (x : Fin k → ℤ) (y : Fin d → ℕ) :
    turn (D.matrix t) (D.vector W t) x (castDigits y) =
      (D.numerator W t x y : ℚ) / ((r - 1 : ℕ) : ℚ) := by
  simp only [turn, matrix, vector, castDigits, Matrix.of_apply, mulVec, dotProduct,
    Auxiliary.reduced, numerator, Int.cast_add, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, add_div, sum_div, mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  · refine sum_congr rfl fun j _ => ?_
    ring

theorem term_turn [Fact r.Prime] (t : ℕ) (x : Fin k → ℤ) (y : Fin d → ℕ)
    (hx : ∀ i, (x i).natAbs ≤ W) :
    Fourier.term (r - 1) (D.exponent W x y) 0 t =
      Complex.exp (2 * Real.pi * Complex.I *
        (turn (D.matrix t) (D.vector W t) x (castDigits y) : ℂ)) := by
  rw [D.turn_eq, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  exact term_of_int_modEq (Auxiliary.order_pos r) (D.numerator_mod t x y hx)

end Data

/-! ## The numerical input of a single positive frequency -/

/-- Every field is rational or integral. The two dimensions need not agree. -/
structure Task where
  k : ℕ
  d : ℕ
  N : ℕ
  b : ℕ
  z : Fin d → ℤ
  L : Fin d → ℕ
  A : Matrix (Fin k) (Fin d) ℚ
  c : Fin d → ℚ

abbrev Data.task (D : Data k d r) (p W N : ℕ) (j : Fin d) (t : ℕ) : Task :=
  { k := k, d := d, N := N, b := Auxiliary.bits p r
    z := start (radix p d) (p - 1) j
    L := sideLength (radix p d) (p - 1) j
    A := D.matrix t, c := D.vector W t }

namespace Task

variable (T : Task)

def filterBox : Finset (Fin T.d → ℤ) :=
  Fintype.piFinset fun j => ExactBall.integerInterval (T.z j) (T.z j + T.L j - 1)

theorem filterBox_eq :
    T.filterBox = Fintype.piFinset (fun j => Boundary.interval (T.z j) (T.L j)) := by
  unfold filterBox
  congr 1
  funext j
  ext x
  rw [ExactBall.integerInterval_eq, mem_Icc, Boundary.interval, mem_Ico]
  omega

def domain : Finset ((Fin T.k → ℤ) × (Fin T.d → ℤ)) :=
  ball T.k T.N ×ˢ T.filterBox

theorem volume : T.filterBox.card = ∏ j, T.L j := by
  rw [filterBox_eq, Fintype.card_piFinset]
  exact prod_congr rfl fun j _ => Boundary.card_interval _ _

noncomputable def target : ℂ :=
  ∑ z ∈ T.domain, Complex.exp (2 * Real.pi * Complex.I * (turn T.A T.c z.1 z.2 : ℂ))

/-- Equivalent expression in the real phase convention of the Gaussian windows. -/
theorem target_eq_phase :
    T.target = ∑ x ∈ ball T.k T.N,
      ∑ y ∈ Fintype.piFinset (fun j => Boundary.interval (T.z j) (T.L j)),
        WindowTheta.phase (T.A.map (Rat.cast : ℚ → ℝ)) (fun j => (T.c j : ℝ)) (Fin.append x y) := by
  rw [target, domain, filterBox_eq, sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [WindowTheta.phase_append]
  simp [turn, Poisson.e, dotProduct, mulVec]

/-- The domain and coefficient bounds needed by a positive-frequency evaluator. -/
structure Valid : Prop where
  bits : 1 ≤ T.b
  dim : 0 < T.k
  digits : 0 < T.d
  radius : 0 < T.N
  corners : ∀ j, 0 ≤ T.z j
  lengths : ∀ j, 0 < T.L j
  entries : ∀ i j, T.A i j ∈ Set.Ico (0 : ℚ) 1
  linear : ∀ j, T.c j ∈ Set.Ico (0 : ℚ) 1
  lattice : (ball T.k T.N).card ≤ 2 ^ T.b
  box : T.filterBox.card ≤ 2 ^ T.b

theorem Valid.size {T : Task} (hv : T.Valid) : T.domain.card ≤ 2 ^ (2 * T.b) := by
  rw [domain, card_product, two_mul, pow_add]
  exact Nat.mul_le_mul hv.lattice hv.box

end Task

namespace Data

variable (D : Data k d r)

theorem image_ys (p W N : ℕ) (j : Fin d) (t : ℕ) :
    (ys p j).image castDigits = (D.task p W N j t).filterBox := by
  rw [Task.filterBox_eq]
  dsimp only [task]
  ext z
  rw [mem_image, Fintype.mem_piFinset]
  simp only [DigitPhase.sideLength_eq, DigitPhase.side_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩ i
    exact ⟨Int.natCast_nonneg _, by simpa [castDigits] using Fintype.mem_piFinset.mp hv i⟩
  · intro hz
    exact ⟨fun i => (z i).toNat, Fintype.mem_piFinset.mpr (fun i => (hz i).2),
      funext fun i => Int.toNat_of_nonneg (hz i).1⟩

theorem card_filterBox (p W N : ℕ) (j : Fin d) (t : ℕ) :
    (D.task p W N j t).filterBox.card = (ys p j).card := by
  rw [← D.image_ys]
  exact card_image_of_injective _ castDigits_injective

/-- The supplied matrix and vector realize exactly the required phase sum
over the ball and a single digit box. -/
theorem target_eq [Fact r.Prime] (Q : Query p) (D : Data Q.k Q.d r)
    (hf : Q.Fits) (j : Fin Q.d) (t : ℕ) :
    (D.task p Q.W Q.N j t).target =
      Fourier.boxTransform (points Q j) (fun z => D.exponent Q.W z.1 z.2) (r - 1) t := by
  rw [Task.target, Task.domain, ← D.image_ys, Fourier.boxTransform,
    Fourier.innerSum, points]
  dsimp only [task]
  rw [sum_product, sum_product]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_image castDigits_injective.injOn]
  exact sum_congr rfl fun y _ => (D.term_turn t x y (Q.coord hf hx)).symm

theorem task_valid [Fact p.Prime] [Fact r.Prime] (Q : Query p) (D : Data Q.k Q.d r)
    (hf : Q.Fits) (hk : 0 < Q.k) (hN : 0 < Q.N) {j : Fin Q.d} (hj : j ∈ active p Q.d) (t : ℕ) :
    (D.task p Q.W Q.N j t).Valid := by
  have hp := (Auxiliary.bits_bounds p r).2.1
  refine ⟨(Auxiliary.bits_bounds p r).1, hk, hf.digits, hN, ?_, ?_,
    D.matrix_mem t, D.vector_mem Q.W t, hf.card.le.trans hp, ?_⟩
  · intro i
    simp only [start]
    split <;> omega
  · intro i
    obtain ⟨y, hy⟩ := (mem_active p j).mp hj
    change 0 < sideLength (radix p Q.d) (p - 1) j i
    rw [DigitPhase.sideLength_eq]
    exact card_pos.mpr ⟨y i, Fintype.mem_piFinset.mp hy i⟩
  · rw [D.card_filterBox]
    exact (card_ys hf.digits j).trans ((Nat.sub_le p 1).trans hp)

end Data
end DLog.BallPhase
