import DLog.Polyspace.FaceHeight

/-!
# Common multiples for the divided moments

Use a least common multiple for each kind of denominator. An input
denominator S clears the real and imaginary coefficients of the
quadratic. A second integer U clears integration of every univariate
monomial up to degree 2N. In dimension d, row j needs only U^d S^j j!.
-/

namespace DLog.MomentDenominator

open ModularIntegral FaceMoments Finset IntegralError

def axisDen (N : ℕ) := (range (2*N+1)).lcm fun j => j+1

theorem axisDen_dvd (N : ℕ) : axisDen N ∣ (2*N+1).factorial := by
  refine Finset.lcm_dvd fun j hj => Nat.dvd_factorial (Nat.succ_pos _) ?_
  exact mem_range.mp hj

theorem axisDen_pos (N : ℕ) : 0 < axisDen N :=
  Nat.pos_of_dvd_of_pos (axisDen_dvd _) (Nat.factorial_pos _)

theorem axisDen_clears (N j : ℕ) (hj : j ≤ 2*N) : j+1 ∣ axisDen N :=
  Finset.dvd_lcm (f := fun k => k+1) (mem_range.mpr (Nat.lt_succ_of_le hj))

def coefficientDen (p : Leaf) :=
  univ.lcm fun i => Nat.lcm (input p.A p.u p.c i).re.den (input p.A p.u p.c i).im.den

theorem coefficientDen_dvd (p : Leaf) : coefficientDen p ∣ inputDen p.A p.u p.c := by
  refine Finset.lcm_dvd fun i hi => ?_
  have h := dvd_prod_of_mem
    (fun d => (input p.A p.u p.c d).re.den * (input p.A p.u p.c d).im.den) hi
  exact (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)).trans h

theorem coefficientDen_pos (p : Leaf) : 0 < coefficientDen p :=
  Nat.pos_of_dvd_of_pos (coefficientDen_dvd p) (inputDen_pos _ _ _)

theorem clears (p : Leaf) {S : ℕ} (hs : coefficientDen p ∣ S) :
    ∃ g : MvPolynomial (Fin p.dim) Whole, MvPolynomial.map whole g =
      MvPolynomial.C (S : Exact) * polynomial p.A p.u p.c := by
  apply input_clears_of_dvd
  intro i
  have h : Nat.lcm (input p.A p.u p.c i).re.den (input p.A p.u p.c i).im.den ∣ S :=
    (Finset.dvd_lcm (f := fun t =>
      Nat.lcm (input p.A p.u p.c t).re.den (input p.A p.u p.c t).im.den) (mem_univ i)).trans hs
  exact ⟨(Nat.dvd_lcm_left _ _).trans h, (Nat.dvd_lcm_right _ _).trans h⟩

/-- Binary shifts common to every path can be included in D as well. -/
theorem row_clears (p : Leaf) {S D j : ℕ} (hs : coefficientDen p ∣ S)
    (hd : axisDen p.degree ^ p.dim ∣ D) (hj : j ≤ p.degree) :
    ((D * S^j * j.factorial : ℕ) : Exact) * moment (polynomial p.A p.u p.c) j ∈
      whole.range := by
  let q := polynomial p.A p.u p.c
  obtain ⟨g, hg⟩ := clears p hs
  have hpow : MvPolynomial.map whole (g ^ j) =
      MvPolynomial.C ((S : Exact) ^ j) * q ^ j := by
    rw [map_pow, hg, mul_pow, map_pow]
  have hdeg : (q ^ j).totalDegree ≤ 2*p.degree :=
    (MvPolynomial.totalDegree_pow q j).trans ((Nat.mul_le_mul_left j
      (polynomial_degree p.A p.u p.c)).trans (by omega))
  have h := cube_clear whole (g ^ j) _ hpow (2*p.degree) hdeg _ (axisDen_clears p.degree)
  rw [Fintype.card_fin] at h
  obtain ⟨k, rfl⟩ := hd
  have k_mem : (k : Exact) ∈ whole.range := RingHom.mem_range.mpr ⟨k, map_natCast whole k⟩
  change _ * moment q j ∈ _
  have hn : (j.factorial : Exact) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  convert whole.range.mul_mem k_mem h using 1
  simp only [Nat.cast_mul, Nat.cast_pow, moment, scaledPower, cube_C_mul]
  field_simp

/-- One common denominator for every order 0 through N. -/
def shared (p : Leaf) :=
  axisDen p.degree ^ p.dim * coefficientDen p ^ p.degree * p.degree.factorial

theorem shared_pos (p : Leaf) : 0 < shared p :=
  Nat.mul_pos (Nat.mul_pos (pow_pos (axisDen_pos _) _) (pow_pos (coefficientDen_pos _) _))
    (Nat.factorial_pos _)

theorem shared_clears (p : Leaf) {j : ℕ} (hj : j ≤ p.degree) :
    (shared p : Exact) * moment (polynomial p.A p.u p.c) j ∈ whole.range := by
  have h := row_clears p (dvd_refl _) (dvd_refl _) hj
  have hd : axisDen p.degree ^ p.dim * coefficientDen p ^ j * j.factorial ∣ shared p :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ hj))
      (Nat.factorial_dvd_factorial hj)
  obtain ⟨k, hk⟩ := hd
  rw [hk, Nat.cast_mul _ k, mul_comm _ (k : Exact), mul_assoc]
  exact whole.range.mul_mem (RingHom.mem_range.mpr ⟨k, map_natCast whole k⟩) h

/-- The lcm denominator divides the one used for the single Taylor sum. -/
theorem shared_dvd (p : Leaf) :
    shared p ∣ denominator (inputDen p.A p.u p.c) p.degree (Fintype.card (Fin p.dim)) := by
  rw [Fintype.card_fin, shared, mul_assoc, mul_comm, denominator]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (coefficientDen_dvd p) _)
    (dvd_refl _)) (pow_dvd_pow_of_dvd (axisDen_dvd _) _)

theorem shared_le (p : Leaf) :
    shared p ≤ denominator (inputDen p.A p.u p.c) p.degree (Fintype.card (Fin p.dim)) :=
  Nat.le_of_dvd (denominator_pos (inputDen_pos _ _ _) _ _) (shared_dvd p)

end DLog.MomentDenominator
