import BinaryTwo.Basic
import BinaryHermite.Equations
import Mathlib.Algebra.Polynomial.Roots

/-!
# Interpolation with two polynomials

The table may have an unknown nonzero scalar. The complementary
exponents produce an explicit feasible pair. Every feasible pair
then yields two polynomials of degree at most 2ds with the same
values after the Frobenius shift on the tabulated points.
-/

noncomputable section
namespace BinaryTwo

open BinaryHermite BinaryLog.Radix Polynomial

variable {K : Type*} [Field K] {s d : ℕ} {Ω : Finset K} {R : K → K} {D A : K[X]}

/-- The true left polynomial, normalized to one at the origin. -/
def trueD (s x : ℕ) (b : Fin d → K) : K[X] :=
  powers (fun i => b i ^ s) (fun i => high s d x i + 1)

/-- The true right polynomial absorbs the reciprocal of the unknown scalar. -/
def trueA (s x : ℕ) (b : Fin d → K) (u : K) : K[X] :=
  C u⁻¹ * powers b (fun i => s - low s d x i)

/-- The auxiliary W associated to any solution. -/
def leftPoly (s x : ℕ) (b : Fin d → K) (D : K[X]) : K[X] :=
  D * powers (fun i => b i ^ s) (fun i => s - high s d x i)

/-- The auxiliary G associated to any solution. The last copy of
each factor can be written in the original order since multiplication
over all conjugates is invariant under the q-power permutation. -/
def rightPoly (s x : ℕ) (b : Fin d → K) (u : K) (A : K[X]) : K[X] :=
  C u * A * powers b (fun i => low s d x i + 1)

private theorem positive (sz : Size d s) : 0 < s := by
  have := sz.hd
  have := sz.hs
  omega

private theorem hi_lt (sz : Size d s) (x : ℕ) (i : Fin d) : high s d x i < s := by
  have hp := positive sz
  exact (Nat.div_lt_iff_lt_mul hp).mpr (Nat.mod_lt _ (Nat.mul_pos hp hp))

private theorem lo_lt (sz : Size d s) (x : ℕ) (i : Fin d) : low s d x i < s :=
  Nat.mod_lt _ (positive sz)

private theorem split_digit (s x : ℕ) (i : Fin d) :
    s * high s d x i + low s d x i = unpack (s*s) d x i :=
  Nat.div_add_mod _ _

private theorem power_bound (b : Fin d → K) (y : Fin d → ℕ) (hy : ∀ i, y i ≤ s) :
    (powers b y).natDegree ≤ d*s := by
  apply (powers_degree_le b y).trans
  have he : ∑ _i : Fin d, s = d*s := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [← he]
  exact Finset.sum_le_sum fun i _ => hy i

private theorem powers_zero (b : Fin d → K) (y : Fin d → ℕ) : (powers b y).eval 0 = 1 := by
  simp [powers,factor,eval_prod]

theorem Fits.left_ne (h : Fits d s Ω R D A) : D ≠ 0 := by
  intro hd
  have he := h.one
  rw [hd,eval_zero] at he
  exact zero_ne_one he

/-- A zero right polynomial would give too many distinct roots of D. -/
theorem Fits.right_ne (h : Fits d s Ω R D A) (hcard : d*s < Ω.card)
    (hz : ∀ z ∈ Ω, z^(s*s) = z) : A ≠ 0 := by
  intro ha
  have hi : Function.Injective (fun z : Ω => z.val^s) := by
    intro z w he
    have hf := congrArg (fun t : K => t ^ s) he
    change (z.val^s)^s = (w.val^s)^s at hf
    rw [← pow_mul,← pow_mul,hz z.val z.property,hz w.val w.property] at hf
    exact Subtype.ext hf
  apply h.left_ne
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero D hi
  · intro z
    rw [h.value _ z.property,ha,eval_zero,mul_zero]
  · rw [Fintype.card_coe]
    exact h.left.trans_lt hcard

theorem Fits.leftPoly_zero (h : Fits d s Ω R D A) (b : Fin d → K) (x : ℕ) :
    (leftPoly s x b D).eval 0 = 1 := by
  rw [leftPoly,eval_mul,h.one,powers_zero,one_mul]

theorem Fits.pair_degrees (h : Fits d s Ω R D A) (sz : Size d s)
    (b : Fin d → K) (x : ℕ) (u : K) :
    (leftPoly s x b D).natDegree ≤ 2*d*s ∧ (rightPoly s x b u A).natDegree ≤ 2*d*s := by
  rw [Nat.mul_assoc,two_mul]
  constructor
  · exact natDegree_mul_le.trans (Nat.add_le_add h.left
      (power_bound _ _ fun _ => Nat.sub_le _ _))
  · exact natDegree_mul_le.trans (Nat.add_le_add ((natDegree_C_mul_le u A).trans h.right)
      (power_bound _ _ fun i => lo_lt sz x i))

private theorem merge (b : Fin d → K) (y y' w : Fin d → ℕ)
    (he : ∀ i, y i + y' i = w i) :
    powers b y * powers b y' = powers b w := by
  rw [powers,powers,powers,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← pow_add,he]

private theorem copies (b : Fin d → K) (w : Fin d → ℕ) (k : ℕ) :
    powers b (fun i => w i + k) = powers b w * (F b)^k := by
  rw [← merge b w (fun _ => k) _ (fun _ => rfl)]
  unfold powers F
  rw [Finset.prod_pow]

variable [CharP K 2]

private theorem raised (sz : Size d s) (b : Fin d → K) (y : Fin d → ℕ) (z : K) :
    (powers (fun i => b i^s) y).eval (z^s) =
      (powers b (fun i => s * y i)).eval z := by
  obtain ⟨k,hk⟩ := sz.spow
  rw [powers,powers,eval_prod,eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [factor,eval_pow,eval_add,eval_one,eval_mul,eval_C,eval_X,pow_mul,hk,
    add_pow_char_pow,one_pow,mul_pow]

/-- The true pair proves feasibility, even when the scalar multiplying
the power table is unknown. -/
theorem fits_true (sz : Size d s) (b : Fin d → K) (x : ℕ) (u : K) (hu : u ≠ 0)
    (hR : ∀ z ∈ Ω, R z = (actual b (unpack (s*s) d x) u).eval z) :
    Fits d s Ω R (trueD s x b) (trueA s x b u) := by
  refine ⟨power_bound _ _ (fun i => hi_lt sz x i),
    (natDegree_C_mul_le _ _).trans (power_bound _ _ fun _ => Nat.sub_le _ _),powers_zero _ _,?_⟩
  intro z hz
  have he : powers b (unpack (s*s) d x) * powers b (fun i => s-low s d x i) =
      powers b (fun i => s*(high s d x i+1)) := by
    apply merge
    intro i
    have hl := lo_lt sz x i
    have hi := split_digit s x i
    rw [Nat.mul_succ]
    omega
  rw [trueD,raised sz,← he,eval_mul,hR z hz,actual,eval_mul,eval_C,trueA,eval_mul,eval_C,
    mul_mul_mul_comm u,mul_inv_cancel₀ hu,one_mul]

/-- The auxiliary equality uses the fixed value of the product
of conjugate factors. No individual factor needs to be fixed. -/
theorem Fits.poly_value (h : Fits d s Ω R D A) (sz : Size d s)
    (b : Fin d → K) (x : ℕ) (u : K)
    (hF : ∀ z ∈ Ω, (F b).eval z ^ (s*s) = (F b).eval z)
    (hR : ∀ z ∈ Ω, R z = (actual b (unpack (s*s) d x) u).eval z) :
    ∀ z ∈ Ω, (leftPoly s x b D).eval (z^s) = (rightPoly s x b u A).eval z := by
  have he : powers b (unpack (s*s) d x) * powers b (fun i => s*(s-high s d x i)) =
      powers b (fun i => low s d x i + s*s) := by
    apply merge
    intro i
    have hi := split_digit s x i
    have hm : s * high s d x i ≤ s * s := Nat.mul_le_mul_left _ (hi_lt sz x i).le
    rw [Nat.mul_sub]
    omega
  intro z hz
  rw [leftPoly,eval_mul,raised sz,h.value z hz,hR z hz,actual,eval_mul,eval_C]
  calc
    _ = u * A.eval z * (powers b (fun i => low s d x i + s*s)).eval z := by
      rw [← he,eval_mul]
      ring
    _ = _ := by
      rw [copies b (low s d x) (s*s),eval_mul,eval_pow,hF z hz,
        rightPoly,copies b (low s d x) 1,pow_one,eval_mul,eval_mul,eval_C,eval_mul]

/-- The two nonzero polynomials are ready for the trace-set
multiplicity estimate in both orientations. -/
theorem Fits.polys (h : Fits d s Ω R D A) (sz : Size d s)
    (b : Fin d → K) (x : ℕ) (u : K) (hu : u ≠ 0)
    (hcard : d*s < Ω.card) (hz : ∀ z ∈ Ω, z ^ (s*s) = z)
    (hF : ∀ z ∈ Ω, (F b).eval z ^ (s*s) = (F b).eval z)
    (hR : ∀ z ∈ Ω, R z = (actual b (unpack (s*s) d x) u).eval z) :
    leftPoly s x b D ≠ 0 ∧ rightPoly s x b u A ≠ 0 ∧
      (leftPoly s x b D).natDegree ≤ 2*d*s ∧ (rightPoly s x b u A).natDegree ≤ 2*d*s ∧
      ∀ z ∈ Ω, (leftPoly s x b D).eval (z^s) = (rightPoly s x b u A).eval z := by
  obtain ⟨hd,ha⟩ := h.pair_degrees sz b x u
  exact ⟨mul_ne_zero h.left_ne (powers_ne_zero _ _),
    mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hu) (h.right_ne hcard hz)) (powers_ne_zero _ _),
    hd,ha,h.poly_value sz b x u hF hR⟩

end BinaryTwo
