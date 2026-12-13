import DLog.Box
import DLog.Precision

/-!
# Applying the precision estimate to discrete boxes

The identity relating a Gaussian expansion after the lattice transformations
to the original window sum is an explicit input to the final theorem.
-/

namespace DLog.Precision

open Finset Real

noncomputable section

variable {b D J : ℕ} {R : ℝ}

/-- The window contribution comes from the concrete Gaussian construction. -/
theorem box_output_error_lt {ι : Type*} {κ : ι → Type*} {E : Expansion ι κ}
    (hb : 4 ≤ b) (hD : D ≤ 2 * b) (hJ : 0 < J)
    (hcut : 64 * b < 2 ^ J * Box.basePrecision b)
    (z : Fin D → ℤ) (L : Fin D → ℕ) (hL : ∀ i, 0 < L i) (hmax : ∀ i, L i ≤ 2 ^ b)
    (hvol : ∏ i, L i ≤ 2 ^ (2 * b)) (phase : (Fin D → ℤ) → ℂ)
    (hp : ∀ x, ‖phase x‖ ≤ 1)
    (hR : R ^ 2 = 64 * (bits b D : ℝ)) (h : E.Estimates D (bits b D) R)
    (hidentity : E.window = ∑' x, phase x * Box.weight b J z L x) :
    ‖E.output (bits b D) -
      ∑ x ∈ Fintype.piFinset (fun i => Boundary.interval (z i) (L i)), phase x‖ <
      (1 / 2 : ℝ) ^ (20 * b) := by
  refine h.output_error_lt (by omega : 0 < b) (base_le_bits b D) hR (dimension_bound hD) ?_
  rw [hidentity]
  exact (Box.sum_error hb hD hJ hcut z L hL hmax hvol phase hp).2

section Lattice

open DLog.Enumeration

theorem energy_nonneg (center : List ℤ → ℝ) (s : List ℝ) (z : List ℤ) (p : Coeff s) :
    0 ≤ energy center s z p := by
  induction s generalizing z with
  | nil => exact le_rfl
  | cons h t ih =>
    obtain ⟨i, p⟩ := p
    rw [energy]
    exact add_nonneg (sq_nonneg _) (ih _ _)

/-- The Gaussian mass is finite. On a closed ball each Gaussian value
exceeds a common strictly positive lower bound, so the ball is finite. -/
theorem finite_ball (center : List ℤ → ℝ) {s : List ℝ} (hs : ∀ x ∈ s, 0 < x) (R : ℝ) :
    {p : Coeff s | energy center s [] p ≤ R ^ 2}.Finite := by
  have hg : Summable (fun p : Coeff s => exp (-π * energy center s [] p)) := by
    simpa only [weight, one_pow, div_one] using
      (gaussian_mass_le Box.gaussianMass zero_lt_one center hs []).1
  have hf := Filter.eventually_cofinite.mp
    (hg.tendsto_cofinite_zero.eventually_lt_const (exp_pos (-π * R ^ 2)))
  refine hf.subset (fun p hp => not_lt_of_ge ?_)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr pi_pos.le))

def ball (center : List ℤ → ℝ) {s : List ℝ} (hs : ∀ x ∈ s, 0 < x) (R : ℝ) :
    Finset (Coeff s) := (finite_ball center hs R).toFinset

theorem mem_ball (center : List ℤ → ℝ) {s : List ℝ} (hs : ∀ x ∈ s, 0 < x) (R : ℝ)
    (p : Coeff s) : p ∈ ball center hs R ↔ energy center s [] p ≤ R ^ 2 :=
  Set.Finite.mem_toFinset _

variable {A : Type*} {G : Reduction A} {a : A} {n : ℕ} {u v : List ℝ}

/-- Budget for all nodes in an admissible enumeration tree. -/
theorem visits_le (run : Run G a n u v) (hd : (G.input a).length = D)
    (hD : 1 ≤ D) (hDb : D ≤ 2 * b) (hR : 0 ≤ R) (hr : R ^ 2 = 64 * (bits b D : ℝ))
    {choices : List ℤ → Finset ℤ} (hw : InBall choices (v ++ dual u).reverse [] (-(R ^ 2))) :
    visits choices (v ++ dual u).reverse [] ≤ 2 ^ (4 * bits b D) := by
  have h := (run.weighted_visits_le Box.gaussianMass hd hD hR hw).trans (nodes_le hD hDb hr)
  exact_mod_cast h

/-- Count all lattice points in the ball directly, without having to
identify them with the leaves of a particular enumeration tree. -/
theorem ball_card_le (run : Run G a n u v) (hd : (G.input a).length = D)
    (hD : 1 ≤ D) (hDb : D ≤ 2 * b) (hR : 0 ≤ R) (hr : R ^ 2 = 64 * (bits b D : ℝ))
    (center : List ℤ → ℝ) :
    (ball center run.order.2 R).card ≤ 2 ^ (4 * bits b D) := by
  let θ := max (√D) (R / √D)
  let s := ball center run.order.2 R
  let E := energy center (v ++ dual u).reverse []
  have hs : √D ≤ θ := le_max_left _ _
  have ht : 1 ≤ θ := (one_le_sqrt.mpr (by exact_mod_cast hD)).trans hs
  have ht₀ := zero_lt_one.trans_le ht
  have hw := root_weight_le hD hR ht (le_max_right _ _)
  obtain ⟨hsm, hmass⟩ := gaussian_mass_le Box.gaussianMass ht₀ center run.order.2 []
  have hf := run.factors_le hd ht (sqrt_le_iff.mp hs).2
  have he : factors θ (v ++ dual u).reverse = factors θ (v ++ dual u) := by
    simp only [factors, List.map_reverse, List.prod_reverse]
  rw [he] at hmass
  have hsum : ∑ p ∈ s, weight θ (E p) ≤ (2 * θ) ^ D :=
    (hsm.sum_le_tsum s (fun _ _ => (exp_pos _).le)).trans (hmass.trans hf)
  have hle : (s.card : ℝ) ≤ 2 ^ (4 * bits b D) := by
    calc
      _ = ∑ _p ∈ s, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ s, weight θ (-(R ^ 2)) * weight θ (E p) := by
        refine sum_le_sum fun p hp => ?_
        have he' : E p ≤ R ^ 2 := (mem_ball center run.order.2 R p).mp hp
        rw [weight, weight, ← exp_add, ← exp_zero, exp_le_exp, ← add_div]
        apply div_nonneg _ (sq_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_left he' pi_pos.le]
      _ ≤ exp (π * D) * (2 * θ) ^ D := by
        rw [← mul_sum]
        exact mul_le_mul hw hsum (sum_nonneg fun _ _ => (exp_pos _).le) (exp_pos _).le
      _ ≤ ((D : ℝ) + 1) * exp (π * D) * (2 * θ) ^ D :=
        mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (exp_pos _).le (by simp)) (by positivity)
      _ ≤ _ := nodes_le hD hDb hr
  exact_mod_cast hle

/-- The infinite retained sum from `Run.phase_tail_le` is exactly the
finite sum used by the precision estimates. -/
theorem finite_tail_le (run : Run G a n u v) (hd : (G.input a).length = D)
    (hD : 2 ≤ D) (center : List ℤ → ℝ) (R : ℝ)
    (phase : Coeff (v ++ dual u).reverse → ℂ) (hp : ∀ p, ‖phase p‖ ≤ 1) :
    let E := energy center (v ++ dual u).reverse []
    let f := fun p => (exp (-π * E p) : ℂ) * phase p
    ‖(∑' p, f p) - ∑ p ∈ ball center run.order.2 R, f p‖ ≤
      exp (-π * R ^ 2 / 2) * (2 * √D) ^ D := by
  intro E f
  let kept := fun p => if E p ≤ R ^ 2 then f p else 0
  have he : (∑' p, kept p) = ∑ p ∈ ball center run.order.2 R, f p := by
    rw [tsum_eq_sum (s := ball center run.order.2 R)]
    · exact sum_congr rfl fun p hp => if_pos ((mem_ball center run.order.2 R p).mp hp)
    · exact fun p hp => if_neg (mt (mem_ball center run.order.2 R p).mpr hp)
  rw [← he]
  exact (run.phase_tail_le Box.gaussianMass hd hD center R hp).2.2

/-- Data for one transformed Gaussian product. Each product may use its
own reduction, shift, phase, and approximate factors. -/
structure LatticeData (D : ℕ) where
  space : Type*
  reduction : Reduction space
  input : space
  steps : ℕ
  left : List ℝ
  right : List ℝ
  run : Run reduction input steps left right
  dim : (reduction.input input).length = D
  center : List ℤ → ℝ
  det : ℂ
  recip : ℂ
  phase : Coeff (right ++ dual left).reverse → ℂ
  recipApprox : ℂ
  gaussApprox : Coeff (right ++ dual left).reverse → ℂ
  phaseApprox : Coeff (right ++ dual left).reverse → ℂ

namespace LatticeData

variable (Z : LatticeData D)

abbrev Point := Coeff (Z.right ++ dual Z.left).reverse

def points (R : ℝ) : Finset Z.Point := ball Z.center Z.run.order.2 R

def gauss (p : Z.Point) : ℂ :=
  (exp (-π * energy Z.center (Z.right ++ dual Z.left).reverse [] p) : ℂ)

def full : ℂ := ∑' p, Z.gauss p * Z.phase p

def value : ℂ := Z.det * Z.recip * Z.full

theorem gauss_le (p : Z.Point) : ‖Z.gauss p‖ ≤ 1 := by
  rw [gauss, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (energy_nonneg _ _ _ _)

/-- Hypotheses on a single transformed product. The counting and tail
bounds are consequences of its reduction and are proved separately. -/
structure Accuracy (ℓ : ℕ) (R : ℝ) : Prop where
  phase_le : ∀ p, ‖Z.phase p‖ ≤ 1
  det_le : ‖Z.det‖ ≤ 2 ^ (2 * ℓ)
  recip_le : ‖Z.recip‖ ≤ 2 ^ (4 * ℓ)
  recip_error : ‖Z.recip - Z.recipApprox‖ ≤ eps (128 * ℓ)
  gauss_error : ∀ p ∈ Z.points R, ‖Z.gauss p - Z.gaussApprox p‖ ≤ eps (128 * ℓ)
  phase_error : ∀ p ∈ Z.points R, ‖Z.phase p - Z.phaseApprox p‖ ≤ eps (128 * ℓ)

end LatticeData

variable {ι : Type*}

/-- Expand into the actual closed balls of all transformed lattices. -/
def latticeExpansion (s : Finset ι) (w : ι → ℂ) (Z : ι → LatticeData D) (R : ℝ) :
    Expansion ι (fun i => (Z i).Point) where
  products := s
  points i := (Z i).points R
  weight := w
  det i := (Z i).det
  recip i := (Z i).recip
  full i := (Z i).full
  gauss i := (Z i).gauss
  phase i := (Z i).phase
  recipApprox i := (Z i).recipApprox
  gaussApprox i := (Z i).gaussApprox
  phaseApprox i := (Z i).phaseApprox

theorem lattice_window (s : Finset ι) (w : ι → ℂ) (Z : ι → LatticeData D) (R : ℝ) :
    (latticeExpansion s w Z R).window = ∑ i ∈ s, w i * (Z i).value := by
  simp only [Expansion.window, latticeExpansion, LatticeData.value, mul_assoc]

theorem lattice_estimates (hD : 2 ≤ D) (hDb : D ≤ 2 * b)
    (hR : 0 ≤ R) (hr : R ^ 2 = 64 * (bits b D : ℝ))
    (s : Finset ι) (w : ι → ℂ) (Z : ι → LatticeData D)
    (hc : s.card ≤ 2 ^ (3 * bits b D))
    (hw : ∑ i ∈ s, ‖w i‖ ≤ 2 ^ (3 * bits b D))
    (hz : ∀ i ∈ s, (Z i).Accuracy (bits b D) R) :
    (latticeExpansion s w Z R).Estimates D (bits b D) R where
  products_le := hc
  points_le i _ := ball_card_le (Z i).run (Z i).dim (by omega) hDb hR hr (Z i).center
  weights_le := hw
  det_le i hi := (hz i hi).det_le
  recip_le i hi := (hz i hi).recip_le
  tail_le i hi := finite_tail_le (Z i).run (Z i).dim hD (Z i).center R (Z i).phase
    (hz i hi).phase_le
  gauss_le i _ p _ := (Z i).gauss_le p
  phase_le i hi p _ := (hz i hi).phase_le p
  recip_error i hi := (hz i hi).recip_error
  gauss_error i hi := (hz i hi).gauss_error
  phase_error i hi := (hz i hi).phase_error

end Lattice

end

end DLog.Precision
