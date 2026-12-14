import BinaryCM.PolyComp
import BinaryCM.Path
import BinaryCM.Coeff
import Mathlib.Algebra.Polynomial.Monic

/-!
# Horizontal maps along a path of lattices

Each inclusion of index two gives a homogeneous pair of degree two.
The linear changes at the two ends put the source and target in the same
horizontal coordinate and restore the weight-two normalization.
-/

noncomputable section
namespace BinaryCM

open Polynomial

variable {K : Type*} [Field K]

/-- The map sending `r * t + b` to `t`. -/
private def linearPair (r b : K) : Pair K :=
  ⟨X - C b, C r⟩

private lemma linearPair_good (r b : K) : (linearPair r b).Good 1 r := by
  exact ⟨monic_X_sub_C b, natDegree_X_sub_C b, by simp [linearPair], by simp [linearPair]⟩

private lemma linearPair_free {r : K} (hr : r ≠ 0) (b : K) : (linearPair r b).Free 1 := by
  rintro ⟨u, v⟩ huv he
  simp [Pair.ev, homogen, linearPair, Finset.sum_range_succ, coeff_C, coeff_X] at he
  have hv : v = 0 := he.2.resolve_left hr
  have hu : u = 0 := by simpa [hv] using he.1
  exact huv (Prod.ext hu hv)

private lemma linearPair_eval (r b s t : K) (h : s = r * t + b) :
    (linearPair r b).p.eval s = t * (linearPair r b).d.eval s := by
  simp [linearPair, h, mul_comm]

/-- The index-two formula `t ↦ t + c / (t - h)` in monic form. -/
private def stepPair (h c : K) : Pair K :=
  ⟨X * (X - C h) + C c, X - C h⟩

private lemma stepPair_good (h c : K) : (stepPair h c).Good 2 1 := by
  refine ⟨(monic_X.mul (monic_X_sub_C h)).add_of_left ?_, ?_, ?_, ?_⟩
  · apply degree_lt_degree
    simp [natDegree_mul X_ne_zero (X_sub_C_ne_zero h)]
  · simp [stepPair, natDegree_mul X_ne_zero (X_sub_C_ne_zero h)]
  · simp [stepPair]
  · simp [stepPair]

private lemma stepPair_free (h : K) {c : K} (hc : c ≠ 0) : (stepPair h c).Free 2 := by
  rintro ⟨u, v⟩ huv he
  simp [Pair.ev, homogen, stepPair, Finset.sum_range_succ, coeff_C, coeff_X, coeff_X_mul] at he
  have hv : v = 0 := by
    have hev : c * v ^ 3 = 0 := by linear_combination v * he.1 - u * he.2
    simpa [hc] using hev
  have hu : u = 0 := by simpa [hv] using he.1
  exact huv (Prod.ext hu hv)

private lemma stepPair_eval (h c t : K) (ht : t ≠ h) :
    (stepPair h c).p.eval t = (t + c / (t - h)) * (stepPair h c).d.eval t := by
  simp only [stepPair, eval_add, eval_mul, eval_sub, eval_X, eval_C]
  rw [add_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr ht)]

/-- Composition preserves the affine graph equations by homogeneity. -/
private lemma composePairs {F G : Pair K} {n m : ℕ} {h k : K}
    (hF : F.Good n h) (fF : F.Free n) (hG : G.Good m k) (fG : G.Free m) :
    ∃ H : Pair K, H.Good (n * m) (h * k) ∧ H.Free (n * m) ∧
      ∀ {r s t : K}, G.p.eval r = s * G.d.eval r → F.p.eval s = t * F.d.eval s →
        H.p.eval r = t * H.d.eval r := by
  refine ⟨F.comp G n, hF.comp hG, fF.comp fG hF hG, ?_⟩
  intro r s t eG eF
  have hv : G.ev m (r, 1) = G.d.eval r • (s, 1) := by
    rw [hG.ev_one, eG]
    simp [mul_comm]
  have he := hF.ev_comp hG (r, 1)
  rw [(hF.comp hG).ev_one, hv, Pair.ev_smul, hF.ev_one, eF] at he
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at he
  rw [he.1, he.2, mul_left_comm]

variable {L : PeriodPair} {μ : ℂ} {e : ℕ}

/-- From the transformed coordinate on the initial lattice to the original
coordinate at stage `i`. The leading denominator coefficient stays equal to `u`. -/
private lemma Path.map_to_stage (P : Path L μ e) (u b : ℂ) (hu : u ≠ 0)
    (i : ℕ) (hi : i ≤ e) :
    ∃ F : Pair ℂ, F.Good (2 ^ i) u ∧ F.Free (2 ^ i) ∧
      ∀ z : ℂ, z ∉ (P.lat i).lattice →
        F.p.eval (u * x L z + b) = x (P.lat i) z * F.d.eval (u * x L z + b) := by
  induction i with
  | zero =>
    rw [pow_zero, P.start]
    exact ⟨linearPair u b, linearPair_good u b, linearPair_free hu b,
      fun z _ ↦ linearPair_eval u b _ (x L z) rfl⟩
  | succ i ih =>
    obtain ⟨T, hs⟩ := P.forward i hi
    obtain ⟨G, hG, fG, eG⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨H, hH, fH, eH⟩ :=
      composePairs (stepPair_good (x (P.lat i) T) _) (stepPair_free _ hs.c_ne) hG fG
    rw [one_mul] at hH
    rw [pow_succ']
    refine ⟨H, hH, fH, ?_⟩
    intro z hz
    apply eH (eG z (hs.notMem_left hz))
    rw [hs.x_eq hz]
    exact stepPair_eval _ _ _ (hs.x_ne hz)

/-- A base-point-free homogeneous pair representing multiplication by `μ`
in the coordinate `u * x + b`. -/
theorem Path.exists_map (P : Path L μ e) (u b : ℂ) (hu : u ≠ 0) :
    ∃ F : Pair ℂ, F.Good (2 ^ e) (μ ^ 2) ∧ F.Free (2 ^ e) ∧
      ∀ z : ℂ, z ∉ L.lattice → μ * z ∉ L.lattice →
        F.p.eval (u * x L z + b) = (u * x L (μ * z) + b) * F.d.eval (u * x L z + b) := by
  obtain ⟨G, hG, fG, eG⟩ := P.map_to_stage u b hu e le_rfl
  let r := μ ^ 2 / u
  have hr : r ≠ 0 := div_ne_zero (pow_ne_zero 2 P.stop.1) hu
  have hru : r * u = μ ^ 2 := div_mul_cancel₀ _ hu
  obtain ⟨F, hF, fF, eF⟩ := composePairs (linearPair_good r (-(r * b)))
    (linearPair_free hr _) hG fG
  rw [one_mul, hru] at hF
  rw [one_mul] at fF
  refine ⟨F, hF, fF, ?_⟩
  intro z _ hz
  apply eF (eG z ((P.stop.2 z).not.mpr hz))
  apply linearPair_eval
  rw [P.stop.x_eq, mul_add, ← mul_assoc, hru, add_neg_cancel_right]

end BinaryCM
