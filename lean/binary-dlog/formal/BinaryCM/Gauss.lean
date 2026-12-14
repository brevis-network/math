import BinaryCM.Dup
import BinaryCM.PolyBasic
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.Roots

/-! Integrality of a homogeneous pair commuting with duplication. -/

namespace BinaryCM.Pair

open IsLocalRing Polynomial

variable {K : Type*} [Field K] {R : ValuationSubring K}

private theorem lift_coeffs {p : K[X]} (hp : ∀ i, p.coeff i ∈ R) :
    ∃ q : R[X], q.map R.subtype = p :=
  (mem_map_range R.subtype (p := p)).mpr fun i => ⟨⟨_, hp i⟩, rfl⟩

private theorem normalized_ne_zero {p : K[X]} {q : R[X]} {r : K} (hr : r ≠ 0)
    (hrp : r ∈ Set.range p.coeff) (hq : q.map R.subtype = C r⁻¹ * p) :
    q.map (residue R) ≠ 0 := by
  obtain ⟨i, hi⟩ := hrp
  have hqi : q.coeff i = 1 := by
    apply R.subtype_injective
    rw [← coeff_map, hq, coeff_C_mul, hi, inv_mul_cancel₀ hr, map_one]
  intro h0
  apply one_ne_zero (α := ResidueField R)
  rw [← map_one (residue R), ← hqi, ← coeff_map, h0, coeff_zero]

/-- If the pair does not already lift, dividing by a largest coefficient gives a
pair with nonzero reduction. The scaling factor reduces to zero. -/
private theorem lift_or_normalize (R : ValuationSubring K) (F : Pair K) :
    (∃ P : Pair R, P.map R.subtype = F) ∨
    ∃ (s : R) (P : Pair R), residue R s = 0 ∧
      P.p.map R.subtype = C (s : K) * F.p ∧ P.d.map R.subtype = C (s : K) * F.d ∧
      (P.p.map (residue R) ≠ 0 ∨ P.d.map (residue R) ≠ 0) := by
  obtain ⟨r, hr, hmax⟩ := Set.exists_max_image (Set.range F.p.coeff ∪ Set.range F.d.coeff)
    R.valuation (F.p.finite_range_coeff.union F.d.finite_range_coeff) ⟨_, Or.inl ⟨0, rfl⟩⟩
  have hmp (i : ℕ) := hmax (F.p.coeff i) (Or.inl ⟨i, rfl⟩)
  have hmd (i : ℕ) := hmax (F.d.coeff i) (Or.inr ⟨i, rfl⟩)
  rcases le_or_gt (R.valuation r) 1 with h | h
  · obtain ⟨p, hp⟩ := lift_coeffs (p := F.p) fun i => R.mem_of_valuation_le_one _ ((hmp i).trans h)
    obtain ⟨d, hd⟩ := lift_coeffs (p := F.d) fun i => R.mem_of_valuation_le_one _ ((hmd i).trans h)
    exact Or.inl ⟨⟨p, d⟩, by simp only [map, hp, hd]⟩
  · have hrpos := zero_lt_one.trans h
    have hr0 : r ≠ 0 := R.valuation.ne_zero_iff.mp hrpos.ne'
    have hri : R.valuation r⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    let s : R := ⟨r⁻¹, R.mem_of_valuation_le_one _ hri.le⟩
    have hs : residue R s = 0 := (residue_eq_zero_iff _).mpr ((R.valuation_lt_one_iff s).mpr hri)
    have lift (p : K[X]) (hp : ∀ i, R.valuation (p.coeff i) ≤ R.valuation r) :
        ∃ q : R[X], q.map R.subtype = C r⁻¹ * p := by
      apply lift_coeffs
      intro i
      rw [coeff_C_mul, ← R.valuation_le_one_iff, map_mul, map_inv₀]
      exact (inv_mul_le_one₀ hrpos).mpr (hp i)
    obtain ⟨p, hp⟩ := lift F.p hmp
    obtain ⟨d, hd⟩ := lift F.d hmd
    refine Or.inr ⟨s, ⟨p, d⟩, hs, hp, hd, ?_⟩
    exact Or.imp (fun h => normalized_ne_zero hr0 h hp) (fun h => normalized_ne_zero hr0 h hd) hr

private theorem map_prod_smul {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (c : A) (v : A × A) :
    Prod.map f f (c • v) = f c • Prod.map f f v := by
  ext <;> simp

variable {F : Pair K} {P : Pair R} {s a h : R} {n : ℕ}

private theorem eval_scaled (hp : P.p.map R.subtype = C (s : K) * F.p)
    (hd : P.d.map R.subtype = C (s : K) * F.d) (n : ℕ) (v : R × R) :
    Prod.map R.subtype R.subtype (P.ev n v) =
      (s : K) • F.ev n (Prod.map R.subtype R.subtype v) := by
  refine (P.ev_map R.subtype n v).symm.trans ?_
  simp only [ev, map, hp, hd, homogen_C_mul]
  rfl

/-- Homogeneity of duplication, of degree four, contributes three extra
powers of the normalization factor on one side of the commutation law. -/
private theorem scaled_commutes (hc : F.Commutes n (a : K))
    (hp : P.p.map R.subtype = C (s : K) * F.p)
    (hd : P.d.map R.subtype = C (s : K) * F.d) (v : R × R) :
    dup a (P.ev n v) = s^3 • P.ev n (dup a v) := by
  apply R.subtype_injective.prodMap R.subtype_injective
  rw [dup_map, eval_scaled hp hd, dup_smul, map_prod_smul, map_pow, eval_scaled hp hd,
    dup_map, ValuationSubring.subtype_apply, ValuationSubring.subtype_apply,
    hc, smul_smul, ← pow_succ]

variable [CharP (ResidueField R) 2] [Infinite (ResidueField R)]

private theorem reduction_zero (hF : F.Good n (h : K)) (hc : F.Commutes n (a : K))
    (ha : residue R a ^ 3 ≠ 1) (hs : residue R s = 0)
    (hp : P.p.map R.subtype = C (s : K) * F.p)
    (hd : P.d.map R.subtype = C (s : K) * F.d) :
    P.p.map (residue R) = 0 ∧ P.d.map (residue R) = 0 := by
  have hp' : P.p.natDegree ≤ n := by
    rw [← natDegree_map_eq_of_injective R.subtype_injective, hp]
    exact (natDegree_C_mul_le ..).trans hF.2.1.le
  have hd' : P.d.natDegree ≤ n := by
    rw [← natDegree_map_eq_of_injective R.subtype_injective, hd]
    exact (natDegree_C_mul_le ..).trans hF.2.2.1.le
  have hz (x : ResidueField R) :
      ((P.p.map (residue R)).eval x, (P.d.map (residue R)).eval x) = 0 := by
    obtain ⟨y, rfl⟩ := residue_surjective x
    rw [eval_map_apply, eval_map_apply]
    by_contra hne
    apply dup_ne_zero_of_charTwo ha hne
    change dup (residue R a) (Prod.map (residue R) (residue R) (P.p.eval y, P.d.eval y)) = 0
    rw [← ev_one (F := P) hp' hd', ← dup_map, scaled_commutes hc hp hd,
      map_prod_smul, map_pow, hs, zero_pow (by decide : 3 ≠ 0), zero_smul]
  refine ⟨Polynomial.funext fun x => ?_, Polynomial.funext fun x => ?_⟩
  · rw [eval_zero]
    exact congrArg Prod.fst (hz x)
  · rw [eval_zero]
    exact congrArg Prod.snd (hz x)

/-- A normalized pair commuting with duplication on a model of good reduction
is defined over the valuation ring, with the prescribed leading coefficients. -/
theorem Good.lift_valuationSubring (hF : F.Good n (h : K)) (hc : F.Commutes n (a : K))
    (ha : residue R a ^ 3 ≠ 1) :
    ∃ P : Pair R, P.map R.subtype = F ∧ P.Good n h := by
  rcases lift_or_normalize R F with ⟨P, hP⟩ | ⟨s, P, hs, hp, hd, hne⟩
  · refine ⟨P, hP, Good.of_map (f := R.subtype) ?_ R.subtype_injective⟩
    rw [hP]
    exact hF
  · obtain ⟨hp0, hd0⟩ := reduction_zero hF hc ha hs hp hd
    exact (hne.elim (fun h => h hp0) (fun h => h hd0)).elim

end BinaryCM.Pair
