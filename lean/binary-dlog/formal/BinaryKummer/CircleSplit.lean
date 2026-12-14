import BinaryKummer.Polar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Complete splitting of a translated norm equation

The product over the norm-one group counts a zero-radius circle with all
its multiplicity. Over the logarithm ring, the excess multiplicity is q.
-/

open Polynomial

namespace BinaryKummer.CircleSplit

variable {F K U L R : Type*} [Field F] [Field K] [CommGroup U] [Field L] [CommRing R]
  {q : ℕ} {A : Circle F K U q}
  [Fintype F] [Fintype K] [Fintype U]

theorem add_q [CharP F 2] [CharP L 2] (P : Polar A) (x y : L) :
    (x+y)^q = x^q+y^q := by
  obtain ⟨k, _, hk⟩ := FiniteField.card F 2
  rw [← P.f_card, hk, add_pow_char_pow]

theorem twice_q (P : Polar A) (x : K) : (x^q)^q = x := by
  rw [← pow_mul, ← sq, ← P.k_card, FiniteField.pow_card]

/-- A square root suffices to produce a radius in the small field. -/
theorem radius_exists [CharP F 2] [CharP K 2] (P : Polar A) (c : F) (a : K) :
    ∃ r : K, r^(q+1) = a^(q+1) + A.e c := by
  let n := a^(q+1) + A.e c
  have hn : n^q = n := by
    unfold n
    rw [add_q P, P.unit_conj, pow_succ, mul_pow, twice_q P, mul_comm]
  obtain ⟨r,hr⟩ := (Finite.injective_iff_surjective.mp (frobenius_inj K 2)) n
  change r^2 = n at hr
  have h : r^q = r := by
    apply frobenius_inj K 2
    change (r^q)^2 = r^2
    rw [← pow_mul, Nat.mul_comm, pow_mul, hr, hn]
  exact ⟨r, by rw [pow_succ, h, ← sq]; exact hr⟩

/-- The q+1 distinct linear factors come from the norm-one subgroup. -/
theorem circle_product [CharP L 2] (P : Polar A) (f : K →+* L) (x y : L) :
    ∏ v : U, (x + y*f (A.u v)) = x^(q+1) + y^(q+1) := by
  by_cases hy : y = 0
  · simp [hy, P.u_card]
  let g (v : U) := y*f (A.u v)
  have gi : Function.Injective g := fun _ _ h =>
    A.inj (f.injective (mul_left_cancel₀ hy h))
  have h : (X^(q+1) - C (y^(q+1)) : L[X]) = ∏ v, (X - C (g v)) := by
    apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C g _)
      (monic_X_pow_sub_C _ (Nat.succ_ne_zero q))
    · apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C gi)
      intro v
      dsimp only [g]
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, mul_pow,
        ← map_pow, Polar.unorm, map_one, mul_one, sub_self]
    · rw [natDegree_X_pow_sub_C, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (g i))]
      simp [P.u_card]
  simpa only [eval_prod,eval_sub,eval_add,eval_pow,eval_X,eval_C,CharTwo.sub_eq_add,g]
    using (congrArg (eval x) h).symm

variable [CharP K 2] [DecidableEq F] [DecidableEq K]

/-- A norm-one element of K has trivial radial coordinate. -/
theorem unit_of_unorm (P : Polar A) {x : K} (h : x^(q+1) = 1) :
    ∃ v : U, A.u v = x := by
  have hn : x ≠ 0 := by rintro rfl; simp at h
  obtain ⟨⟨b,v⟩, hv⟩ := P.param.surjective (Units.mk0 x hn)
  have hp : A.e b.val * A.u v = x := congrArg Units.val hv
  rw [← hp, P.radial_norm] at h
  have hb : A.e b.val = 1 :=
    frobenius_inj K 2 (show (A.e b.val)^2 = (1:K)^2 by rw [h,one_pow])
  rw [hb,one_mul] at hp
  exact ⟨v,hp⟩

/-- Count the nonzero roots of a translated norm, including the correction
for the repeated root when the radius vanishes. -/
theorem count_translated (P : Polar A) (g : K → R) (a r : K)
    (hr : a^(q+1) ≠ r^(q+1)) :
    (∑ v : U, g (a + r*A.u v)) =
    (∑ z : Kˣ, if ((z:K)+a)^(q+1) = r^(q+1) then g z else 0) +
      (if r = 0 then (q:R)*g a else 0) := by
  by_cases h : r = 0
  · subst r
    have ha : a ≠ 0 := fun e => hr (by rw [e])
    rw [if_pos rfl, Finset.sum_eq_single_of_mem (Units.mk0 a ha) (Finset.mem_univ _)]
    · simp [CharTwo.add_eq_zero, P.u_card, nsmul_eq_mul, add_mul, add_comm]
    · intro z _ hz
      exact if_neg (fun e => hz (Units.ext (CharTwo.add_eq_zero.mp
        ((pow_eq_zero_iff (Nat.succ_ne_zero q)).mp (by simpa using e)))))
  rw [if_neg h, add_zero, ← Finset.sum_filter]
  have he (v : U) : (a+r*A.u v+a)^(q+1) = r^(q+1) := by
    rw [add_right_comm, CharTwo.add_eq_zero.mpr rfl, zero_add, mul_pow, Polar.unorm, mul_one]
  have hn (v : U) : a + r*A.u v ≠ 0 := by
    intro hv
    exact hr (by simpa only [hv, zero_add] using he v)
  refine Finset.sum_bij (fun v _ => Units.mk0 _ (hn v)) (fun v _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he v⟩) ?_ ?_ (fun _ _ => rfl)
  · intro v _ i _ hv
    exact A.inj (mul_left_cancel₀ h (add_left_cancel (congrArg Units.val hv)))
  · intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    obtain ⟨v,hv⟩ := unit_of_unorm P (x := ((z:K)+a)/r) (by
      rw [div_pow, hz', div_self (pow_ne_zero _ h)])
    refine ⟨v, Finset.mem_univ _, Units.ext ?_⟩
    rw [Units.val_mk0, hv, mul_div_cancel₀ _ h, add_left_comm, CharTwo.add_eq_zero.mpr rfl,
      add_zero]

variable [CharP F 2] [CharP L 2] {c : Fˣ} {χ : F →*₀ R} {ε : R}
  {f : K →+* L} {θ : L} {log : L → R}

/-- Splitting at the given large-field evaluation point with multiplicities. -/
theorem translated_log (P : Polar A) (D : LogData A c χ ε f θ log) (a : K) :
    log ((θ+f a)^(q+1) + f (a^(q+1) + (A.e c.val)^2)) =
      (∑ z : Kˣ, if ((z:K)+a)^(q+1) = a^(q+1) + (A.e c.val)^2
       then log (θ+f z) else 0) +
      (if a^(q+1) = (A.e c.val)^2 then (q:R)*log (θ+f a) else 0) := by
  obtain ⟨r,hr⟩ := radius_exists P (c.val^2) a
  rw [map_pow] at hr
  have hn : a^(q+1) ≠ r^(q+1) := by
    rw [hr]
    exact fun e => pow_ne_zero 2 (Polar.unit_nz A c) (by
      exact (add_left_cancel (e.symm.trans (add_zero _).symm)))
  have hz : r = 0 ↔ a^(q+1) = (A.e c.val)^2 := by
    rw [← pow_eq_zero_iff (Nat.succ_ne_zero q), hr, CharTwo.add_eq_zero]
  have h := count_translated P (fun x => log (θ+f x)) a r hn
  simp only [hz,hr] at h
  rw [← h, ← hr, map_pow, ← circle_product P f]
  simp only [map_add, map_mul, ← add_assoc]
  exact D.log_prod _ _ (fun i _ => by
    simpa only [map_add, map_mul, ← add_assoc] using D.out (a+r*A.u i))

end BinaryKummer.CircleSplit
