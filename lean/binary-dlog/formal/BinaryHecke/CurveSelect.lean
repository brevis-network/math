import BinaryHecke.TraceModel
import BinaryHecke.PlanSearch

/-!
# Choosing the ordinary model from the input parameters

The trace realization theorem is an explicit input. From that input the
argument produces a curve over the base field and all of the coordinate
data used by the preparation step in the ambient field.
-/

namespace BinaryHecke.Model

open WeierstrassCurve
open scoped WeierstrassCurve.Affine

variable {k K : Type*} [Field k] [Field K] [CharP k 2] [Algebra k K]
  [DecidableEq K] {A C : k}

omit [DecidableEq K] in
private theorem nonsingular (hc : C ≠ 0) {z w : K}
    (hw : Kloosterman.eqn (algebraMap k K A) (algebraMap k K C) z w) :
    ((curve A C)⁄K).Nonsingular z w := by
  have hΔ : ((curve A C)⁄K).Δ ≠ 0 := by
    change ((curve A C).map (algebraMap k K)).Δ ≠ 0
    rw [map_Δ,discriminant]
    exact (map_ne_zero_iff _ (algebraMap k K).injective).mpr (pow_ne_zero _ hc)
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ((equation_ext A C z w).mpr hw)

/-- Test the affine equation and build its point. Invalid pairs map to infinity. -/
def mk (A : k) (hc : C ≠ 0) (z w : K) : Point K A C :=
  if h : Kloosterman.eqn (algebraMap k K A) (algebraMap k K C) z w then
    .some z w (nonsingular hc h)
  else 0

theorem represents {q d : ℕ} {D : Elliptic.Data q d (Point K A C) K}
    (hc : C ≠ 0) (hx : D.x = x) :
    Finish.Represents D (algebraMap k K A) (algebraMap k K C) (mk A hc) := by
  intro z w _ hw
  change Kloosterman.eqn (algebraMap k K A) (algebraMap k K C) z w at hw
  rw [hx,mk,dif_pos hw]
  exact ⟨Affine.Point.some_ne_zero _,rfl⟩

end BinaryHecke.Model

namespace BinaryHecke.Parameters.Good

open Model Kloosterman

variable {n a s q N C : ℕ}
  {k K : Type*} [Field k] [Field K] [CharP k 2] [CharP K 2]
  [DecidableEq k] [DecidableEq K] [Fintype k] [Fintype K] [Algebra k K]

/-- The selected order gives an ordinary model whose constant coefficient
does not descend and whose group order is divisible by N². -/
theorem choose_coefficients (p : Parameters.Good n a s q N C)
    (R : RealizesTraces k) (hk : Fintype.card k = q) :
    ∃ A c : k, c ≠ 0 ∧ N^2 ∣ count A c ∧ count A c ≤ 4*q ∧ c^(s^4) ≠ c := by
  obtain ⟨H,hdiv,_,hle,hi,ht,hmv⟩ := p.choose_curve_nondescent k hk
  have he : 2 ∣ H :=
    (p.N_even.two_dvd.trans (dvd_pow_self N (by decide : (2:ℕ) ≠ 0))).trans hdiv
  have hcard : Nat.card k = q := Nat.card_eq_fintype_card.trans hk
  have ht' : Odd ((Nat.card k:ℤ)+1-H) := by rwa [hcard]
  have hb : ((Nat.card k:ℤ)+1-H)^2 ≤ 4 * (Nat.card k:ℤ) := by
    rw [hcard]
    have hlo : (q:ℤ)+1 ≤ H := by exact_mod_cast hi.1
    have hhi : (H:ℤ) ≤ (q:ℤ)+1+2*(s:ℤ)^4 := by exact_mod_cast hi.2
    have hq : (q:ℤ) = (s:ℤ)^8 := by exact_mod_cast p.q_eq
    have hnon : 0 ≤ (H:ℤ)-((q:ℤ)+1) := by linarith
    have hsq := pow_le_pow_left₀ hnon
      (show (H:ℤ)-((q:ℤ)+1) ≤ 2*(s:ℤ)^4 by linarith) 2
    nlinarith
  obtain ⟨A,c,hc,hH⟩ := R.at_order he ht' hb
  exact ⟨A,c,hc,hH.symm ▸ hdiv,hH.symm ▸ hle,hmv A c hc hH⟩

/-- Given the existence of curves realizing odd traces, the actual
Mathlib point group supplies all the model inputs to preparation. -/
theorem choose_model (p : Parameters.Good n a s q N C)
    (R : RealizesTraces k) (hk : Fintype.card k = q) (hK : Fintype.card K = q^N) :
    ∃ A c : k, ∃ hc : c ≠ 0,
      N^2 ∣ count A c ∧ count A c ≤ 4*q ∧
      ∃ D : Elliptic.Data q N (Point K A c) K,
        Nonempty (Anti.Ordinary D (algebraMap k K A) (algebraMap k K c)) ∧
        (algebraMap k K A)^q = algebraMap k K A ∧
        (algebraMap k K c)^q = algebraMap k K c ∧
        (algebraMap k K c)^(s^4) ≠ algebraMap k K c ∧
        Finish.Represents D (algebraMap k K A) (algebraMap k K c) (Model.mk A hc) ∧
        D.π = π K A c ∧ D.x = x := by
  obtain ⟨A,c,hc,hdiv,hle,hmv⟩ := p.choose_coefficients R hk
  have hd : 2 < N := by rw [p.N_eq]; have := p.hn; omega
  obtain ⟨D,hπ,hx,hmodel⟩ := data_of_count hc hk hK hd hdiv
  refine ⟨A,c,hc,hdiv,hle,D,hmodel,?_,?_,?_,represents hc hx,hπ,hx⟩
  · rw [← map_pow,← hk,FiniteField.pow_card]
  · rw [← map_pow,← hk,FiniteField.pow_card]
  · rw [← map_pow]
    exact fun he => hmv ((algebraMap k K).injective he)

end BinaryHecke.Parameters.Good
