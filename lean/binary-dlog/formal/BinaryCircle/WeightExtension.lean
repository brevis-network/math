import BinaryCircle.NuExtended
import BinaryCircle.WeightVertical

/-!
# Frobenius and vertical lines of the extended model

The same automorphism of the algebraic closure acts on both curves.
The orbit relation gives the exact period of the source point.
Evaluation of a vertical line then produces the required scalar on
the original finite-field input.
-/

noncomputable section

namespace BinaryCircle.Nu.Extension

open BinaryHecke BinaryHecke.Model Weight.Divisors Weierstrass
open scoped WeierstrassCurve.Affine

variable {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Fintype k] [DecidableEq K] [DecidableEq L]
    {A C : k} {q d n : ℕ} {D : Elliptic.Data q d (Point K A C) K}
    (S : Extension L D n)

theorem source_orbit (i : ℕ) :
    (⇑S.R.D.π)^[i] S.R.D.P = S.R.D.P + i • S.R.D.Q := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_nsmul, S.R.D.fixed, S.R.D.lang,
      succ_nsmul]
    abel

theorem source_period_iff (i : ℕ) : (⇑S.R.D.π)^[i] S.R.D.P = S.R.D.P ↔ d ∣ i := by
  rw [S.source_orbit, add_eq_left, addOrderOf_dvd_iff_nsmul_eq_zero.symm, S.R.D.order]

theorem source_period : (⇑S.R.D.π)^[d] S.R.D.P = S.R.D.P :=
  (S.source_period_iff d).mpr (dvd_refl _)

theorem source_away (hd : 4 < d) :
    S.R.D.π (S.R.D.π (S.R.D.π (S.R.D.π S.R.D.P))) ≠ S.R.D.P := by
  intro h
  exact hd.not_ge (Nat.le_of_dvd (by decide) ((S.source_period_iff 4).mp h))

variable [IsAlgClosed L]

def σ (_S : Extension L D n) : L ≃+* L :=
  RingEquiv.ofBijective (FiniteField.frobeniusAlgHom k L)
    ⟨(FiniteField.frobeniusAlgHom k L).injective,
      fun z => IsAlgClosed.exists_pow_nat_eq z Fintype.card_pos⟩

theorem σ_card (z : L) : S.σ z = z ^ Fintype.card k := rfl

theorem σ_apply (hk : Fintype.card k = q) (z : L) : S.σ z = z^q := by
  rw [S.σ_card, hk]

theorem σ_base (z : k) : S.σ (algebraMap k L z) = algebraMap k L z :=
  (FiniteField.frobeniusAlgHom k L).commutes z

theorem stable (W₀ : WeierstrassCurve.Affine k) : (W₀⁄L).map S.σ.toRingHom = W₀⁄L := by
  have he : S.σ.toRingHom.comp (algebraMap k L) = algebraMap k L :=
    RingHom.ext S.σ_base
  change WeierstrassCurve.map (W₀.map (algebraMap k L)) S.σ.toRingHom = W₀.map (algebraMap k L)
  rw [WeierstrassCurve.map_map, he]

theorem source_point {r : ℕ} (hk : Fintype.card k = r) (z w : L)
    (h : ((curve A C)⁄L).Nonsingular z w) :
    ∃ h' : ((curve A C)⁄L).Nonsingular (S.σ z) (S.σ w),
      S.R.D.π (.some z w h) = .some _ _ h' := by
  have he (x : L) : S.σ x = x^r := by rw [S.σ_card, hk]
  rw [he, he, ← hk, S.R.source_frob, π, WeierstrassCurve.Affine.Point.map_some]
  exact ⟨_,rfl⟩

variable [CharP L 2]

private theorem read_line (P : Point L A C)
    (hP : S.R.D.π (S.R.D.π (S.R.D.π (S.R.D.π P))) ≠ P)
    (V : rational S.R.D.π (action S.σ (S.stable (curve A C))) →* Kˣ)
    (hv : ∀ f, rational.emb (algebraMap K L) (V f) = rational.raw hP f)
    (T : Point L A C) (ht : T ≠ 0) (hu : S.R.D.π T = -T) :
    ∃ f, rational.divisor f = pt S.R.D.π T + pt S.R.D.π (-T) - 2 • pt S.R.D.π 0 ∧
      algebraMap K L (V f).val = x P + x T := by
  cases P with
  | zero => exact (ne_zero_of_away hP rfl).elim
  | some z w h =>
    cases T with
    | zero => exact (ht rfl).elim
    | some u v ht' =>
      exact vertical_readout S.σ (S.stable (curve A C)) (S.source_point rfl) (algebraMap K L)
        h hP V hv ht' hu

theorem line (hd : 4 < d)
    (V : rational S.R.D.π (action S.σ (S.stable (curve A C))) →* Kˣ)
    (hv : ∀ f, rational.emb (algebraMap K L) (V f) = rational.raw (S.source_away hd) f)
    (U : D.twist) (hU : U ≠ 0) :
    ∃ f, rational.divisor f = pt S.R.D.π (extendSource L D U) +
      pt S.R.D.π (-extendSource L D U) - 2 • pt S.R.D.π 0 ∧
      algebraMap K L (V f).val = S.R.D.alpha + S.R.D.x (extendSource L D U) := by
  rw [Elliptic.Data.alpha, S.R.source_x]
  exact S.read_line S.R.D.P (S.source_away hd) V hv (extendSource L D U)
    ((map_ne_zero_iff _ (extendSource_injective D)).mpr hU) (S.anti_source U)

end BinaryCircle.Nu.Extension
