import BinaryCM.AnalyticGerm
import BinaryCM.Maps
import BinaryCM.Poly
import BinaryCM.Dup
import BinaryCM.Torus
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex multiplication on the good model

The two paths give normalized pairs acting on the common horizontal
coordinate. Equality of their actions near the origin determines each
composite exactly, since the polynomials are monic and have no common zero.
-/

noncomputable section

namespace BinaryCM

variable {L : PeriodPair} {l b μ ν z a : ℂ} {n e m : ℕ} {F G : Pair ℂ}

namespace Analytic

private lemma acts_pair {h : ℂ} (hμ : μ ≠ 0) (hF : F.Good n h)
    (hev : ∀ z : ℂ, z ∉ L.lattice → μ * z ∉ L.lattice →
      F.p.eval (l * x L z + b) =
        (l * x L (μ * z) + b) * F.d.eval (l * x L z + b)) :
    Acts L l b μ (F.ev n) := by
  apply acts_of_affine hμ
  intro w hw hw'
  rw [hF.ev_one]
  exact hev w hw hw'

private lemma acts_dup (ψ : ℂ →+ (model a).toAffine.Point)
    (hker : ∀ z : ℂ, ψ z = 0 ↔ z ∈ L.lattice)
    (hcoord : ∀ z : ℂ, z ∉ L.lattice → xcoord (ψ z) = l * x L z + b) :
    Acts L l b 2 ((dupPair a).ev 4) := by
  rw [funext (dupPair_ev a)]
  apply acts_of_affine (by norm_num)
  intro w hw hw'
  have htwo : ψ (2 * w) = (2 : ℕ) • ψ w := by rw [two_mul, map_add, two_nsmul]
  rw [← hcoord _ hw, ← hcoord _ hw', htwo]
  apply dup_fst_eq ((hker w).not.mpr hw)
  rw [← htwo]
  exact (hker _).not.mpr hw'

private lemma Acts.rigid {f g : ℂ × ℂ → ℂ × ℂ} {h k : ℂ}
    (hf : Acts L l b μ f) (hg : Acts L l b μ g) (hl : l ≠ 0) (hdeg : n = m)
    (hF : F.Good n h) (fF : F.Free n) (eF : ∀ v, F.ev n v = f v)
    (hG : G.Good m k) (fG : G.Free m) (eG : ∀ v, G.ev m v = g v) :
    f = g := by
  subst m
  rw [← funext eF] at hf ⊢
  rw [← funext eG] at hg ⊢
  rw [hF.eq_of_infinite hG fF fG (hf.infinite hg hl)]

private lemma Acts.commutes {h : ℂ} (hf : Acts L l b μ (F.ev n))
    (hd : Acts L l b 2 ((dupPair a).ev 4)) (hl : l ≠ 0) (hμ : μ ≠ 0)
    (ha : a ^ 3 ≠ 27) (hF : F.Good n h) (fF : F.Free n) :
    F.Commutes n a := by
  have hD := dupPair_good a
  have fD := dupPair_free ha
  have lhs := hf.comp hd (by norm_num) (F.ev_smul n)
  have rhs := hd.comp hf hμ ((dupPair a).ev_smul 4)
  rw [mul_comm μ] at lhs
  have heq := lhs.rigid rhs hl (Nat.mul_comm n 4)
    (hF.comp hD) (fF.comp fD hF hD) (hF.ev_comp hD)
    (hD.comp hF) (fD.comp fF hD hF) (hD.ev_comp hF)
  intro v
  simpa only [Function.comp_apply, dupPair_ev] using congrFun heq v

private lemma Acts.composes (hg : Acts L l b ν (G.ev (2 ^ e)))
    (hf : Acts L l b μ (F.ev (2 ^ e))) (hd : Acts L l b 2 ((dupPair a).ev 4))
    (hl : l ≠ 0) (hμ : μ ≠ 0) (ha : a ^ 3 ≠ 27) (hmul : μ * ν = 2 ^ e)
    (hF : F.Good (2 ^ e) (μ ^ 2)) (fF : F.Free (2 ^ e))
    (hG : G.Good (2 ^ e) (ν ^ 2)) (fG : G.Free (2 ^ e)) :
    G.Composes F e a := by
  have lhs := hg.comp hf hμ (G.ev_smul _)
  rw [mul_comm ν, hmul] at lhs
  have rhs := hd.iterate (by norm_num) ((dupPair a).ev_smul 4) e
  obtain ⟨_, hH, fH, evH⟩ := (dupPair_good a).exists_iterate (dupPair_free ha) e
  have hdeg : (2 : ℕ) ^ e * 2 ^ e = 4 ^ e := by
    rw [← mul_pow]
    rfl
  have heq := lhs.rigid rhs hl hdeg
    (hG.comp hF) (fG.comp fF hG hF) (hG.ev_comp hF) hH fH evH
  intro v
  simpa only [Function.comp_apply, funext (dupPair_ev a)] using congrFun heq v

end Analytic

open Analytic

/-- The two paths and a fixed period supply the commuting maps and a cyclic
group on the same complex Weierstrass model. -/
theorem exists_analytic (_he : 0 < e) (_hm : 0 < m)
    (hmul : μ * ν = (2 : ℂ) ^ e) (pμ : Path L μ e) (pν : Path L ν e)
    (hz : FixedPeriod L μ z m) [(model a).IsElliptic] (ha : a ^ 3 - 27 ≠ 0)
    (φ : (short L).toAffine.Point ≃+ (model a).toAffine.Point)
    (l b : ℂ) (hl : l ≠ 0)
    (hφ : ∀ P, P ≠ 0 → xcoord (φ P) = l * xcoord P + b) :
    ∃ F G : Pair ℂ, F.Good (2 ^ e) (μ ^ 2) ∧ G.Good (2 ^ e) (ν ^ 2) ∧
      F.Commutes (2 ^ e) a ∧ G.Commutes (2 ^ e) a ∧ G.Composes F e a ∧ FixedGroup a m F := by
  let ψ := φ.toAddMonoidHom.comp (torus L)
  have hker (w : ℂ) : ψ w = 0 ↔ w ∈ L.lattice :=
    φ.map_eq_zero_iff.trans (torus_eq_zero_iff L w)
  have hcoord (w : ℂ) (hw : w ∉ L.lattice) : xcoord (ψ w) = l * x L w + b := by
    change xcoord (φ (torus L w)) = _
    rw [hφ _ ((torus_eq_zero_iff L w).not.mpr hw), torus_eq_some L hw, xcoord]
  obtain ⟨F, hF, fF, evF⟩ := pμ.exists_map l b hl
  obtain ⟨G, hG, fG, evG⟩ := pν.exists_map l b hl
  have hf := acts_pair pμ.stop.1 hF evF
  have hg := acts_pair pν.stop.1 hG evG
  have hd := acts_dup ψ hker hcoord
  have ha' := sub_ne_zero.mp ha
  exact ⟨F, G, hF, hG, hf.commutes hd hl pμ.stop.1 ha' hF fF,
    hg.commutes hd hl pν.stop.1 ha' hG fG,
    hg.composes hf hd hl pμ.stop.1 ha' hmul hF fF hG fG,
    fixedGroup ψ hker hcoord hz evF⟩

end BinaryCM
