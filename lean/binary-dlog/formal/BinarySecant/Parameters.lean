import BinaryTwo.CurveSearch

/-!
# Curve order for the odd secant construction

The first multiple of 4d strictly above q lies in the ordinary Hasse
interval. Its complementary order is congruent to two modulo four.
The existing curve and Lang searches use this prescribed count.
-/

namespace BinarySecant.Parameters

open BinaryHecke BinaryHecke.Model BinaryHecke.BinaryRoots

variable {d s q : ℕ}

/-- Prescribed order of the ordinary curve. -/
def order (d q : ℕ) : ℕ := BinaryTwo.Parameters.curveOrder (4*d) q

theorem order_spec (sz : BinaryTwo.Size d s) :
    let m := order d (s*s)
    d ∣ m ∧ 4 ∣ m ∧ s*s+1 ≤ m ∧ m ≤ s*s+4*d ∧
    Odd (((s*s:ℕ):ℤ)+1-(m:ℤ)) ∧ (((s*s:ℕ):ℤ)+1-(m:ℤ))^2 ≤ 4*((s*s:ℕ):ℤ) := by
  let q := s*s
  let m := order d q
  have hmul : 4*d ∣ m := dvd_mul_right _ _
  have h₄ : 4 ∣ m := (dvd_mul_right _ _).trans hmul
  have hlo : q+1 ≤ m := Nat.lt_mul_div_succ q (by have := sz.hd; omega : 0 < 4*d)
  have hhi : m ≤ q+4*d := by
    unfold m order BinaryTwo.Parameters.curveOrder BinaryHermite.Parameters.curveOrder
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le q _) _
  refine ⟨(dvd_mul_left _ _).trans hmul, h₄, hlo, hhi, ?_, ?_⟩
  · obtain ⟨b,hb⟩ := sz.q_even
    obtain ⟨c,hc⟩ := h₄
    change Odd (((s*s:ℕ):ℤ)+1-(m:ℤ))
    exact ⟨(b:ℤ)-2*c, by omega⟩
  · change ((q:ℤ)+1-(m:ℤ))^2 ≤ 4*(q:ℤ)
    have hsmall : 4*d ≤ s := by have := sz.hs; omega
    have hs := pow_le_pow_left₀ (by omega : (0:ℤ) ≤ m-((q:ℤ)+1))
      (by omega : (m:ℤ)-((q:ℤ)+1) ≤ s) 2
    have he : (q:ℤ) = (s:ℤ)*s := by simp [q]
    nlinarith

theorem complement_bounds (sz : BinaryTwo.Size d s) :
    s*s+2-4*d ≤ 2*(s*s)+2-order d (s*s) ∧ 2*(s*s)+2-order d (s*s) ≤ s*s+1 := by
  obtain ⟨_,_,hlo,hhi,_⟩ := order_spec sz
  omega

theorem order_le_twice (sz : BinaryTwo.Size d s) : order d (s*s) ≤ 2*(s*s) := by
  obtain ⟨_,_,_,hhi,_⟩ := order_spec sz
  have hs : s ≤ s*s := Nat.le_mul_of_pos_left s (by have := sz.large; omega)
  have := sz.hs
  omega

theorem complement_mod_four (sz : BinaryTwo.Size d s) :
    (2*(s*s)+2-order d (s*s)) % 4 = 2 := by
  obtain ⟨_,h₄,_⟩ := order_spec sz
  have := order_le_twice sz
  obtain ⟨b,hb⟩ := sz.q_even
  omega

variable {k : Type*} [Field k] [DecidableEq k] [Fintype k]

theorem choose_ordered_curve (sz : BinaryTwo.Size d s)
    (R : Model.RealizesCyclicTraces k) (hk : Fintype.card k = s*s) :
    ∃ W : WeierstrassCurve k, W.IsElliptic ∧
      Nat.card W.toAffine.Point = order d (s*s) ∧
      ∃ P : W.toAffine.Point, addOrderOf P = d := by
  obtain ⟨hdv, _, hlo, _, ho, hb⟩ := order_spec sz
  have hc : Nat.card k = s*s := Nat.card_eq_fintype_card.trans hk
  apply R.at_order (by have := sz.hd; omega) (by omega) hdv
  · rwa [hc]
  · rwa [hc]

variable [CharP k 2]

theorem ordinary (sz : BinaryTwo.Size d s) (R : Model.RealizesCyclicTraces k)
    (hk : Fintype.card k = s*s) :
    ∃ A c : k, c ≠ 0 ∧ Kloosterman.count A c = order d (s*s) ∧
      ∃ Q : Point k A c, addOrderOf Q = d := by
  obtain ⟨W,hW,hcard,P,hP⟩ := choose_ordered_curve sz R hk
  have he : 2 ∣ Nat.card W.toAffine.Point := by
    rw [hcard]
    exact (show 2 ∣ 4 by decide).trans (order_spec sz).2.1
  obtain ⟨A,c,hc,ho,hpoint⟩ := BinaryHermite.Curve.ordinary_point W he P hP
  exact ⟨A,c,hc,ho.trans hcard,hpoint⟩

theorem select_success (sz : BinaryTwo.Size d s) (enc : k ≃ Fin (s*s)) (hd : 2 < d)
    (R : Model.RealizesCyclicTraces k) :
    ∃ b, CurveSearch.select enc hd (order d (s*s)) = some b :=
  CurveSearch.select_spec enc hd
    (ordinary sz R ((Fintype.card_congr enc).trans (Fintype.card_fin _)))

variable {K : Type*} [Field K] [CharP K 2] [DecidableEq K] [Algebra k K] {m : ℕ}

theorem prepare_success [Fintype K] (sz : BinaryTwo.Size d s) (enc : k ≃ Fin (s*s))
    (basis : Coordinates K m) (hd : 2 < d) (hK : Fintype.card K = (s*s)^d)
    (hcard : Fintype.card K = 2^m) (R : Model.RealizesCyclicTraces k) :
    ∃ B, BinaryTwo.Prepare.run enc basis hd (order d (s*s)) = some B :=
  BinaryTwo.Prepare.success enc basis hd hK hcard
    (ordinary sz R ((Fintype.card_congr enc).trans (Fintype.card_fin _)))

end BinarySecant.Parameters

namespace BinarySecant

open BinaryHecke BinaryHecke.BinaryRoots

variable {k K : Type*} [Field k] [Field K] [CharP k 2] [CharP K 2]
    [Fintype k] [DecidableEq k] [DecidableEq K] [Algebra k K] {s d : ℕ}

/-- The two-polynomial search with the order chosen for the secant pencil. -/
def prepareCurve (enc : k ≃ Fin (s*s)) (basis : Coordinates K ((s*s).log2*d)) (hd : 2 < d) :
    Option (CurveSearch.Prepared k K (s*s) d (Parameters.order d (s*s))) :=
  BinaryTwo.Prepare.run enc basis hd _

theorem prepareCurve_success [Fintype K] (sz : BinaryTwo.Size d s) (hd : 2 < d)
    (R : Model.RealizesCyclicTraces k) (enc : k ≃ Fin (s*s))
    (basis : Coordinates K ((s*s).log2*d)) (hK : Fintype.card K = (s*s)^d) :
    ∃ B, prepareCurve enc basis hd = some B :=
  Parameters.prepare_success sz enc basis hd hK (by rw [pow_mul, ← sz.q_power, hK]) R

end BinarySecant
