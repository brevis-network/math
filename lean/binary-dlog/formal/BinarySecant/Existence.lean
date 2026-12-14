import BinarySecant.Universal

/-!
# A single ordinary trace suffices

This interface isolates the point-existence theorem independently of
the solver. Only the one field selected at degree n and the first
multiple of 4d strictly above q are needed. The corresponding trace is
negative, odd, and its square is strictly less than q.
-/

namespace BinarySecant

open BinaryCircle BinaryHecke BinaryHermite
open BinaryHermite.Square (remaining)
open BinaryTwo.Parameters (q size_input)
open BinaryCircle.SmallField (Base)

variable {k : Type*} [Field k] [DecidableEq k] {d s m n : ℕ}

/-- An arithmetic hypothesis about a point on an arbitrary elliptic
curve over the indicated field. No ordinary equation is imposed. -/
def PointAt (k : Type*) [Field k] [DecidableEq k] (d m : ℕ) : Prop :=
  ∃ W : WeierstrassCurve k, W.IsElliptic ∧ Nat.card W.toAffine.Point=m ∧
    ∃ P : W.toAffine.Point, addOrderOf P=d

theorem PointAt.divisor (H : PointAt k m m) (hd : 0 < d) (hm : 0 < m) (hdiv : d ∣ m) :
    PointAt k d m := by
  obtain ⟨W,hW,hc,Z,hZ⟩ := H
  have hpos : 0 < m/d := Nat.div_pos (Nat.le_of_dvd hm hdiv) hd
  have hdv : m/d ∣ addOrderOf Z := by rw [hZ]; exact Nat.div_dvd_of_dvd hdiv
  exact ⟨W,hW,hc,(m/d) • Z,(addOrderOf_nsmul_of_dvd hpos.ne' hdv).trans
    (by rw [hZ,Nat.div_div_self hdiv hm.ne'])⟩

/-- Even order gives the ordinary shape needed for the coefficient
enumeration. The selected point is transported by a group isomorphism. -/
theorem PointAt.feasible [Fintype k] [CharP k 2] (sz : BinaryTwo.Size d s)
    (H : PointAt k d (Parameters.order d (s*s))) : Feasible k d (s*s) := by
  obtain ⟨W,hW,hcard,P,hP⟩ := H
  have he : 2 ∣ Nat.card W.toAffine.Point := by
    rw [hcard]
    exact (show 2 ∣ 4 by decide).trans (Parameters.order_spec sz).2.1
  obtain ⟨A,c,hc,ho,hpoint⟩ := BinaryHermite.Curve.ordinary_point W he P hP
  exact ⟨A,c,hc,ho.trans hcard,hpoint⟩

theorem Parameters.trace_bounds (sz : BinaryTwo.Size d s) :
    let Q := s*s
    let m := order d Q
    let t : ℤ := Q+1-(m:ℤ)
    Q < m ∧ 4 ∣ m ∧ d ∣ m ∧ t < 0 ∧ Odd t ∧ t^2 < (Q:ℤ) := by
  obtain ⟨hd,h4,hlo,hhi,ho,_⟩ := order_spec sz
  have hs : 4*d < s := by have := sz.hs; have := sz.hd; omega
  have ht : ((s*s : ℕ) : ℤ)+1 - (order d (s*s) : ℤ) ≠ 0 := by obtain ⟨b,hb⟩ := ho; omega
  refine ⟨hlo,h4,hd,by omega,ho,?_⟩
  have he : (((s*s:ℕ):ℤ)) = (s:ℤ)*s := by simp
  have h₁ : (0:ℤ) ≤ (order d (s*s):ℤ)-(((s*s:ℕ):ℤ)+1) := by omega
  have h₂ : (order d (s*s):ℤ)-(((s*s:ℕ):ℤ)+1) < (s:ℤ) := by omega
  have h₃ := pow_lt_pow_left₀ h₂ h₁ (by decide : (2:ℕ) ≠ 0)
  nlinarith

/-- The precise point hypothesis at the single relevant order. -/
theorem Ready.of_cm
    (H : ∀ hn : 4 ≤ n, 1 < remaining n (q (2*n)) →
      PointAt (Base n hn) (2*n) (Parameters.order (2*n) (q (2*n)))) :
    Ready n :=
  fun hn hl => (H hn hl).feasible (size_input hn)

/-- A formulation that admits any proof of cyclicity for the reduced
range of traces indicated in the hypotheses. -/
theorem Ready.of_above
    (H : ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k] [CharP k 2] (m : ℕ),
      Nat.card k < m → 4 ∣ m → Odd ((Nat.card k:ℤ)+1-(m:ℤ)) →
      ((Nat.card k:ℤ)+1-(m:ℤ))^2 < (Nat.card k:ℤ) → PointAt k m m) :
    Ready n := by
  apply Ready.of_cm
  intro hn _
  have hk : Nat.card (Base n hn) = q (2*n) :=
    Nat.card_eq_fintype_card.trans (SmallField.base_card n hn)
  obtain ⟨hl,h4,hd,_,ho,hb⟩ := Parameters.trace_bounds (size_input hn)
  exact (H (Base n hn) _ (by rw [hk]; exact hl) h4
    (by rw [hk]; exact ho) (by rw [hk]; exact hb)).divisor
      (by omega) (Nat.zero_lt_of_lt hl) hd

end BinarySecant
