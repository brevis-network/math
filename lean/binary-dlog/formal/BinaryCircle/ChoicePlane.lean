import BinaryCircle.ChoicePairs
import BinaryCircle.FinitePlan

/-!
# Plane equations at the indices of the executable plan

The selected halves satisfy the geometric translation equations. Every
enumerated divisor pair has the required point sum and is invariant,
with multiplicity, under the twisted Frobenius. A section through its
four points therefore makes the computed plane compatible and gives
total multiplicity `q+1` on the finite projective line.
-/

namespace BinaryCircle.PointChoices

open BinaryHecke BinaryHecke.Model Plane

variable {T Γ : Type*} [AddCommGroup T] [AddCommGroup Γ] {q d n : ℕ}

section Enumeration

variable [DecidableEq T] [DecidableEq Γ] (B : PointChoices T Γ)
  (len : ∀ t, (B.geometry.pairList B.scalar B.quadratic t).length = q+1)

theorem divisor_eq (t : T) (i : Fin (q+1)) :
    B.divisor q t i = B.geometry.pair B.scalar B.quadratic len t i :=
  B.geometry.pair_getD B.scalar B.quadratic len t i

include len in
theorem divisor_four_count (j : Bool) (a : T) (i l : Fin (q+1)) :
    let p := B.divisor q (B.representative j-a) i
    let r := B.divisor q (B.representative j+a) l
    let D := four p.1 p.2 r.1 r.2
    ∀ z, D.count (B.geometry.σ z) = D.count z := by
  rw [B.divisor_eq len,B.divisor_eq len]
  exact B.geometry.pair_four_count B.scalar B.quadratic len _ _ i l

include len in
theorem divisor_four_sum (j : Bool) (a : T) (i l : Fin (q+1))
    (hh : 2 • B.half j = B.axis j) :
    let p := B.divisor q (B.representative j-a) i
    let r := B.divisor q (B.representative j+a) l
    p.1 + p.2 + r.1 + r.2 = 2 • (2 • (B.center j + B.half j) - B.marked) := by
  have he : 2 • (B.center j + B.half j) - B.marked = B.geometry.ι (B.representative j) := by
    rw [smul_add,hh,axis]
    abel
  rw [B.divisor_eq len,B.divisor_eq len,he]
  exact B.geometry.pair_four_sum B.scalar B.quadratic len _ _ i l

end Enumeration

section Charts

variable {k J : Type*} [Field k] [Field J] [Algebra k J] [Fintype k]
    [DecidableEq J] [DecidableEq T] {A C : k} (B : PointChoices T (Point J A C))

theorem half_axis (j : Bool) (hσ : ∀ z, B.geometry.σ z = -π J A C z)
    (ht : B.geometry.tr (B.center j) = B.representative j)
    (hh : 2 • B.half j = B.axis j) :
    2 • B.half j = B.marked - (B.center j + π J A C (B.center j)) := by
  rw [hh,axis,← ht,B.geometry.tr_spec,hσ,two_nsmul]
  abel

variable [CharP k 2] [CharP J 2]

theorem charts_twist (hc : C ≠ 0) (hk : Fintype.card k = q) (j : Bool)
    (hσ : ∀ z, B.geometry.σ z = -π J A C z)
    (hr : B.marked ≠ -B.marked) (ha : B.geometry.σ B.marked = -B.marked)
    (ht : B.geometry.tr (B.center j) = B.representative j)
    (hh : 2 • B.half j = B.axis j) :
    let D := B.charts hc j hr
    (∀ t, Jet.UnitMul (D.left.jet (B.geometry.σ t)) (((D.right.jet t).conj q).flip)) ∧
    (∀ t, Jet.UnitMul (D.right.jet (B.geometry.σ t)) (((D.left.jet t).conj q).flip)) := by
  have hR : π J A C B.marked = B.marked := neg_injective ((hσ _).symm.trans ha)
  have hω := B.geometry.invol (B.center j)
  rw [hσ,hσ,map_neg,neg_neg] at hω
  have h := translated_twist hc hr hR hω (B.half_axis j hσ ht hh)
  rw [hk] at h
  simp only [hσ]
  exact h

/-- The fourth point enters through the geometric vanishing theorem.
The actual coefficients use just the first three jet conditions. -/
theorem plane_compatible (hc : C ≠ 0) (hk : Fintype.card k = q)
    (hσ : ∀ z, B.geometry.σ z = -π J A C z)
    (hr : B.marked ≠ -B.marked) (ha : B.geometry.σ B.marked = -B.marked)
    (len : ∀ t, (B.geometry.pairList B.scalar B.quadratic t).length = q+1)
    (j : Bool) (a : T) (i l : Fin (q+1))
    (ht : B.geometry.tr (B.center j) = B.representative j)
    (hh : 2 • B.half j = B.axis j) :
    let D := B.charts hc j hr
    let p := B.divisor q (B.representative j-a) i
    let r := B.divisor q (B.representative j+a) l
    (∃ F : Raw J, F.Nonzero ∧ D.Vanishes F (four p.1 p.2 r.1 r.2)) →
      (D.through p.1 p.2 r.1).Compatible q := by
  intro D p r hex
  obtain ⟨m,_,hm⟩ := FiniteField.card k 2
  obtain ⟨hL,hR⟩ := B.charts_twist hc hk j hσ hr ha ht hh
  exact D.through_compatible p.1 p.2 r.1 r.2 ⟨m,hk.symm.trans hm⟩
    B.geometry.σ B.geometry.invol (B.divisor_four_count len j a i l) hL hR hex

theorem multiplicities_total_of_compatible [Fintype J] (hc : C ≠ 0)
    (hk : Fintype.card k = q) (hJ : Fintype.card J = q^2)
    (hr : B.marked ≠ -B.marked) (j : Bool) (a : T) (i l : Fin (q+1)) :
    let D := B.charts hc j hr
    let p := B.divisor q (B.representative j-a) i
    let r := B.divisor q (B.representative j+a) l
    (D.through p.1 p.2 r.1).Compatible q → (∑ z, B.multiplicities hc q j a i l z) = q+1 := by
  intro D p r h
  obtain ⟨m,_,hm⟩ := FiniteField.card k 2
  rw [B.multiplicities_eq hc q j a i l hr]
  exact Raw.total _ ⟨m,hk.symm.trans hm⟩ hJ (D.through_ne p.1 p.2 r.1) h
    (Fintype.one_lt_card.trans_eq hk)

end Charts

namespace Alignment

variable {k J L : Type} [Field k] [Field J] [Field L]
  [Algebra k J] [Algebra k L] [Algebra J L] [IsScalarTower k J L]
  [Fintype k] [DecidableEq J] [DecidableEq L] {A C : k}
  {D₀ : Elliptic.Data q d (Point J A C) J}
  {B : PointChoices T Γ} {S : Nu.Extension L D₀ n} (e : B.Alignment S)
  [CharP k 2] [CharP L 2] [IsAlgClosed L]

include e in
theorem half_marked : ∃ U, 2 • U = B.marked := by
  have h := congrArg e.β e.marked_anti
  rw [e.sigma,map_neg] at h
  have hv := congrArg Subtype.val h
  rw [Nu.sigma_val,AddSubgroup.coe_neg,neg_inj] at hv
  have hf : π L A S.R.C₁ (e.β B.marked).val = (e.β B.marked).val := by
    rw [← S.R.target_frob]
    exact hv
  obtain ⟨H,_,he,hq,_⟩ := Plane.exists_cover S.R.ne _ hf
  have hmem : H ∈ S.Quadratic := by
    rw [Nu.mem_Gamma,S.R.target_frob]
    exact hq
  obtain ⟨z,hz⟩ := e.β.surjective ⟨H,hmem⟩
  refine ⟨z,e.β.injective ?_⟩
  rw [map_nsmul,hz]
  exact Subtype.ext he

end Alignment

end BinaryCircle.PointChoices
