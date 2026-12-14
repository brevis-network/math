import BinaryCM.ReduceMap
import BinaryCM.ReducePoint
import BinaryCM.GoodModel

/-! A full cyclic subgroup fixed by the reduced horizontal map. -/
noncomputable section
namespace BinaryCM

open Polynomial IsLocalRing WeierstrassCurve
open scoped WeierstrassCurve.Affine

theorem reduced_smooth {k : Type*} [Field k] [CharP k 2]
    {a : k} (ha : a^3 ≠ 1) : (model a).IsElliptic := by
  have h27 : (27 : k) = 1 := by linear_combination 13 * CharP.cast_eq_zero k 2
  rwa [isElliptic_iff, GoodModel.discr, h27, isUnit_iff_ne_zero, sub_ne_zero]

theorem fixed_group_reduces {K : Type*} [Field K] [DecidableEq K]
    {R : ValuationSubring K} [DecidableEq (ResidueField R)]
    [CharP (ResidueField R) 2] {n m : ℕ} {a h : R} {U : Pair R}
    (hm : 1 < m) (ha : (residue R a)^3 ≠ 1)
    (hU : U.Good n h) (hh : residue R h = 0)
    (hf : FixedGroup (a:K) m (U.map R.subtype)) :
    ∃ P : (model (residue R a)).toAffine.Point, addOrderOf P = m ∧
      (U.map (residue R)).p.eval (xcoord P) =
        xcoord P * (U.map (residue R)).d.eval (xcoord P) := by
  have := reduced_smooth ha
  obtain ⟨P,ho,hP⟩ := hf
  have hi (i : ℕ) (h : i • P ≠ 0) :=
    Transfer.integral_xy (a := a) hU hh (i • P) h (hP i h)
  obtain ⟨Q,hQ,u,hu,hq⟩ := reducePoint R a P ho hi
  have hn : P ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at ho
    omega
  refine ⟨Q,hQ,?_⟩
  rw [← hq]
  apply Transfer.fixed_down (R := R)
  rw [hu]
  simpa only [one_smul] using hP 1 (by simpa only [one_smul] using hn)

end BinaryCM

