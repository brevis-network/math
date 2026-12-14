import BinarySecant.PlaneFrame
import BinarySecant.DualEval
import Mathlib.Tactic.Abel

/-!
# Recovering the plane of a translated row

The chosen first pair consists of distinct points with the same first
direction in the grid. For the second pair the second direction agrees.
The nonzero quadruple of the shift forces the other two directions in
each pair to differ. Thus at least three independent lifts are available
even if the two divisors have a common point.
-/

namespace BinarySecant.PlaneRow

open BinaryCircle.Plane BinarySecant.Dual

variable {G K : Type*} [AddCommGroup G] [Field K]

/-- The linear functional induced by a plane on Segre coordinates. -/
def functional (B : Raw K) : M K →ₗ[K] K where
  toFun X := B.e*X 0 0+B.t*X 0 1+B.u*X 1 0+B.f*X 1 1
  map_add' X Y := by simp only [Matrix.add_apply]; ring
  map_smul' a X := by
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem eval_point (B : Raw K) (x y : Option K) :
    functional B (point x y) = B.eval x y := by
  cases x <;> cases y <;> simp [functional,point,seg,vector,Raw.eval]
  ring

theorem off_plane {B : Raw K} (hn : B.Nonzero) :
    ∃ X, functional B X ≠ 0 := by
  rcases hn with h|h|h|h
  · exact ⟨!![1,0;0,0], by simpa [functional]⟩
  · exact ⟨!![0,1;0,0], by simpa [functional]⟩
  · exact ⟨!![0,0;1,0], by simpa [functional]⟩
  · exact ⟨!![0,0;0,1], by simpa [functional]⟩

variable {C : Chart G K} {F : M K →ₗ[K] M K} {r : G}

/-- The two translated directions together separate any two points. -/
theorem separate (hr : (4:ℕ) • r ≠ 0) {x y : G}
    (hx : C.h (x+r) = C.h (y+r)) (hy : C.h (x-r) = C.h (y-r)) : x = y := by
  by_contra h
  have e := ((C.middle _ _).mp hx).resolve_left (fun e => h (add_right_cancel e))
  have e' := ((C.middle _ _).mp hy).resolve_left (fun e => h (sub_left_injective e))
  apply hr
  calc
    (4:ℕ) • r = ((x+r)+(y+r))-((x-r)+(y-r)) := by abel
    _ = 0 := by rw [e,e',sub_self]

variable [CharP K 2]

theorem has_nonzero (hi : Function.Injective F) (i j : Option K) :
    ∃ w, (linearPair (splitForm i j)).comp F w ≠ 0 := by
  obtain ⟨i',hi'⟩ := exists_ne i
  obtain ⟨j',hj'⟩ := exists_ne j
  obtain ⟨w,hw⟩ := (LinearMap.injective_iff_surjective.mp hi) (splitForm i' j')
  exact ⟨w,by rw [LinearMap.comp_apply,hw,linearPair_apply,ne_eq,split_pair]
              exact not_or.mpr ⟨hi',hj'⟩⟩

theorem at_label (H : C.Presents r F) {x : G} {i j : Option K}
    (h : C.h (x+r) = i ∨ C.h (x-r) = j) :
    (linearPair (splitForm i j)).comp F (C.j x) = 0 := by
  obtain ⟨a,_,e⟩ := H x
  rw [LinearMap.comp_apply,e,map_smul,linearPair_apply,(split_pair _ _ _ _).mpr h,smul_zero]

/-- Three independent points suffice to test the row equation everywhere. -/
theorem three (H : C.Presents r F) (hi : Function.Injective F)
    {x y z : G} {i j : Option K} {B : Raw K} (hB : B.Nonzero)
    (hx : C.h (x+r) = i) (hy : C.h (y+r) = i) (hz : C.h (z-r) = j)
    (hz' : C.h (z+r) ≠ i) (hxy : C.h (x-r) ≠ C.h (y-r))
    (vx : B.eval (C.u x) (C.v x) = 0)
    (vy : B.eval (C.u y) (C.v y) = 0)
    (vz : B.eval (C.u z) (C.v z) = 0)
    (u v : Option K) :
    (raw (F (point u v))).eval i j = 0 ↔ B.eval u v = 0 := by
  have hx' := H x
  have hy' := H y
  rw [hx] at hx'
  rw [hy] at hy'
  rw [← eval_point B] at vx vy vz ⊢
  rw [← pair_eval]
  exact vanish_iff hz'.symm hxy hx' hy' (H z) (has_nonzero hi i j) (off_plane hB)
    (at_label H (Or.inl hx)) (at_label H (Or.inl hy)) (at_label H (Or.inr hz))
    vx vy vz _

/-- A nonzero plane through both translated divisor pairs is exactly the
row selected by the two projective coordinates. No contact-order assumptions
are needed for this zero-locus comparison. -/
theorem four (H : C.Presents r F) (hi : Function.Injective F)
    (hr : (4:ℕ) • r ≠ 0) {x y z w : G} {i j : Option K} {B : Raw K}
    (hB : B.Nonzero) (hxy : x ≠ y) (hzw : z ≠ w)
    (hx : C.h (x+r) = i) (hy : C.h (y+r) = i)
    (hz : C.h (z-r) = j) (hw : C.h (w-r) = j)
    (vx : B.eval (C.u x) (C.v x) = 0)
    (vy : B.eval (C.u y) (C.v y) = 0)
    (vz : B.eval (C.u z) (C.v z) = 0)
    (vw : B.eval (C.u w) (C.v w) = 0)
    (u v : Option K) :
    (raw (F (point u v))).eval i j = 0 ↔ B.eval u v = 0 := by
  have hxy' : C.h (x-r) ≠ C.h (y-r) :=
    fun h => hxy (separate hr (hx.trans hy.symm) h)
  by_cases h : C.h (z+r) = i
  · have hw' : C.h (w+r) ≠ i :=
      fun he => hzw (separate hr (h.trans he.symm) (hz.trans hw.symm))
    exact three H hi hB hx hy hw hw' hxy' vx vy vw u v
  · exact three H hi hB hx hy hz h hxy' vx vy vz u v

end BinarySecant.PlaneRow

