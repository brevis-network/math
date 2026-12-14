import BinarySecant.Dual
import BinaryCircle.PlaneExists
import BinaryCircle.Double
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The two translated pencils as linear coordinates on a quartic

All three geometric pencils are explicit translates of the projective
horizontal coordinate followed by a Möbius map.  We use the transpose of
the quartic change of basis, so the coordinate changes constructed here
act on points rather than plane equations.  Both charts use the same
degree-four coordinates at the half of the pencil sum.
-/

noncomputable section

namespace BinarySecant.Tensor

open BinarySecant.Dual BinaryCircle.Plane BinaryHecke.Model

variable {K : Type*} [Field K]

def row (X : M K) : Row K := ![X 0 0, X 0 1, X 1 0, X 1 1]

theorem row_seg (u v : V K) : row (seg u v) = segre u v := rfl

theorem hit_smul (B : Raw K) (a : K) (X : M K) :
    hit B (row (a • X)) = a * hit B (row X) := by
  simp [hit,row]
  ring

theorem detect {X Y : M K} (h : ∀ B : Raw K, hit B (row X) = hit B (row Y)) :
    X = Y := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [hit,row] using h ⟨1,0,0,0⟩
  · simpa [hit,row] using h ⟨0,1,0,0⟩
  · simpa [hit,row] using h ⟨0,0,1,0⟩
  · simpa [hit,row] using h ⟨0,0,0,1⟩

private theorem hit_diff (B D : Raw K) (a b : K) (X : M K) :
    hit ⟨a*B.e-b*D.e,a*B.t-b*D.t,a*B.u-b*D.u,a*B.f-b*D.f⟩ (row X) =
      a*hit B (row X) - b*hit D (row X) := by
  simp only [hit]
  ring

/-- Coincidence of all plane tests determines a point up to scale. -/
theorem proportional {X Y : M K} (hY : Y ≠ 0)
    (h : ∀ B : Raw K, hit B (row X) = 0 ↔ hit B (row Y) = 0) :
    ∃ a : K, a ≠ 0 ∧ X = a • Y := by
  have hn : ∃ D : Raw K, hit D (row Y) ≠ 0 := by
    by_contra! he
    exact hY (detect (fun D => by rw [he]; simp [hit,row]))
  obtain ⟨D,hD⟩ := hn
  refine ⟨hit D (row X) / hit D (row Y), div_ne_zero (mt (h D).mp hD) hD, ?_⟩
  apply detect
  intro B
  have ht := h ⟨hit D (row Y)*B.e-hit B (row Y)*D.e,
    hit D (row Y)*B.t-hit B (row Y)*D.t, hit D (row Y)*B.u-hit B (row Y)*D.u,
    hit D (row Y)*B.f-hit B (row Y)*D.f⟩
  rw [hit_diff,hit_diff] at ht
  have e := sub_eq_zero.mp (ht.mpr (by ring))
  rw [hit_smul,div_mul_eq_mul_div,eq_div_iff hD,mul_comm, e,mul_comm]

def core (a D c : K) : M K →ₗ[K] M K where
  toFun X :=
    !![a^2*X 0 0+c^2*X 1 1, a*(X 0 0+X 0 1)+D*X 1 0;
       a*(X 0 0+X 0 1)+(D+a)*X 1 0, X 0 0+a^2*X 1 1]
  map_add' X Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' z X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

theorem core_hit (a D c : K) (B : Raw K) (X : M K) :
    hit B (row (core a D c X)) = hit (Segre.convert a D c B) (row X) := by
  simp [core,hit,row,Segre.convert]
  ring

def coreEquiv [CharP K 2] {a c : K} (ha : a ≠ 0) (hc : a^2 + c ≠ 0) (D : K) :
    M K ≃ₗ[K] M K := by
  have inj : Function.Injective (core a D c) := by
    intro X Y e
    apply detect
    intro B
    obtain ⟨W,rfl⟩ := Segre.convert_surjective ha hc D B
    rw [← core_hit,← core_hit,e]
  exact LinearEquiv.ofBijective _ ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

@[simp] theorem coreEquiv_apply [CharP K 2] {a c : K} (ha : a ≠ 0)
    (hc : a^2 + c ≠ 0) (D : K) (X : M K) :
    coreEquiv ha hc D X = core a D c X := rfl


def rep (A : Mobius K) : M K := !![A.a,A.b; A.c,A.d]

theorem rep_isUnit (A : Mobius K) : IsUnit (rep A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  exact A.nz

def moveL (A B : Mobius K) : M K →ₗ[K] M K where
  toFun X := rep A * X * (rep B).transpose
  map_add' X Y := by simp [mul_add,add_mul]
  map_smul' z X := by simp

/-- Independent projectivities on the two rulings. -/
def move (A B : Mobius K) : M K ≃ₗ[K] M K := by
  have inj : Function.Injective (moveL A B) := by
    intro X Y h
    have hv : IsUnit (rep B).transpose := (Matrix.isUnit_transpose _).mpr (rep_isUnit B)
    exact (rep_isUnit A).mul_left_cancel (hv.mul_right_cancel h)
  exact LinearEquiv.ofBijective _ ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

theorem move_seg (A B : Mobius K) (u v : V K) :
    move A B (seg u v) = seg (A.apply u) (B.apply v) := by
  change rep A * seg u v * (rep B).transpose = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rep,Matrix.mul_apply,Fin.sum_univ_two,Mobius.apply,seg] <;> ring

def switch (K : Type*) [Field K] : Mobius K := ⟨0,1,1,0,by simp⟩

theorem switch_seg (u v : V K) :
    move (switch K) (switch K) (seg u v) = seg u.swap v.swap := by
  rw [move_seg]
  simp [switch,Mobius.apply]; rfl

theorem normalize [DecidableEq K] {u : V K} (hu : u ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ u = a • vector (direction u) := by
  by_cases h : u.2 = 0
  · refine ⟨u.1,fun e => hu (Prod.ext e h),?_⟩
    ext <;> simp [direction,h,vector]
  · refine ⟨u.2,h,?_⟩
    ext <;> simp [direction,h,vector,mul_div_cancel₀ _ h]

theorem seg_scale (a b : K) (u v : V K) :
    seg (a • u) (b • v) = (a*b) • seg u v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [seg] <;> ring

theorem seg_ne {u v : V K} (hu : u ≠ 0) (hv : v ≠ 0) : seg u v ≠ 0 := by
  intro h
  have he (i j : Fin 2) : (seg u v) i j = 0 := congrArg (fun M : Dual.M K => M i j) h
  by_cases hu₁ : u.1 = 0
  · have hu₂ : u.2 ≠ 0 := fun h' => hu (Prod.ext hu₁ h')
    apply hv
    exact Prod.ext ((mul_eq_zero.mp (he 1 0)).resolve_left hu₂)
      ((mul_eq_zero.mp (he 1 1)).resolve_left hu₂)
  · apply hv
    exact Prod.ext ((mul_eq_zero.mp (he 0 0)).resolve_left hu₁)
      ((mul_eq_zero.mp (he 0 1)).resolve_left hu₁)

theorem normalize_seg [DecidableEq K] {u v : V K} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ seg u v = a • point (direction u) (direction v) := by
  obtain ⟨a,ha,ea⟩ := normalize hu
  obtain ⟨b,hb,eb⟩ := normalize hv
  refine ⟨a*b,mul_ne_zero ha hb,?_⟩
  calc
    _ = seg (a • vector (direction u)) (b • vector (direction v)) := congrArg₂ seg ea eb
    _ = _ := seg_scale a b _ _


section Curve

variable {k : Type*} [Field k] [Algebra k K] [DecidableEq K] [CharP K 2]
  {A C : k}

/-- The four degree-four sections in the frame with poles at the origin. -/
def lift (P : Point K A C) : M K :=
  !![quartic P 0 0,quartic P 0 1;quartic P 0 2,quartic P 0 3]

omit [DecidableEq K] [CharP K 2] in
theorem row_lift (P : Point K A C) : row (lift P) = quartic P 0 := by
  funext i
  fin_cases i <;> rfl

theorem core_lift (P L : Point K A C) (ha : x L ≠ 0) :
    ∃ a : K, a ≠ 0 ∧
      core (x L) (Segre.ordinate L) (algebraMap k K C) (lift P) =
        a • seg (abscissa (P-L)) (abscissa (P+L)) := by
  apply proportional (seg_ne (abscissa_ne_zero _) (abscissa_ne_zero _))
  intro B
  rw [core_hit,row_lift,row_seg]
  have t := Segre.transfer B P L ha
  have e : Segre.quarticValue B P L 0 = 0 ↔ Segre.segreValue B P L 0 = 0 :=
    ⟨fun h => t.1 0 (by decide) (by intro i hi; rwa [Nat.eq_zero_of_le_zero hi]),
     fun h => t.2 0 (by decide) (by intro i hi; rwa [Nat.eq_zero_of_le_zero hi])⟩
  simpa only [Segre.quarticValue,Segre.segreValue,Jet.row,Jet.horizontal_value] using e

def axis (N₁ N₂ : Mobius K) (L : Point K A C)
    (h : (2 • L : Point K A C) ≠ -(2 • L)) : M K ≃ₗ[K] M K :=
  let p := Segre.nonsingular_parameters _ L h rfl
  (coreEquiv p.1 p.2 (Segre.ordinate L)).trans (move N₁ N₂)

theorem axis_lift (N₁ N₂ : Mobius K) (L : Point K A C)
    (h : (2 • L : Point K A C) ≠ -(2 • L)) (t Z : Point K A C) :
    ∃ a : K, a ≠ 0 ∧ axis N₁ N₂ L h (lift (t-Z)) =
      a • point (cover N₁ (Z+L) t) (cover N₂ (Z-L) t) := by
  obtain ⟨a,ha,ea⟩ := core_lift (t-Z) L (Segre.nonsingular_parameters _ L h rfl).1
  obtain ⟨b,hb,eb⟩ := normalize_seg
    (N₁.apply_ne_zero (abscissa_ne_zero (t-Z-L)))
    (N₂.apply_ne_zero (abscissa_ne_zero (t-Z+L)))
  refine ⟨a*b,mul_ne_zero ha hb,?_⟩
  rw [axis,LinearEquiv.trans_apply,coreEquiv_apply,ea,map_smul,move_seg,eb,smul_smul]
  rw [show t-Z-L = t-(Z+L) by abel,show t-Z+L = t-(Z-L) by abel]
  rfl

/-- The evaluation coordinates exist on the whole ambient space and
apply to every geometric point, including poles of any pencil. -/
theorem exists_equiv (Γ : Dual.Chart (Point K A C) K)
    (Z L r : Point K A C) (N₁ N₂ N : Mobius K)
    (hu : Γ.u = cover N₁ (Z+L)) (hv : Γ.v = cover N₂ (Z-L))
    (hh : Γ.h = cover N Z)
    (hL : (2 • L : Point K A C) ≠ -(2 • L)) (hr : (2 • r : Point K A C) ≠ -(2 • r)) :
    ∃ F : M K ≃ₗ[K] M K, Γ.Presents r F.toLinearMap := by
  have hnr : (2 • (-r) : Point K A C) ≠ -(2 • (-r)) := by
    rw [smul_neg,neg_neg]
    exact Ne.symm hr
  let U := axis N₁ N₂ L hL
  let V := axis N N (-r) hnr
  let S := move (switch K) (switch K)
  let F := (U.symm.trans V).trans S
  refine ⟨F,?_⟩
  intro t
  obtain ⟨a,ha,ea⟩ := axis_lift N₁ N₂ L hL t Z
  obtain ⟨b,hb,eb⟩ := axis_lift N N (-r) hnr t Z
  have e₁ : U (lift (t-Z)) = a • Γ.j t := by
    rw [Dual.Chart.j,hu,hv]
    exact ea
  have e₂ : V (lift (t-Z)) = b • point (Γ.h (t+r)) (Γ.h (t-r)) := by
    rw [hh,cover,cover,
      show t+r-Z = t-(Z+ -r) by abel,show t-r-Z = t-(Z- -r) by abel]
    exact eb
  have e₃ : F (U (lift (t-Z))) = b • splitForm (Γ.h (t+r)) (Γ.h (t-r)) := by
    rw [show F (U (lift (t-Z))) = S (V (lift (t-Z))) by simp [F],e₂,map_smul]
    exact congrArg (b • ·) (switch_seg _ _)
  rw [e₁,map_smul] at e₃
  refine ⟨a⁻¹*b,mul_ne_zero (inv_ne_zero ha) hb,?_⟩
  change F (Γ.j t) = _
  rw [← smul_smul,← e₃,inv_smul_smul₀ ha]

end Curve

end BinarySecant.Tensor

