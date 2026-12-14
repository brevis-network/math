import BinaryCircle.PlaneEvaluation
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Local projective coordinates and unit factors

The two projective coordinates on the parameter curve may be lifted
independently. A nowhere-zero local generator over a power series ring
differs from any primitive lift of its direction by a unit. These two
units, and the choices of generators of the flag quotients, can be
absorbed without changing either arrow or any flagged subspace.
-/

noncomputable section

namespace BinaryCircle.PlaneSection

open Matrix PowerSeries

variable {K : Type*} [Field K]

theorem reduce_smul (a : PowerSeries K) (v : V (PowerSeries K)) :
    reduceVec (a • v) = constantCoeff a • reduceVec v := by
  funext i
  exact map_mul constantCoeff a (v i)

theorem fiber_smul (a : PowerSeries K) (U : M (PowerSeries K)) :
    fiber (a • U) = constantCoeff a • fiber U := by
  ext i j
  exact map_mul constantCoeff a (U i j)

/-- Equality of two projective lifts, including at infinity. -/
theorem primitive_scale {u v : V (PowerSeries K)}
    (hu : reduceVec u ≠ 0) (hv : reduceVec v ≠ 0) (he : wedge u v = 0) :
    ∃ a : (PowerSeries K)ˣ, v = a.val • u := by
  obtain ⟨i,hi⟩ : ∃ i, constantCoeff (u i) ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨a,ha⟩ := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hi)
  have hh : a.val • v = v i • u := by
    rw [ha]
    funext j
    change u i * v j = v i * u j
    have h := sub_eq_zero.mp he
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one] <;>
      first | exact mul_comm _ _ | linear_combination h | linear_combination -h
  let b := (a⁻¹).val * v i
  have hb : v = b • u := by
    dsimp [b]
    rw [mul_smul,← hh,← mul_smul,Units.inv_mul,one_smul]
  have hbn : constantCoeff b ≠ 0 := by
    intro hz
    apply hv
    rw [hb,reduce_smul,hz,zero_smul]
  obtain ⟨c,hc⟩ := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hbn)
  exact ⟨c,by rwa [hc]⟩

/-- The wedge quotient and the two projective lifts can all be
presented in arbitrary local generators. -/
structure LocalFrames (q : ℕ) (v w : K × K) (x y : SeriesPair K)
    (A B : M (PowerSeries K)) where
  eval : Fin 2 → M (PowerSeries K)
  maps : Fin 2 → Fin 2 → M (PowerSeries K)
  flags : Fin 2 → V (PowerSeries K)
  embeddings : Fin 2 → V (PowerSeries K)
  rows : Fin 2 → (PowerSeries K)ˣ
  cols : Fin 2 → (PowerSeries K)ˣ
  quotients : Fin 2 → (PowerSeries K)ˣ
  primitive : ∀ i, reduceVec (coordinates x y i) ≠ 0
  nowhere : ∀ i, reduceVec (embeddings i) ≠ 0
  direction : ∀ i, wedge (coordinates x y i) (embeddings i) = 0
  first : ∀ i j, eval i *ᵥ A.col j = (maps i j).adjugate *ᵥ embeddings i
  second : ∀ i (u : V (PowerSeries K)),
    (B *ᵥ u) i = (quotients i).val * wedge (eval i *ᵥ u) (flags i)
  fixed : ∀ i j, maps i j *ᵥ flags i =
    ((rows i).val * (cols j).val) • columns q v w i j

namespace LocalFrames

variable {q : ℕ} {v w : K × K} {x y : SeriesPair K} {A B : M (PowerSeries K)}
    (H : LocalFrames q v w x y A B)

def scale (i : Fin 2) : (PowerSeries K)ˣ :=
  (primitive_scale (H.primitive i) (H.nowhere i) (H.direction i)).choose

theorem scale_spec (i : Fin 2) :
    H.embeddings i = (H.scale i).val • coordinates x y i :=
  (primitive_scale (H.primitive i) (H.nowhere i) (H.direction i)).choose_spec

private theorem wedge_scale (u v : V (PowerSeries K)) (a b : (PowerSeries K)ˣ) :
    wedge ((a⁻¹).val • u) ((b*a).val • v) = b.val * wedge u v := by
  simp only [wedge,Pi.smul_apply,smul_eq_mul,Units.val_mul]
  linear_combination (b.val * (u 0 * v 1 - u 1 * v 0)) * Units.inv_mul a

/-- The same A and B work for both projections, even if their local
coordinates are normalized by different units. -/
def frames : Frames q v w x y A B where
  eval i := ((H.scale i)⁻¹).val • H.eval i
  maps := H.maps
  flags i := (H.quotients i * H.scale i).val • H.flags i
  rows i := H.quotients i * H.scale i * H.rows i
  cols := H.cols
  first i j := by
    rw [smul_mulVec,H.first,H.scale_spec,mulVec_smul,← mul_smul,Units.inv_mul,one_smul]
  second i u := by
    rw [smul_mulVec,wedge_scale,H.second]
  fixed i j := by
    rw [mulVec_smul,H.fixed,← mul_smul,← mul_assoc,← Units.val_mul]

/-- The subspace before normalizing the chart generators. -/
def flagged : Submodule K (V K) :=
  ⨅ i, (Submodule.span K {reduceVec (H.flags i)}).comap (fiber (H.eval i)).mulVecLin

theorem flagged_eq : H.frames.flagged = H.flagged := by
  ext z
  rw [Frames.flagged,flagged,Submodule.mem_iInf,Submodule.mem_iInf]
  apply forall_congr'
  intro i
  have h := isUnit_iff_constantCoeff.mp (H.quotients i * H.scale i).isUnit
  have hg := isUnit_iff_constantCoeff.mp ((H.scale i)⁻¹).isUnit
  rw [Submodule.mem_comap,Submodule.mem_comap,mulVecLin_apply,mulVecLin_apply]
  dsimp only [frames]
  rw [reduce_smul,Submodule.span_singleton_smul_eq h,fiber_smul,smul_mulVec,
    Submodule.smul_mem_iff _ hg.ne_zero]

theorem flags_ne (h : ∀ i, reduceVec (H.flags i) ≠ 0) (i : Fin 2) :
    reduceVec (H.frames.flags i) ≠ 0 := by
  dsimp only [frames]
  rw [reduce_smul]
  exact smul_ne_zero (isUnit_iff_constantCoeff.mp (H.quotients i * H.scale i).isUnit).ne_zero (h i)

end LocalFrames

open Boundary Plane

variable {T Γ X I R E : Type*} [AddCommGroup T] [AddCommGroup Γ] [DecidableEq Γ]
  [CommRing R] [Field E] {D : Data T Γ X I R} {W : Semistable T Γ}
  {q : ℕ} {U : Covers Γ K} {v w : K × K} {m m' : Γ → ℕ}

/-- The first and second specialize to the original evaluations, with
the same determinant multiplicities and flag conditions. -/
def Realization.of_local [CharP K 2] {σ : K →+* E} {J : Fin 2 → M E} {ι : Γ → V E}
    {x y : Γ → SeriesPair K} {A B : Γ → M (PowerSeries K)}
    (hx : ∀ t, (U.left.jet t).Coord (x t)) (hy : ∀ t, (U.right.jet t).Coord (y t))
    (F : ∀ t, LocalFrames q v w (x t) (y t) (A t) (B t))
    (hA : DegreeTwo A) (hB : DegreeTwo B)
    (source : W.Profile D m) (H : Generic A (W.labels D) σ J ι)
    (hμ : ∀ t i, reduceVec ((F t).flags i) ≠ 0)
    (hm : ∀ t, Module.finrank K (F t).flagged = m' t) :
    Realization U (plane q v w) m m' :=
  of_evaluations hx hy (fun t => (F t).frames) hA hB source H
    (fun t => (F t).flags_ne (hμ t)) (fun t => ((F t).flagged_eq.symm ▸ hm t))

end BinaryCircle.PlaneSection
