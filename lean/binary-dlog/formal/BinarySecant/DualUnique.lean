import BinarySecant.Dual
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Uniqueness of a linear presentation of the geometric chart

The quotient of two presentations has every curve vector as an
eigenvector. One eigenvalue must occur infinitely often. A hyperplane
contains only finitely many of the curve vectors, so the corresponding
eigenspace is the whole ambient space.
-/

namespace BinarySecant.Dual

variable {K G : Type*} [Field K] [AddCommGroup G]

theorem point_ne (x y : Option K) : point x y ≠ 0 := by
  intro hz
  cases x <;> cases y
  · exact one_ne_zero (by simpa [point,seg,vector] using congrFun (congrFun hz 0) 0 : (1:K) = 0)
  · exact one_ne_zero (by simpa [point,seg,vector] using congrFun (congrFun hz 0) 1 : (1:K) = 0)
  · exact one_ne_zero (by simpa [point,seg,vector] using congrFun (congrFun hz 1) 0 : (1:K) = 0)
  · exact one_ne_zero (by simpa [point,seg,vector] using congrFun (congrFun hz 1) 1 : (1:K) = 0)

theorem splitForm_ne (x y : Option K) : splitForm x y ≠ 0 := by
  intro hz
  cases x <;> cases y
  · exact one_ne_zero (by simpa [splitForm,seg,vector] using congrFun (congrFun hz 1) 1 : (1:K) = 0)
  · exact one_ne_zero (by simpa [splitForm,seg,vector] using congrFun (congrFun hz 1) 0 : (1:K) = 0)
  · exact one_ne_zero (by simpa [splitForm,seg,vector] using congrFun (congrFun hz 0) 1 : (1:K) = 0)
  · exact one_ne_zero (by simpa [splitForm,seg,vector] using congrFun (congrFun hz 0) 0 : (1:K) = 0)

namespace Chart

variable {C : Chart G K} [Infinite G] {r : G}

/-- A cofinite independence criterion for the embedded curve. -/
def FiniteZeros (C : Chart G K) : Prop :=
  ∀ l : M K →ₗ[K] K, l ≠ 0 → Set.Finite {t | l (C.j t) = 0}

private theorem scalar_of_curve (hc : C.FiniteZeros) (H : Module.End K (M K))
    (h : ∀ t, ∃ a : K, a ≠ 0 ∧ H (C.j t) = a • C.j t) :
    ∃ a : K, a ≠ 0 ∧ ∀ x, H x = a • x := by
  choose a ha he using h
  have hv (t : G) : H.HasEigenvalue (a t) :=
    Module.End.hasEigenvalue_iff.mpr ((Submodule.ne_bot_iff _).mpr
      ⟨C.j t,Module.End.mem_eigenspace_iff.mpr (he t),point_ne _ _⟩)
  let z (t : G) : {μ : K // H.HasEigenvalue μ} := ⟨a t,hv t⟩
  let : Finite {μ : K // H.HasEigenvalue μ} := H.finite_hasEigenvalue
  obtain ⟨b,hb⟩ := Finite.exists_infinite_fiber z
  have hinf : (z ⁻¹' {b}).Infinite := Set.infinite_coe_iff.mp hb
  have hz (t : G) (ht : t ∈ z ⁻¹' {b}) : a t = b.val :=
    congrArg Subtype.val (show z t = b from ht)
  obtain ⟨t,ht⟩ := hinf.nonempty
  refine ⟨b.val,(hz t ht) ▸ ha t,?_⟩
  intro x
  ext i j
  let l := (Matrix.entryLinearMap K K i j).comp (H - b.val • LinearMap.id)
  have hl : l = 0 := by
    by_contra hne
    apply hinf
    refine (hc l hne).subset ?_
    intro w hw
    change l (C.j w) = 0
    simp only [l,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.id_apply,he,hz w hw,sub_self,map_zero]
  have hx := LinearMap.congr_fun hl x
  simpa only [l,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,Matrix.entryLinearMap_apply,Matrix.sub_apply,
    LinearMap.zero_apply,sub_eq_zero] using hx

/-- The proportionality factor is common to all points and all four
coordinates. Only the first presentation is required to be invertible. -/
theorem Presents.unique {F : M K ≃ₗ[K] M K} {L : M K →ₗ[K] M K}
    (h : C.Presents r F.toLinearMap) (g : C.Presents r L) (hc : C.FiniteZeros) :
    ∃ c : K, c ≠ 0 ∧ ∀ x, L x = c • F x := by
  let H := F.symm.toLinearMap.comp L
  have hh (t) : ∃ a : K, a ≠ 0 ∧ H (C.j t) = a • C.j t := by
    obtain ⟨a,ha,ea⟩ := h t
    obtain ⟨b,hb,eb⟩ := g t
    refine ⟨b/a,div_ne_zero hb ha,?_⟩
    apply F.injective
    change F (F.symm (L (C.j t))) = _
    rw [F.apply_symm_apply,eb,map_smul,← F.coe_coe,ea,smul_smul,div_mul_cancel₀ _ ha]
  obtain ⟨c,hc',he⟩ := scalar_of_curve hc H hh
  refine ⟨c,hc',fun x => ?_⟩
  have hx : F.symm (L x) = c • x := he x
  rw [← F.apply_symm_apply (L x),hx,map_smul]

end Chart
end BinarySecant.Dual
