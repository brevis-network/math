import BinarySecant.DualUnique

/-!
# Rationality of the linear presentation

Twisted Frobenius interchanges the rulings on the source. On the
two middle pencils it acts on the entries without transposition.
Fixing the image at the origin determines the common scalar of a
presentation, so this normalization intertwines both actions exactly.
-/

noncomputable section

namespace BinarySecant.Dual

variable {K G : Type*} [Field K] [AddCommGroup G]

private theorem map_scalar (φ : K ≃+* K) (a : K) (X : M K) :
    φ.mapMatrix (a • X) = (φ a) • φ.mapMatrix X := by
  ext i j
  exact map_mul φ a (X i j)

theorem map_point (φ : K ≃+* K) (x y : Option K) :
    φ.mapMatrix (point x y).transpose = point (y.map φ) (x.map φ) := by
  ext i j
  change φ (point x y j i) = _
  cases x <;> cases y <;> fin_cases i <;> fin_cases j <;>
    simp [point,seg,vector,map_mul,mul_comm]

theorem map_splitForm (φ : K ≃+* K) (x y : Option K) :
    φ.mapMatrix (splitForm x y) = splitForm (x.map φ) (y.map φ) := by
  ext i j
  change φ (splitForm x y i j) = _
  cases x <;> cases y <;> fin_cases i <;> fin_cases j <;>
    simp [splitForm,seg,vector,map_mul]

/-- The linear map obtained by conjugating the two actions. -/
def twisted (φ : K ≃+* K) (F : M K →ₗ[K] M K) : M K →ₗ[K] M K where
  toFun X := φ.symm.mapMatrix (F (φ.mapMatrix X.transpose))
  map_add' X Y := by rw [Matrix.transpose_add,map_add,map_add,map_add]
  map_smul' a X := by
    rw [Matrix.transpose_smul,map_scalar,map_smul,map_scalar,φ.symm_apply_apply]
    rfl

namespace Chart

variable {C : Chart G K} {r : G} {F : M K ≃ₗ[K] M K}

/-- Normalize the output at the origin of the group. -/
theorem Presents.normalized (h : C.Presents r F.toLinearMap) :
    ∃ F' : M K ≃ₗ[K] M K, C.Presents r F'.toLinearMap ∧
      F' (C.j 0) = splitForm (C.h (0+r)) (C.h (0-r)) := by
  obtain ⟨a,ha,he⟩ := h 0
  let G' := F.trans (LinearEquiv.smulOfUnit (Units.mk0 a ha)⁻¹)
  have hg (z) : G' z = a⁻¹ • F.toLinearMap z := rfl
  refine ⟨G',?_,?_⟩
  · intro t
    obtain ⟨b,hb,hb'⟩ := h t
    refine ⟨a⁻¹*b,mul_ne_zero (inv_ne_zero ha) hb,?_⟩
    change G' _ = _
    rw [hg,hb',smul_smul]
  · rw [hg,he,smul_smul,inv_mul_cancel₀ ha,one_smul]

theorem Presents.descend [Infinite G] (h : C.Presents r F.toLinearMap)
    (hc : C.FiniteZeros) (σ : G →+ G) (φ : K ≃+* K) (hr : σ r = r)
    (hu : ∀ t, C.u (σ t) = (C.v t).map φ)
    (hv : ∀ t, C.v (σ t) = (C.u t).map φ)
    (hh : ∀ t, C.h (σ t) = (C.h t).map φ) :
    ∃ F' : M K ≃ₗ[K] M K, C.Presents r F'.toLinearMap ∧
      ∀ x : Option K, (x.map φ).map φ = x → ∀ i j,
        φ (F' (point x (x.map φ)) i j) = F' (point x (x.map φ)) i j := by
  obtain ⟨L,hL,h₀⟩ := h.normalized
  let H := twisted φ L.toLinearMap
  have hc' (t : G) : φ.mapMatrix (C.j t).transpose = C.j (σ t) := by
    rw [Chart.j,Chart.j,map_point,hu,hv]
  have hu' (t) : φ.mapMatrix (splitForm (C.h (t+r)) (C.h (t-r))) =
      splitForm (C.h (σ t+r)) (C.h (σ t-r)) := by
    rw [map_splitForm,← hh,← hh,map_add,map_sub,hr]
  have hφ (X : M K) : φ.mapMatrix (H X) = L (φ.mapMatrix X.transpose) := by
    ext i j
    exact φ.apply_symm_apply _
  have hh' : C.Presents r H := by
    intro t
    obtain ⟨a,ha,he⟩ := hL (σ t)
    refine ⟨φ.symm a,(map_ne_zero_iff _ φ.symm.injective).mpr ha,?_⟩
    apply φ.mapMatrix.injective
    rw [hφ,hc',map_scalar,φ.apply_symm_apply,hu']
    exact he
  obtain ⟨c,_,he⟩ := hL.unique hh' hc
  have hone : c = 1 := by
    apply smul_left_injective K (splitForm_ne (C.h (0+r)) (C.h (0-r)))
    dsimp only
    rw [one_smul,← h₀,← he]
    apply φ.mapMatrix.injective
    rw [hφ,hc',map_zero,h₀,hu',map_zero]
  refine ⟨L,hL,?_⟩
  intro x hx i j
  have eq := hφ (point x (x.map φ))
  rw [he,hone,one_smul,map_point,hx] at eq
  exact congrFun (congrFun eq i) j

end Chart
end BinarySecant.Dual
