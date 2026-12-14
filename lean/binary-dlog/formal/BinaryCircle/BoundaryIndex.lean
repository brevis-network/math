import BinaryCircle.BoundaryProjective
import Mathlib.LinearAlgebra.Determinant

/-!
# Modification directions from evaluation at the rational point

The evaluation of each element of the pencil at the modification point
is singular. Scalar uniqueness for maps inducing a single stable target
already makes the kernel map a permutation of rational directions.
-/

noncomputable section

namespace BinaryCircle.Boundary

open LinearMap Module

variable {k : Type*} [Field k]

theorem unique_direction {L : k × k →ₗ[k] k × k} (hL : L ≠ 0)
    {x y : Option k} (hx : L (vec x) = 0) (hy : L (vec y) = 0) : x=y := by
  have hr : finrank k L.range ≠ 0 := by
    rwa [ne_eq,Submodule.finrank_eq_zero,range_eq_bot]
  have he := finrank_range_add_finrank_ker L
  rw [finrank_prod,finrank_self] at he
  have hle : Submodule.span k {vec x} ≤ L.ker :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_ker.mpr hx))
  have hker := Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_span_singleton (Rank.vec_ne x)]
    omega)
  have hv : vec y ∈ L.ker := mem_ker.mpr hy
  rw [← hker,Submodule.mem_span_singleton] at hv
  obtain ⟨c,hc⟩ := hv
  apply Rank.row_unique (Rank.vec_ne y) _ (Rank.row_vec y)
  change Rank.row x (vec y) = 0
  rw [← hc,map_smul,Rank.row_vec,smul_zero]

private theorem exists_kernel {L : k × k →ₗ[k] k × k} (hL : L.det = 0) :
    ∃ x : Option k, L (vec x)=0 := by
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (det_eq_zero_iff_ker_ne_bot.mp hL)
  obtain ⟨x,hx⟩ := Rank.row_exists v
  obtain ⟨c,hc⟩ := Rank.row_zero _ _ hx
  have hne : c ≠ 0 := fun h => hn (by rw [hc,h,zero_smul])
  rw [mem_ker,hc,map_smul] at hv
  exact ⟨x,(smul_eq_zero.mp hv).resolve_left hne⟩

/-- One point of the pencil producing a stable target suffices.
Every other map with the same modification factors through it and
hence is scalar by simplicity of the stable bundle. -/
structure Pencil (k : Type*) [Field k] where
  atPoint : k × k →ₗ[k] k × k →ₗ[k] k × k
  singular : ∀ b, (atPoint (vec b)).det=0
  stable : Option k
  simple : ∀ y : Option k, atPoint (vec stable) (vec y)=0 →
    ∀ b, atPoint (vec b) (vec y)=0 → ∃ c : k, c • vec stable = vec b

namespace Pencil

variable (P : Pencil k)

/-- If a direction is killed by the entire pencil, it is also the
kernel direction of the chosen stable map. -/
theorem no_common (y : Option k) : P.atPoint.flip (vec y) ≠ 0 := by
  intro he
  have h (b : Option k) : P.atPoint (vec b) (vec y)=0 :=
    DFunLike.congr_fun he (vec b)
  have hu (b : Option k) : P.stable = b := by
    obtain ⟨c,hc⟩ := P.simple y (h _) b (h _)
    apply Rank.row_unique (Rank.vec_ne b) _ (Rank.row_vec b)
    change Rank.row P.stable (vec b) = 0
    rw [← hc,map_smul,Rank.row_vec,smul_zero]
  cases (hu none).symm.trans (hu (some 0))

private def point (b : Option k) : Option k := (exists_kernel (P.singular b)).choose

private theorem kills (b : Option k) :
    P.atPoint (vec b) (vec (P.point b))=0 :=
  (exists_kernel (P.singular b)).choose_spec

private theorem injective : Function.Injective P.point := by
  intro x y h
  have hx := P.kills x
  rw [h] at hx
  exact unique_direction (P.no_common (P.point y)) hx (P.kills y)

variable [Finite k]

/-- Kernel directions give a bijection without assuming surjectivity
onto either stable or unstable modifications. -/
def kernel : Equiv.Perm (Option k) :=
  Equiv.ofBijective P.point (Finite.injective_iff_bijective.mp P.injective)

theorem eq_iff (b y : Option k) :
    P.kernel b = y ↔ P.atPoint (vec b) (vec y) = 0 := by
  constructor
  · rintro rfl
    exact P.kills b
  · intro h
    apply P.kernel.symm.injective
    rw [Equiv.symm_apply_apply]
    apply unique_direction (P.no_common y) h
    have he : P.atPoint (vec (P.kernel.symm y)) (vec (P.kernel (P.kernel.symm y)))=0 :=
      P.kills _
    rwa [Equiv.apply_symm_apply] at he

theorem kernel_kills (b : Option k) : P.atPoint (vec b) (vec (P.kernel b)) = 0 :=
  (P.eq_iff _ _).mp rfl

theorem nonzero (b : Option k) : P.atPoint (vec b) ≠ 0 := by
  intro hz
  have h (y : Option k) := (P.eq_iff b y).mpr (by rw [hz,LinearMap.zero_apply])
  cases (h none).symm.trans (h (some 0))

/-- Reindex with the chosen coordinates of the modification fiber. -/
def index {q : ℕ} (e : Option k ≃ Fin (q+1)) : Option k ≃ Fin (q+1) := P.kernel.trans e

theorem index_iff {q : ℕ} (e : Option k ≃ Fin (q+1)) (b y : Option k) :
    P.index e b=e y ↔ P.atPoint (vec b) (vec y)=0 :=
  e.injective.eq_iff.trans (P.eq_iff b y)

end Pencil

end BinaryCircle.Boundary
