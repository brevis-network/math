import BinarySecant.Tensor
import BinaryCircle.FourBound

/-!
# A plane vanishes at at most four geometric points

The explicit change of frame transports a linear form to the four
quartic coordinates.  The norm bound also applies at the point shifted
to the origin.  Thus no condition on a choice of four generic points
is needed for projective descent.
-/

noncomputable section

namespace BinarySecant.Tensor

open BinarySecant.Dual BinaryCircle.Plane BinaryHecke.Model

variable {K : Type*} [Field K]

/-- Plane coefficients of a linear functional on point coordinates. -/
def coefficients (l : M K →ₗ[K] K) : Raw K :=
  ⟨l !![1,0;0,0],l !![0,1;0,0],l !![0,0;1,0],l !![0,0;0,1]⟩

theorem hit_coefficients (l : M K →ₗ[K] K) (X : M K) :
    hit (coefficients l) (row X) = l X := by
  have e : X 0 0 • !![1,0;0,0] + X 0 1 • !![0,1;0,0] +
      X 1 0 • !![0,0;1,0] + X 1 1 • !![0,0;0,1] = X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h := congrArg l e
  simp only [map_add,map_smul,smul_eq_mul] at h
  simpa [hit,coefficients,row,mul_comm] using h

theorem coefficients_ne {l : M K →ₗ[K] K} (hl : l ≠ 0) :
    (coefficients l).Nonzero := by
  by_contra h
  simp only [Raw.Nonzero,ne_eq,not_or,not_not] at h
  apply hl
  ext X
  rw [← hit_coefficients]
  simp [hit,h.1,h.2.1,h.2.2.1,h.2.2.2]

variable {k : Type*} [Field k] [Algebra k K] [DecidableEq K] [CharP K 2]
    {A C : k}

/-- A direct bound on a finite collection of distinct zeros. -/
theorem four_zeros (Γ : Dual.Chart (Point K A C) K) (Z L : Point K A C)
    (N₁ N₂ : Mobius K) (hu : Γ.u = cover N₁ (Z+L)) (hv : Γ.v = cover N₂ (Z-L))
    (hL : (2 • L : Point K A C) ≠ -(2 • L)) (hc : algebraMap k K C ≠ 0)
    (l : M K →ₗ[K] K) (hl : l ≠ 0)
    (S : Finset (Point K A C)) (hS : ∀ t ∈ S, l (Γ.j t) = 0) :
    S.card ≤ 4 := by
  let U := axis N₁ N₂ L hL
  let m := l.comp U.toLinearMap
  have hm : m ≠ 0 := by
    intro hm
    apply hl
    ext X
    obtain ⟨Y,rfl⟩ := U.surjective X
    exact DFunLike.congr_fun hm Y
  let e : Point K A C ↪ Point K A C := ⟨fun t => t-Z,fun _ _ h => sub_left_inj.mp h⟩
  let S' := S.map e
  have hd := Multiset.nodup_iff_count_le_one.mp S'.nodup
  have hz : ∀ t n, n < S'.val.count t → hit (coefficients m) (quartic t n) = 0 := by
    intro t n hn
    have ht := hd t
    have hmem : t ∈ S' := Multiset.count_pos.mp (lt_of_le_of_lt (Nat.zero_le n) hn)
    have hi : n = 0 := by omega
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hmem
    change hit (coefficients m) (quartic (w-Z) n) = 0
    rw [hi,← row_lift,hit_coefficients]
    obtain ⟨a,_,ha⟩ := axis_lift N₁ N₂ L hL w Z
    change l (axis N₁ N₂ L hL (lift (w-Z))) = 0
    rw [ha,map_smul]
    have he : l (point (cover N₁ (Z+L) w) (cover N₂ (Z-L) w)) = 0 := by
      simpa only [Dual.Chart.j,hu,hv] using hS w hw
    rw [he,smul_zero]
  have h := quartic_bound hc (coefficients_ne hm) S'.val
    (fun P => le_trans (hd P) (by decide)) hz
  change S'.card ≤ 4 at h
  simpa only [S',Finset.card_map] using h

theorem finite_zeros (Γ : Dual.Chart (Point K A C) K) (Z L : Point K A C)
    (N₁ N₂ : Mobius K) (hu : Γ.u = cover N₁ (Z+L)) (hv : Γ.v = cover N₂ (Z-L))
    (hL : (2 • L : Point K A C) ≠ -(2 • L)) (hc : algebraMap k K C ≠ 0) :
    ∀ l : M K →ₗ[K] K, l ≠ 0 → Set.Finite {t | l (Γ.j t) = 0} := by
  intro l hl
  by_contra hinf
  obtain ⟨s,hs,hs'⟩ := Set.Infinite.exists_subset_card_eq hinf 5
  have h := four_zeros Γ Z L N₁ N₂ hu hv hL hc l hl s (fun _ h => hs h)
  omega

end BinarySecant.Tensor

