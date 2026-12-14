import BinaryCircle.NuEquiv

/-!
# Compatibility of the two finite coordinate sums with scalar extension

The finite calculation uses the full cyclic orbit of the given Q.
Both traces commute with extension to the geometric point group.
-/

namespace BinaryCircle.Nu

open BinaryHecke BinaryHecke.Model BinaryHecke.KernelOutside BinaryHecke.PairedSum

variable {k K L : Type*} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [Fintype k] [DecidableEq K] [DecidableEq L] {A C : k} {q d n : ℕ}
  {D₀ : Elliptic.Data q d (Point K A C) K}

omit [Fintype k] in
theorem extend_y (P : Point K A C) :
    y (Model.extend K L A C P)=algebraMap K L (y P) := by
  cases P with
  | zero => exact (map_zero _).symm
  | some _ _ _ => rfl

namespace Extension

variable (S : Extension L D₀ n)

theorem extended_outside (U : Point K A C) :
    Outside S.R.D.Q (Model.extend K L A C U) ↔ Outside D₀.Q U := by
  have hh (i : ℕ) : Model.extend K L A C U+i • S.R.D.Q=Model.extend K L A C (U+i • D₀.Q) :=
    by rw [S.Q,map_add,map_nsmul]
  simp only [Outside,hh,ne_eq,map_eq_zero_iff _ Model.extend_injective]

theorem extended_kernel (U : Point K A C) :
    S.R.Z.φ (Model.extend K L A C U)=0 ↔ ¬ Outside D₀.Q U := by
  rw [← S.extended_outside U,not_outside (lt_trans (by decide) S.R.D.large) S.R.D.order]
  exact S.R.Z.kernel _

variable [CharP L 2]

theorem extended_coordinates (he : d=2*n) (U : Point K A C) (hu : Outside D₀.Q U) :
    x (S.R.Z.φ (Model.extend K L A C U))=algebraMap K L (cosetSum x d D₀.Q U) ∧
    y (S.R.Z.φ (Model.extend K L A C U))=algebraMap K L (cosetSum y d D₀.Q U) := by
  obtain ⟨hx,hy⟩ := CoordinateTrace.coordinates he S.R _ ((S.extended_outside U).mpr hu)
  rw [hx,hy,S.Q]
  simp only [cosetSum,map_sum,← extend_x,← extend_y,map_add,map_nsmul,and_self]

theorem marked_coordinates (he : d=2*n) :
    x S.R.Z.A=algebraMap K L (cosetSum x d D₀.Q D₀.P) ∧
    y S.R.Z.A=algebraMap K L (cosetSum y d D₀.Q D₀.P) := by
  rw [Elliptic.Quotient.A,S.P]
  exact S.extended_coordinates he _ D₀.orbit_nonzero

end Extension
end BinaryCircle.Nu
