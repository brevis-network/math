import BinaryCircle.JetBounds
import BinaryCircle.FourFifth

/-! # Exact multiplicities of the translated plane section -/

namespace BinaryCircle.Plane.Local

open BinaryHecke.Model PowerSeries

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2]
  [DecidableEq K] {A c : k}

/-- Every zero has exactly the prescribed multiplicity. For a quadruple
point the fifth-coefficient obstruction supplies the final upper bound. -/
theorem plane_order (hc : algebraMap k K c ≠ 0) (M : Mobius K)
    (H R L : Point K A c) (hr : R ≠ -R) (hl : 2 • L = R)
    (P Q U V : Point K A c) (B : Raw K) (hB : B.Nonzero)
    (hv : (translated hc M H 0 R hr).Vanishes B (four P Q U V))
    (T : Point K A c) :
    (Covers.section B (project M (horizontal (T-H)))
      (project M (horizontal (T+R-H)))).order = ((four P Q U V).count T : ℕ∞) := by
  by_cases ht : (four P Q U V).count T < 4
  · exact plane_order_lt_four hc M H R L hr hl P Q U V B hB hv T ht
  have hne : 2 • (T-H) ≠ 2 • (T+R-H) := by
    intro he
    apply hr
    rw [← add_eq_zero_iff_eq_neg]
    calc
      _ = 2 • (T+R-H) - 2 • (T-H) := by abel
      _ = 0 := sub_eq_zero.mpr he.symm
  obtain ⟨i,hi,hn⟩ := no_fifth_project hc M hB hne
  refine le_antisymm ((order_le i hn).trans ?_) (plane_order_lower hc M H R hr P Q U V B hv T)
  exact_mod_cast (show i ≤ (four P Q U V).count T by omega)

end BinaryCircle.Plane.Local
