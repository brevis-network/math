import BinarySecant.GeoChart
import BinarySecant.DirectionCharts

/-!
# Building the arithmetic chart from the two double covers

The elliptic model supplies the middle direction and the first double
cover. The second coordinate is its translate by the marked point.
The two conjugacies are consequences of the given Frobenius formula.
-/

namespace BinarySecant.Direction

open BinaryCircle BinaryCircle.Weight BinarySecant.Dual

variable {T Γ I R G k K L : Type*}
  [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [AddCommGroup G] [Field k] [Field K] [Field L] [Algebra k L] [Fintype k]
  {D : Data T Γ (Option K) I R} {ed : Γ →+ G} {φ : G →+ G} {q : ℕ}
  (W : Direction D k G L ed (-φ)) (B : DoubleCover D ed φ L q)

/-- No hypothesis on proportionality of forms occurs in the construction. -/
theorem arithmetic (P : Pencil D) (hq : Fintype.card k = q)
    (hi : Function.Injective ed) (hs : ∀ t, ed (D.σ t) = (-φ) (ed t))
    (hf : ∀ t, (-φ) ((-φ) t) = t → ∃ u, ed u = t) {ρ : K →+* L}
    (hl : ∀ x, B.label x = x.map ρ) (ho : Function.Surjective (B.proj true)) :
    Chart.Arithmetic D q (W.chart B) ed (-φ) ρ where
  inj := hi
  comm := hs
  fixed := hf
  hb := rfl
  hA := rfl
  hu t := by
    change B.proj true (ed t-ed (B.center true)) = _
    rw [← map_sub,B.at_label,hl]
  conjugate₁ := W.chart_left_frob B hs P
  conjugate₂ := W.chart_right_frob B hs
  rational t := by
    change W.ν ((-φ) t) = Plane.frob q (W.ν t)
    rw [W.frob,hq]
  onto x := by
    obtain ⟨t,ht⟩ := ho x
    refine ⟨t+ed (B.center true),?_⟩
    change B.proj true (t+ed (B.center true)-ed (B.center true)) = _
    rwa [add_sub_cancel_right]

end BinarySecant.Direction

