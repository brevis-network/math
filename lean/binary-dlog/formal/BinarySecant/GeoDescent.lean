import BinarySecant.GeoThree
import BinaryCircle.PlaneBaseChange

/-!
# Descent of the geometric comparison

The plane forms giving the two projective graphs are supplied over the
ground field. We test their directions after scalar extension and recover
the scalar in the ground field from a nonzero matrix entry.
-/

namespace BinarySecant.Geo

open BinaryCircle.Plane

variable {k K : Type*} [Field k] [Field K]

theorem singular_map (ι : k →+* K) (F : Raw k) :
    singular (F.map ι) = ι (singular F) := F.map_disc ι

theorem singular_map_ne (ι : k →+* K) {F : Raw k} (hF : singular F ≠ 0) :
    singular (F.map ι) ≠ 0 := by
  rw [singular_map]
  exact (map_ne_zero_iff ι ι.injective).mpr hF

theorem raw_map_inj (ι : k →+* K) {F H : Raw k} (he : F.map ι = H.map ι) : F = H := by
  ext
  · exact ι.injective (congrArg Raw.e he)
  · exact ι.injective (congrArg Raw.t he)
  · exact ι.injective (congrArg Raw.u he)
  · exact ι.injective (congrArg Raw.f he)

private theorem ratio (ι : k →+* K) {a : K} {u v : k}
    (hv : v ≠ 0) (he : ι u = a * ι v) : ι (u/v) = a := by
  rw [map_div₀,he,mul_div_cancel_right₀ _ ((map_ne_zero_iff _ ι.injective).mpr hv)]

theorem similar_map (ι : k →+* K) {F H : Raw k} (hH : singular H ≠ 0) :
    similar (F.map ι) (H.map ι) ↔ similar F H := by
  constructor
  · rintro ⟨a,ha,he⟩
    have hex : ∃ c, ι c = a := by
      by_cases h : H.e = 0
      · have ht : H.t ≠ 0 := by
          intro hh
          apply hH
          simp [singular,h,hh]
        exact ⟨F.t/H.t,ratio ι ht (congrArg Raw.t he)⟩
      · exact ⟨F.e/H.e,ratio ι h (congrArg Raw.e he)⟩
    obtain ⟨c,hc⟩ := hex
    refine ⟨c,(map_ne_zero_iff _ ι.injective).mp (hc.symm ▸ ha),raw_map_inj ι ?_⟩
    rw [Raw.map_scale,hc,he]
  · rintro ⟨a,ha,rfl⟩
    exact ⟨ι a,(map_ne_zero_iff _ ι.injective).mpr ha,H.map_scale ι a⟩

namespace Pencil

variable {G Y : Type*} [AddCommGroup G]
  {B : Pencil G Y} {v : G → Option K} {r s : G} {x y : Y}

theorem detects_scale {F : Raw K} {c : K} (hc : c ≠ 0) :
    B.Detects v r x (F.scale c) ↔ B.Detects v r x F := by
  simp only [Detects,Raw.scale_eval,mul_eq_zero,or_iff_right hc]

theorem Detects.of_similar {F H : Raw K} (h : B.Detects v r x F)
    (he : similar F H) : B.Detects v r x H := by
  obtain ⟨c,hc,rfl⟩ := he
  exact (detects_scale hc).mp h

variable [CharP K 2]

theorem coincidence_map (ι : k →+* K)
    (hr : B.σ r = r) (hs : B.σ s = s)
    (hr4 : 4 • r ≠ 0) (hs4 : 4 • s ≠ 0)
    (hdiff : 2 • (r-s) ≠ 0) (hsum : 2 • (r+s) ≠ 0)
    (hx : B.Rational x) (hy : B.Rational y)
    (hv : ∀ a b, v a = v b ↔ a = b ∨ a+b = B.b)
    (hnt : ∀ t, B.norm t → t+t ≠ B.b)
    {F H : Raw k}
    (hf : B.Detects v r x (F.map ι)) (hg : B.Detects v s y (H.map ι))
    (hF : singular F ≠ 0) (hH : singular H ≠ 0) :
    similar F H ↔ ∃! t, B.norm t ∧ x = B.f (t-s) ∧ y = B.f (t-r) := by
  rw [← similar_map ι hH]
  exact coincidence hr hs hr4 hs4 hdiff hsum hx hy hv hnt hf hg
    (singular_map_ne ι hF) (singular_map_ne ι hH)

end Pencil
end BinarySecant.Geo

