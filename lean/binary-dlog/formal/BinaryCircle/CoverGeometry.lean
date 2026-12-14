import BinaryCircle.SectionData

/-!
# Geometry of the two-coordinate embedding

The projections have involutions with different sums. A coincidence
of both coordinates would impose 2R*=0. At the quadratic points the
twist Frobenius swaps the two coordinates while conjugating them.
All points in the fiber over a quadratic label lie in the fourth
extension, and both coordinates of every lift avoid these labels.
-/

noncomputable section

namespace BinaryCircle.Weight.DoubleCover

variable {T Γ X I R E₁ L : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [AddCommGroup E₁] [Field L] {q : ℕ} {D : Data T Γ X I R} {u : Rˣ}
  {emb : Γ →+ E₁} {π₁ : E₁ →+ E₁}
  (P : DoubleCover D emb π₁ L q)

theorem labels (he : Function.Injective emb) (hl : Function.Injective P.label)
    (j : Bool) (t w : Γ) :
    D.label j t = D.label j w ↔ w = t ∨ w = D.partner j t := by
  rw [← hl.eq_iff,← P.at_label,← P.at_label,P.fiber_iff,← P.partner,
    he.eq_iff,he.eq_iff,sub_left_inj,sub_left_inj]

/-- The translated pair of degree-two projections. -/
def coordinates (j : Bool) (U : E₁) : Option L × Option L :=
  (P.proj j U,P.proj j (U+emb D.A))

theorem no_common_reflection (he : Function.Injective emb) (hne : D.A ≠ -D.A)
    (j : Bool) (U V : E₁) (hv : V = branch D emb (P.center j) j - U) :
    V + emb D.A ≠ branch D emb (P.center j) j - (U+emb D.A) := by
  intro h
  rw [← sub_sub,← hv,sub_eq_add_neg] at h
  exact hne (he (by rw [map_neg]; exact add_left_cancel h))

theorem coordinates_injective (he : Function.Injective emb) (hne : D.A ≠ -D.A)
    (j : Bool) : Function.Injective (P.coordinates j) := by
  intro U V hv
  rw [coordinates,coordinates,Prod.mk.injEq,P.fiber_iff,P.fiber_iff] at hv
  rcases hv with ⟨rfl|hv,hs⟩
  · rfl
  rcases hs with hs|hs
  · exact (add_right_cancel hs).symm
  · exact (P.no_common_reflection he hne j U V hv hs).elim

theorem coordinates_frob (h : D.Valid q u)
    (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t)) (j : Bool) (t : Γ) :
    P.coordinates j (emb (D.σ t-P.center j)) =
      (Plane.frob q (P.proj j (emb (t-P.center j)+emb D.A)),
        Plane.frob q (P.proj j (emb (t-P.center j)))) := by
  have he : D.ι (D.b j) = P.center j + D.σ (P.center j) := by
    rw [← P.trace,D.tr_spec]
  rw [coordinates,Prod.mk.injEq,← P.frob,← P.frob]
  constructor
  · rw [eq_comm,P.fiber_iff]
    right
    rw [map_add π₁,hfr,hfr,branch,he,map_sub D.σ,h.anti]
    simp only [map_add,map_neg,map_sub,two_nsmul]
    abel
  · rw [eq_comm,P.fiber_iff]
    right
    rw [hfr,branch,he,map_sub D.σ]
    simp only [map_add,map_neg,map_sub,two_nsmul]
    abel

theorem z_frob (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t)) (j : Bool) (a : T) :
    Plane.frob q (P.label (D.z j a)) = P.label (D.z j (D.b j-a)) := by
  have ha : D.σ (D.ι a) = D.ι a := (D.fixed _).mpr ⟨a,rfl⟩
  rw [Data.z,Data.z,← P.at_label,← P.at_label,← P.frob,hfr,map_sub D.σ,ha,
    map_sub D.ι,← P.trace,D.tr_spec]
  congr 2
  abel

theorem emb_quadratic (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t)) (t : Γ) :
    π₁ (π₁ (emb t)) = emb t := by
  rw [hfr,hfr,map_neg D.σ,D.invol,neg_neg]

theorem label_quadratic (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t)) (j : Bool) (t : Γ) :
    Plane.frob q (Plane.frob q (P.label (D.label j t))) = P.label (D.label j t) := by
  rw [← P.at_label,← P.frob,← P.frob,emb_quadratic hfr]

theorem avoids (h : D.Valid q u) (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t))
    (j : Bool) (Y : E₁) (hy : π₁ (π₁ (π₁ (π₁ Y))) ≠ Y) (x : X)
    (hx : Plane.frob q (Plane.frob q (P.label x)) = P.label x) :
    P.proj j Y ≠ P.label x ∧ P.proj j (Y+emb D.A) ≠ P.label x := by
  have hf := P.branch_fixed h hfr j
  refine ⟨fun he => hy (P.fourth_of_fiber j x _ hf hx he),fun he => ?_⟩
  have hs := P.fourth_of_fiber j x _ hf hx he
  simp only [map_add π₁,emb_quadratic hfr] at hs
  exact hy (add_right_cancel hs)

theorem affine_coordinates (h : D.Valid q u) (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t))
    (j : Bool) (Y : E₁) (hy : π₁ (π₁ (π₁ (π₁ Y))) ≠ Y) :
    ∃ x y : L, P.coordinates j Y = (some x,some y) := by
  have ha := P.avoids h hfr j Y hy P.infinity (by rw [P.infinity_eq]; rfl)
  rw [P.infinity_eq] at ha
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp ha.1
  obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp ha.2
  exact ⟨x,y,Prod.ext hx hy⟩

end BinaryCircle.Weight.DoubleCover
