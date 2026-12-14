import BinaryCircle.CoverGeometry
import BinaryCircle.WeightDivisor

/-!
# Support of the two section divisors

The generators are the individual geometric points over the fourth
extension, with both copies allowed at a double point. The statements
also hold after the pole subtractions and after adjoining Frobenius
conjugates, without a disjointness assumption on zeros and poles.
-/

noncomputable section

namespace BinaryCircle.Weight

open FreeAbelianGroup

variable {T Γ X I R E₁ L Z₁ : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [AddCommGroup E₁] [Field L] [AddCommGroup Z₁] {q : ℕ} {D : Data T Γ X I R} {u : Rˣ}
  {emb : Γ →+ E₁} {π₁ : E₁ →+ E₁}

def fourthDiv (π₁ : E₁ →+ E₁) (pt₁ : E₁ → Z₁) : AddSubgroup Z₁ :=
  AddSubgroup.closure {W | ∃ U, π₁ (π₁ (π₁ (π₁ U))) = U ∧ W = pt₁ U}

namespace fourthDiv

theorem point (pt₁ : E₁ → Z₁) (U : E₁) (h : π₁ (π₁ (π₁ (π₁ U))) = U) :
    pt₁ U ∈ fourthDiv π₁ pt₁ :=
  AddSubgroup.subset_closure ⟨U,h,rfl⟩

theorem stable {pt₁ : E₁ → Z₁} (fr : Z₁ →+ Z₁) (hf : ∀ U, fr (pt₁ U) = pt₁ (π₁ U))
    {W : Z₁} (h : W ∈ fourthDiv π₁ pt₁) : fr W ∈ fourthDiv π₁ pt₁ := by
  unfold fourthDiv at h
  induction h using AddSubgroup.closure_induction with
  | mem W h =>
    obtain ⟨U,hU,rfl⟩ := h
    rw [hf]
    exact point pt₁ _ (congrArg π₁ hU)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

theorem support {W : FreeAbelianGroup E₁} (h : W ∈ fourthDiv π₁ of)
    (U : E₁) (hu : U ∈ W.support) : π₁ (π₁ (π₁ (π₁ U))) = U := by
  by_contra hn
  apply (mem_support_iff U _).mp hu
  unfold fourthDiv at h
  clear hu
  induction h using AddSubgroup.closure_induction with
  | mem Z h =>
    obtain ⟨V,hV,rfl⟩ := h
    apply (notMem_support_iff U _).mp
    rw [support_of,Finset.mem_singleton]
    rintro rfl
    exact hn hV
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | neg x _ hx => rw [map_neg,hx,neg_zero]

theorem support_norm {W : FreeAbelianGroup E₁} (h : W ∈ fourthDiv π₁ of)
    (U : E₁) (hu : U ∈ (W + Divisors.conjugate π₁ W).support) :
    π₁ (π₁ (π₁ (π₁ U))) = U :=
  support (add_mem h (stable (pt₁ := of) (π₁ := π₁) (Divisors.conjugate π₁) (fun _ => map_of_apply _) h)) U hu

end fourthDiv

namespace DoubleCover

variable (P : DoubleCover D emb π₁ L q) (h : D.Valid q u)
  (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t)) (pt₁ : E₁ → Z₁)

include hfr in
theorem emb_fourth (t : Γ) : π₁ (π₁ (π₁ (π₁ (emb t)))) = emb t := by
  rw [emb_quadratic hfr,emb_quadratic hfr]

include h hfr in
theorem point_pair_fourth (j : Bool) (x : X)
    (hx : Plane.frob q (Plane.frob q (P.label x)) = P.label x) :
    let v := P.points j x
    π₁ (π₁ (π₁ (π₁ v.1))) = v.1 ∧ π₁ (π₁ (π₁ (π₁ v.2))) = v.2 :=
  ⟨P.fourth_of_fiber j x _ (P.branch_fixed h hfr j) hx (P.points_value j x).1,
   P.fourth_of_fiber j x _ (P.branch_fixed h hfr j) hx (P.points_value j x).2⟩

include h hfr in
theorem fiber_fourth (j : Bool) (x : X)
    (hx : Plane.frob q (Plane.frob q (P.label x)) = P.label x) :
    (P.fibers pt₁).fiber j x ∈ fourthDiv π₁ pt₁ := by
  have hv := P.point_pair_fourth h hfr j x hx
  exact add_mem (fourthDiv.point pt₁ _ hv.1) (fourthDiv.point pt₁ _ hv.2)

include h hfr in
theorem pole_fourth (j : Bool) : (P.fibers pt₁).poles j ∈ fourthDiv π₁ pt₁ :=
  P.fiber_fourth h hfr pt₁ j P.infinity (by rw [P.infinity_eq]; rfl)

include h hfr in
theorem shifted_fourth (j : Bool) : (P.fibers pt₁).shiftedPoles j ∈ fourthDiv π₁ pt₁ := by
  have hv := P.point_pair_fourth h hfr j P.infinity (by rw [P.infinity_eq]; rfl)
  have aux (U : E₁) (hu : π₁ (π₁ (π₁ (π₁ U))) = U) :
      pt₁ (U-emb D.A) ∈ fourthDiv π₁ pt₁ := by
    apply fourthDiv.point
    simp only [map_sub π₁,hu,emb_fourth hfr]
  exact add_mem (aux _ hv.1) (aux _ hv.2)

include hfr in
theorem pair_fourth (j : Bool) (a : T) (i : I) :
    (P.fibers pt₁).pairDiv j a i ∈ fourthDiv π₁ pt₁ :=
  add_mem (fourthDiv.point pt₁ _ (emb_fourth hfr _)) (fourthDiv.point pt₁ _ (emb_fourth hfr _))

include h hfr in
theorem plane_fourth (j : Bool) (a : T) (i k : I) :
    (P.fibers pt₁).plane j a i k ∈ fourthDiv π₁ pt₁ :=
  sub_mem (sub_mem (add_mem (P.pair_fourth hfr pt₁ j _ i) (P.pair_fourth hfr pt₁ j _ k))
    (P.pole_fourth h hfr pt₁ j)) (P.shifted_fourth h hfr pt₁ j)

include h hfr in
theorem graph_fourth [Fintype X]
    (hx : ∀ x, Plane.frob q (Plane.frob q (P.label x)) = P.label x)
    (j : Bool) (a : T) (i k : I) :
    (P.fibers pt₁).graph q j a i k ∈ fourthDiv π₁ pt₁ := by
  apply sub_mem
  · apply AddSubgroup.sum_mem
    intro x _
    exact (fourthDiv π₁ pt₁).nsmul_mem (P.fiber_fourth h hfr pt₁ j x (hx x)) _
  · exact (fourthDiv π₁ pt₁).nsmul_mem (P.pole_fourth h hfr pt₁ j) _

end DoubleCover

end BinaryCircle.Weight
