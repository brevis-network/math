import BinaryCircle.PlaneEvaluation

/-!
# Local contact in the plane pencil

This alternative to the global degree calculation only uses kernels
over the residue field and a lift to the first infinitesimal neighborhood
at a repeated factor. The two pieces add even when both bundles have
the same repeated factor. A split repeated fiber needs no lift.
-/

noncomputable section

namespace BinaryCircle.PlaneSection

open Matrix PowerSeries Plane

variable {K Γ : Type*} [Field K]

/-- A primitive vector in the kernel modulo the square of the local
uniformizer. Higher coefficients of the vector are irrelevant. -/
def Contact (A : M K⟦X⟧) : Prop :=
  ∃ v : V K⟦X⟧, reduceVec v ≠ 0 ∧ ∀ i, X^2 ∣ (A *ᵥ v) i

theorem Contact.order {A : M K⟦X⟧} (h : Contact A) : 2 ≤ A.det.order := by
  obtain ⟨v,hv,hd⟩ := h
  obtain ⟨i,hi⟩ : ∃ i, constantCoeff (v i) ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  have hmul : X^2 ∣ (A.adjugate *ᵥ A *ᵥ v) i := by
    change X^2 ∣ ∑ j, A.adjugate i j * (A *ᵥ v) j
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (hd j) _
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at hmul
  have ho := nat_le_order _ 2 (X_pow_dvd_iff.mp hmul)
  have hz : (v i).order = 0 := not_ne_iff.mp (fun he =>
    hi (order_ne_zero_iff_constCoeff_eq_zero.mp he))
  simpa only [order_mul,hz,add_zero,Nat.cast_ofNat] using ho

/-- A rank-zero special fiber makes both products in the determinant
vanish to order at least two. -/
theorem zero_fiber_order {A : M K⟦X⟧} (h : fiber A = 0) : 2 ≤ A.det.order := by
  have hj (i j : Fin 2) : 1 ≤ (A i j).order :=
    one_le_order_iff_constCoeff_eq_zero.mpr (congrFun (congrFun h i) j)
  rw [det_fin_two,sub_eq_add_neg]
  apply le_trans _ (min_order_le_order_add _ _)
  rw [order_neg,order_mul,order_mul]
  exact le_min (by simpa only [one_add_one_eq_two] using add_le_add (hj 0 0) (hj 1 1))
    (by simpa only [one_add_one_eq_two] using add_le_add (hj 0 1) (hj 1 0))

theorem full_kernel_order {A : M K⟦X⟧} (h : nullity (fiber A) = 2) :
    2 ≤ A.det.order := by
  have ht : (fiber A).mulVecLin.ker = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa only [nullity,Module.finrank_pi,Fintype.card_fin] using h
  apply zero_fiber_order
  ext i j
  have hz : fiber A *ᵥ Pi.single j 1 = 0 := by
    rw [← Matrix.mulVecLin_apply,LinearMap.ker_eq_top.mp ht,LinearMap.zero_apply]
  rw [Matrix.mulVec_single_one] at hz
  exact congrFun hz i

/-- The first Taylor coefficient matrix in the chosen frames. -/
def slope (A : M K⟦X⟧) : M K := Matrix.of fun i j => coeff 1 (A i j)

/-- A solution of the linearized kernel equations gives contact. -/
theorem Contact.of_linear {A : M K⟦X⟧} {v w : V K} (hv : v ≠ 0)
    (hk : fiber A *ᵥ v = 0) (hl : slope A *ᵥ v + fiber A *ᵥ w = 0) : Contact A := by
  let z : V K⟦X⟧ := fun i => C (v i) + X*C (w i)
  have hz : reduceVec z = v := by ext i; simp [reduceVec,z]
  refine ⟨z,hz ▸ hv,fun i => X_pow_dvd_iff.mpr ?_⟩
  intro j hj
  interval_cases j
  · simpa [mulVec,dotProduct,Fin.sum_univ_two,fiber,z] using congrFun hk i
  · have he := congrFun hl i
    simp [mulVec,dotProduct,Fin.sum_univ_two,fiber,slope] at he
    simp [mulVec,dotProduct,Fin.sum_univ_two,coeff_one_mul,z]
    linear_combination he


variable {A B : Γ → M K⟦X⟧} {p p' : Γ × Γ} [DecidableEq Γ]

/-- Two single kernels or one kernel with first-order contact are
sufficient for the two required orders. -/
structure LocalPair (A : Γ → M K⟦X⟧) (p : Γ × Γ) : Prop where
  point : ∀ t, t = p.1 ∨ t = p.2 → nullity (fiber (A t)) ≠ 0
  repeated : p.1 = p.2 → nullity (fiber (A p.1)) = 2 ∨ Contact (A p.1)

omit [DecidableEq Γ] in
private theorem at_least_one {A : M K⟦X⟧} (h : nullity (fiber A) ≠ 0) :
    1 ≤ A.det.order :=
  one_le_order_iff_constCoeff_eq_zero.mpr
    (order_ne_zero_iff_constCoeff_eq_zero.mp ((det_order_ne A).mpr h))

theorem LocalPair.order (h : LocalPair A p) (t : Γ) :
    ((pair p).count t : ℕ∞) ≤ (A t).det.order := by
  unfold pair
  by_cases h₁ : p.1 = t
  · by_cases h₂ : p.2 = t
    · have hrep := h.repeated (h₁.trans h₂.symm)
      have ho := hrep.elim full_kernel_order Contact.order
      simpa [h₁,h₂] using ho
    · simpa [h₁,h₂,Ne.symm h₂] using at_least_one (h.point t (Or.inl h₁.symm))
  · by_cases h₂ : p.2 = t
    · simpa [h₁,h₂,Ne.symm h₁] using at_least_one (h.point t (Or.inr h₂.symm))
    · simp [Ne.symm h₁,Ne.symm h₂]

variable {U : Covers Γ K} {B₀ : Raw K} {x y : Γ → SeriesPair K}

/-- Only lower bounds on the two orders are used. At a common
repeated point their sum gives all four required coefficients. -/
theorem local_vanishes
    (hx : ∀ t, (U.left.jet t).Coord (x t)) (hy : ∀ t, (U.right.jet t).Coord (y t))
    (hc : Composition (fun t => Covers.section B₀ (x t) (y t)) A B)
    (hA : LocalPair A p) (hB : LocalPair B p') :
    U.Vanishes B₀ (pair p + pair p') := by
  intro t n hn
  have hlt := hn.trans_le (Multiset.count_le_card _ _)
  rw [Multiset.card_add,pair_card,pair_card] at hlt
  rw [← U.coeff_section B₀ t (hx t) (hy t) hlt]
  apply coeff_of_lt_order
  have h₀ := ENat.natCast_lt_natCast.mpr hn
  rw [Multiset.count_add,Nat.cast_add] at h₀
  rw [associated_order (hc t),det_mul,order_mul,add_comm]
  exact lt_of_lt_of_le h₀ (add_le_add (hA.order t) (hB.order t))

open Boundary

variable {T X₀ I R L : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [Field L] {D : Data T Γ X₀ I R} {W W' : Semistable T Γ}
  {m m' : Γ → ℕ} {q : ℕ} {v w : K × K}

/-- This gives the sectionData input of the geometric modification
row directly from the fiber evaluations. The two remaining contact
inputs occur only for coincident line factors. -/
theorem section_of_contact [CharP K 2]
    {ρ : K →+* L} {J : Fin 2 → M L} {ι : Γ → V L}
    (hx : ∀ t, (U.left.jet t).Coord (x t)) (hy : ∀ t, (U.right.jet t).Coord (y t))
    (frames : ∀ t, Frames q v w (x t) (y t) (A t) (B t))
    (H : Generic A (W.labels D) ρ J ι)
    (hμ : ∀ t i, reduceVec ((frames t).flags i) ≠ 0)
    (hw : W'.Profile D m') (hm : ∀ t, Module.finrank K (frames t).flagged = m' t)
    (ha : (W.labels D).1 = (W.labels D).2 → Contact (A (W.labels D).1))
    (hb : (W'.labels D).1 = (W'.labels D).2 →
      m' (W'.labels D).1 ≠ 2 → Contact (B (W'.labels D).1)) :
    ∀ p p', W.matches D p → W'.matches D p' →
      U.Vanishes (plane q v w) (four p.1 p.2 p'.1 p'.2) := by
  intro p p' hp hp'
  rw [four_eq]
  change U.Vanishes _ (pair p + pair p')
  rw [pair_matches hp,pair_matches hp']
  refine local_vanishes hx hy (A:=A) (B:=B) (fun t => (frames t).associated)
    ⟨fun t => (H.first_arrow.support t).mpr,fun e => Or.inr (ha e)⟩ ⟨?_,?_⟩
  · intro t ht
    rw [(frames t).nullity_eq (hμ t),hm]
    exact (profile_support hw t).mpr ht
  · intro e
    rw [(frames _).nullity_eq (hμ _),hm]
    exact or_iff_not_imp_left.mpr (hb e)

end BinaryCircle.PlaneSection
