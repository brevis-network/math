import PauliWalsh

/-!
# Signed projections along one common direction

The direction is chosen from nonzero translations together with a phase
orthogonal to the translation. The number of such directions is computed
exactly. Orthogonal idempotents give a direct sum over the coefficient
field, with no inner product on that field.
-/

noncomputable section

namespace Pauli

open scoped BigOperators
open Classical

variable {K F J : Type} [Field K] [Fintype K] [Fintype J]

/-- The event of nonzero translation and orthogonal phase. -/
def good (K J : Type) [Field K] [Fintype K] [Fintype J] :
    Finset ((J → K) × (J → K)) :=
  Finset.univ.filter fun x => x.1 ≠ 0 ∧ x.2 ⬝ᵥ x.1 = 0

@[simp] theorem mem_good (x : (J → K) × (J → K)) :
    x ∈ good K J ↔ x.1 ≠ 0 ∧ x.2 ⬝ᵥ x.1 = 0 := by
  simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype K] in
private theorem unit_pairing (v : J → K) (hv : v ≠ 0) : ∃ w, w ⬝ᵥ v = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := not_forall.mp fun h => hv (funext h)
  exact ⟨Pi.single i (v i)⁻¹, by rw [single_dotProduct, inv_mul_cancel₀ hi]⟩

private def perpEquiv (v w : J → K) (hw : w ⬝ᵥ v = 1) :
    (J → K) ≃ ({u : J → K // u ⬝ᵥ v = 0} × K) where
  toFun u := (⟨u - (u ⬝ᵥ v) • w, by
    rw [sub_dotProduct, smul_dotProduct, hw, smul_eq_mul, mul_one, sub_self]⟩, u ⬝ᵥ v)
  invFun x := x.1.val + x.2 • w
  left_inv u := sub_add_cancel _ _
  right_inv := by
    rintro ⟨⟨u, hu⟩, t⟩
    simp only [add_dotProduct, smul_dotProduct, hw, hu, smul_eq_mul, mul_one, zero_add,
      add_sub_cancel_right]

/-- All nonzero directions have the same number of admissible phases. -/
theorem card_perp (v : J → K) (hv : v ≠ 0) :
    Fintype.card {u : J → K // u ⬝ᵥ v = 0} * Fintype.card K = Fintype.card (J → K) := by
  obtain ⟨w, hw⟩ := unit_pairing v hv
  rw [← Fintype.card_prod]
  exact (Fintype.card_congr (perpEquiv v w hw)).symm

theorem card_good (K J : Type) [Field K] [Fintype K] [Fintype J] :
    (good K J).card * Fintype.card K =
      (Fintype.card (J → K) - 1) * Fintype.card (J → K) := by
  calc
    _ = ∑ v : J → K, if v ≠ 0 then Fintype.card (J → K) else 0 := by
      rw [good, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v ≠ 0
      · rw [if_pos hv]
        simp only [ne_eq, hv, not_false_eq_true, true_and]
        rw [← Finset.card_filter, ← Fintype.card_subtype]
        exact card_perp v hv
      · simp [hv]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.filter_ne',
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

theorem card_bound (K J : Type) [Field K] [Fintype K] [Fintype J] [Nonempty J] :
    (Fintype.card ((J → K) × (J → K)) : ℝ) ≤
      2 * (Fintype.card K : ℝ) * ((good K J).card : ℝ) := by
  suffices h : Fintype.card ((J → K) × (J → K)) ≤
      2 * Fintype.card K * (good K J).card by exact_mod_cast h
  rw [Fintype.card_prod, mul_assoc, mul_comm (Fintype.card K), card_good, ← mul_assoc]
  have h : 1 < Fintype.card (J → K) := Fintype.one_lt_card
  exact Nat.mul_le_mul_right _ (by omega)

section Orthogonal

variable {E : Type} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

private theorem rdim_sup_disjoint {U W : Submodule F E} (h : Disjoint U W) :
    rdim (U ⊔ W) = rdim U + rdim W := by
  have he := U.finrank_sup_add_finrank_inf_eq W
  rw [h.eq_bot, finrank_bot, add_zero] at he
  unfold rdim
  exact_mod_cast he

omit [Field K] in
/-- Add dimensions of projected images by adjoining one summand at a time.
The previous summands lie in the kernel of the new idempotent. -/
private theorem rdim_projected_sum (V : Submodule F E) (P : K → E →ₗ[F] E)
    (hi : ∀ i u, P i (P i u) = P i u)
    (ho : ∀ i j, i ≠ j → ∀ u, P i (P j u) = 0) :
    rdim (⨆ i, V.map (P i)) = ∑ i, rdim (V.map (P i)) := by
  let W := fun i => V.map (P i)
  have hs (s : Finset K) : rdim (s.sup W) = ∑ i ∈ s, rdim (W i) := by
    induction s using Finset.induction_on with
    | empty => simp [rdim]
    | @insert i s h ih =>
      have hle : s.sup W ≤ LinearMap.ker (P i) := by
        refine Finset.sup_le_iff.mpr fun j hj u hu => ?_
        obtain ⟨w, _, rfl⟩ := Submodule.mem_map.mp hu
        exact LinearMap.mem_ker.mpr (ho i j (fun e => h (e ▸ hj)) w)
      have hd : Disjoint (W i) (s.sup W) := by
        refine Submodule.disjoint_def.mpr fun u hu hs' => ?_
        obtain ⟨w, _, rfl⟩ := Submodule.mem_map.mp hu
        exact (hi i w).symm.trans (LinearMap.mem_ker.mp (hle hs'))
      rw [Finset.sup_insert, rdim_sup_disjoint hd, ih, Finset.sum_insert h]
  simpa only [Finset.sup_univ_eq_iSup] using hs Finset.univ

end Orthogonal

local notation "X" => (J → K)

section Projectors

variable [CharP K 2] (F : Type) [Field F]

/-- The normalized Walsh projector for one character of the label field. -/
def project (x : X × X) (l : K) : (X → F) →ₗ[F] (X → F) :=
  (Fintype.card K : F)⁻¹ •
    ∑ t : K, χ F (t * l) • (walsh F (t • x)).toLinearMap

theorem project_apply (x : X × X) (l : K) (f : X → F) :
    project F x l f =
      (Fintype.card K : F)⁻¹ • ∑ t : K, χ F (t * l) • walsh F (t • x) f := by
  simp only [project, LinearMap.smul_apply, LinearMap.sum_apply, LinearEquiv.coe_coe]

theorem walsh_line (x : X × X) (hx : x ∈ good K J) (t s : K) (f : X → F) :
    walsh F (t • x) (walsh F (s • x) f) = walsh F ((t + s) • x) f := by
  rw [walsh_mul, add_smul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
    ((mem_good x).mp hx).2, smul_zero, χ_zero, one_smul]

/-- Translating the sum by `t` multiplies it by the corresponding character. -/
theorem walsh_project (x : X × X) (hx : x ∈ good K J) (l t : K) (f : X → F) :
    walsh F (t • x) (project F x l f) = χ F (t * l) • project F x l f := by
  rw [project_apply, map_smul, map_sum, smul_comm (χ F (t * l)) (Fintype.card K : F)⁻¹]
  apply congrArg ((Fintype.card K : F)⁻¹ • ·)
  rw [Finset.smul_sum]
  calc
    _ = ∑ s : K, χ F (t * l) • χ F ((t + s) * l) • walsh F ((t + s) • x) f := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, walsh_line F x hx, add_mul, χ_add, smul_smul, ← mul_assoc,
        χ_self, one_mul]
    _ = _ := Equiv.sum_comp (Equiv.addLeft t)
      (fun s => χ F (t * l) • χ F (s * l) • walsh F (s • x) f)

variable [NeZero (2 : F)]

theorem project_sum (x : X × X) (f : X → F) : ∑ l, project F x l f = f := by
  simp only [project_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hs (t : K) : (∑ l : K, χ F (t * l)) = if t = 0 then (Fintype.card K : F) else 0 := by
    simp_rw [mul_comm t]
    exact χ_sum F t
  simp_rw [← Finset.sum_smul, hs]
  rw [Finset.sum_eq_single (0 : K)]
  · rw [if_pos rfl, inv_smul_smul₀ (cardK_ne_zero K F), zero_smul, walsh_zero]
  · intro t _ ht
    rw [if_neg ht, zero_smul]
  · simp

/-- Distinct projectors annihilate one another and each is idempotent. -/
theorem project_project (x : X × X) (hx : x ∈ good K J) (l m : K) (f : X → F) :
    project F x l (project F x m f) = if l = m then project F x m f else 0 := by
  rw [project_apply]
  simp_rw [walsh_project F x hx, smul_smul, ← χ_add, ← mul_add]
  rw [← Finset.sum_smul, χ_sum]
  split
  next h => rw [if_pos (CharTwo.add_eq_zero.mp h), inv_smul_smul₀ (cardK_ne_zero K F)]
  next h => rw [if_neg (mt CharTwo.add_eq_zero.mpr h), zero_smul, smul_zero]

theorem walsh_inversion (x : X × X) (hx : x ∈ good K J) (t : K) (f : X → F) :
    walsh F (t • x) f = ∑ l, χ F (t * l) • project F x l f := by
  have h := congrArg (walsh F (t • x)) (project_sum F x f)
  rw [map_sum] at h
  simpa only [walsh_project F x hx] using h.symm

end Projectors

section Loss

variable [CharP K 2] [Field F] [NeZero (2 : F)]

theorem spread_eq_project (V : Submodule F (X → F)) (x : X × X) (hx : x ∈ good K J) :
    spread (walsh F) (fun _ : K => V) x = ⨆ l, V.map (project F x l) := by
  unfold spread act
  apply le_antisymm
  · refine iSup_le fun t u hu => ?_
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hu
    rw [LinearEquiv.coe_coe, walsh_inversion F x hx]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    exact (le_iSup (fun l => V.map (project F x l)) l) ⟨f, hf, rfl⟩
  · refine iSup_le fun l u hu => ?_
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hu
    rw [project_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_)
    exact (le_iSup (fun t : K => V.map (walsh F (t • x)).toLinearMap) t) ⟨f, hf, rfl⟩

/-- The sum is direct because of the orthogonal idempotents. -/
theorem spread_rank (V : Submodule F (X → F)) (x : X × X) (hx : x ∈ good K J) :
    rdim (spread (walsh F) (fun _ : K => V) x) = ∑ l, rdim (V.map (project F x l)) := by
  rw [spread_eq_project V x hx]
  apply rdim_projected_sum
  · intro i u
    rw [project_project F x hx, if_pos rfl]
  · intro i j hij u
    rw [project_project F x hx, if_neg hij]

/-- The conditional mean loss for a fixed direction is its direct-sum
defect divided by the number of shared characters. -/
theorem loss_eq (V : Submodule F (X → F)) (x : X × X) (hx : x ∈ good K J) :
    (𝔼 l : K, (rdim V - rdim (V.map (project F x l)))) =
      gap (walsh F) (fun _ : K => V) x / (Fintype.card K : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_sub_distrib, gap, spread_rank V x hx]

end Loss

section Restriction

variable [CharP K 2] (F : Type) [Field F]

/-- The actual signed sum on one representative per affine line. There
is no normalization factor in these output coordinates. -/
def foldMap (W : Submodule K X) (x : X × X) (l : K) : (X → F) →ₗ[F] (W → F) where
  toFun f z := ∑ t : K, χ F (t * (l + x.2 ⬝ᵥ z.val)) * f (z.val + t • x.1)
  map_add' f g := by
    funext z
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem foldMap_apply (W : Submodule K X) (x : X × X) (l : K) (f : X → F) (z : W) :
    foldMap F W x l f z = ∑ t : K, χ F (t * (l + x.2 ⬝ᵥ z.val)) * f (z.val + t • x.1) :=
  rfl

/-- Extending any proposed output by zero away from the transversal gives
a preimage. Only the term of index zero survives on the transversal. -/
theorem foldMap_surjective (x : X × X) (hx : x ∈ good K J)
    (W : Submodule K X) (hW : IsCompl W (K ∙ x.1)) (l : K) :
    Function.Surjective (foldMap F W x l) := by
  intro g
  refine ⟨fun y => if h : y ∈ W then g ⟨y, h⟩ else 0, ?_⟩
  funext z
  rw [foldMap_apply, Finset.sum_eq_single (0 : K)]
  · simp
  · intro t _ ht
    have hn : z.val + t • x.1 ∉ W := by
      intro h
      have hm := W.sub_mem h z.property
      rw [add_sub_cancel_left] at hm
      exact smul_ne_zero ht ((mem_good x).mp hx).1
        (Submodule.disjoint_def.mp hW.disjoint _ hm (Submodule.mem_span_singleton.mpr ⟨t, rfl⟩))
    rw [dif_neg hn, mul_zero]
  · simp

variable [NeZero (2 : F)]

theorem foldMap_project (W : Submodule K X) (x : X × X) (l : K) (f : X → F) (z : W) :
    foldMap F W x l f z = (Fintype.card K : F) * project F x l f z.val := by
  change foldMap F W x l f z = ((Fintype.card K : F) • project F x l f) z.val
  rw [foldMap_apply, project_apply, smul_inv_smul₀ (cardK_ne_zero K F)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, walsh_apply, Prod.smul_snd,
    Prod.smul_fst, smul_dotProduct, mul_add, χ_add, mul_assoc]

/-- The projective values on a transversal determine all its other
coordinates through the character action of each translate. -/
theorem ker_foldMap (x : X × X) (hx : x ∈ good K J)
    (W : Submodule K X) (hW : IsCompl W (K ∙ x.1)) (l : K) :
    LinearMap.ker (foldMap F W x l) = LinearMap.ker (project F x l) := by
  apply Submodule.ext
  intro f
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro hf
    funext y
    obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp
      (show y ∈ W ⊔ K ∙ x.1 by rw [hW.sup_eq_top]; exact Submodule.mem_top)
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have h₀ : project F x l f z = 0 := by
      have he := congrFun hf ⟨z, hz⟩
      rw [foldMap_project, Pi.zero_apply] at he
      exact (mul_eq_zero.mp he).resolve_left (cardK_ne_zero K F)
    have he := congrFun (walsh_project F x hx l t f) z
    rw [walsh_apply, Prod.smul_fst, Pi.smul_apply, h₀, smul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (χ_ne_zero F _)
  · intro hf
    funext z
    rw [foldMap_project, hf, Pi.zero_apply, mul_zero, Pi.zero_apply]

variable {F}

/-- Removing the redundant coordinates and the normalization preserves
the dimension on every input subspace. -/
theorem restrict_rank (V : Submodule F (X → F)) (x : X × X) (hx : x ∈ good K J)
    (W : Submodule K X) (hW : IsCompl W (K ∙ x.1)) (l : K) :
    rdim (V.map (foldMap F W x l)) = rdim (V.map (project F x l)) := by
  have h := ((foldMap F W x l).domRestrict V).finrank_range_add_finrank_ker
  have h' := ((project F x l).domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ker_foldMap F x hx W hW] at h
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h'
  exact congrArg Nat.cast (Nat.add_right_cancel (h.trans h'.symm))

theorem fold_loss_eq (V : Submodule F (X → F)) (x : X × X) (hx : x ∈ good K J)
    (W : Submodule K X) (hW : IsCompl W (K ∙ x.1)) :
    (𝔼 l : K, (rdim V - rdim (V.map (foldMap F W x l)))) =
      gap (walsh F) (fun _ : K => V) x / (Fintype.card K : ℝ) := by
  simp_rw [restrict_rank V x hx W hW]
  exact loss_eq V x hx

/-- Every eigenspace has one independent coordinate on each affine line. -/
theorem project_rank (F : Type) [Field F] [NeZero (2 : F)] (x : X × X)
    (hx : x ∈ good K J) (l : K) :
    Module.finrank F (LinearMap.range (project F x l)) = Fintype.card X / Fintype.card K := by
  obtain ⟨W, hW⟩ := (K ∙ x.1).exists_isCompl
  have hr := restrict_rank (⊤ : Submodule F (X → F)) x hx W hW.symm l
  rw [Submodule.map_top, Submodule.map_top,
    LinearMap.range_eq_top.mpr (foldMap_surjective F x hx W hW.symm l)] at hr
  unfold rdim at hr
  rw [finrank_top, Module.finrank_pi] at hr
  rw [← Nat.cast_injective (R := ℝ) hr]
  have hc := Fintype.card_congr (W.prodEquivOfIsCompl _ hW.symm).toEquiv
  rw [Fintype.card_prod, ← Fintype.card_congr
    (LinearEquiv.toSpanNonzeroSingleton K X x.1 ((mem_good x).mp hx).1).toEquiv] at hc
  rw [← hc, Nat.mul_div_cancel _ Fintype.card_pos]

end Restriction

end Pauli
