import BinaryCircle.WeightTranslate
import BinaryCircle.WeightPoles

/-!
# Pullback along a map of binary curves

A field map agreeing with an additive point map at all but finitely
many affine points commutes with translation. Consequently agreement
at one good point propagates to every affine-to-affine pair.

The same argument with coefficient Frobenius proves that pullback
preserves ground-field functions when the point map is rational.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve BinaryHecke BinaryHecke.Model BinaryCircle.Plane.Local FreeAbelianGroup
open scoped WeierstrassCurve.Affine

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {A C B : k}
  [CharP k 2] [CharP L 2] [IsAlgClosed L] [DecidableEq L]

local notation "W" => ((curve A C)⁄L)
local notation "V" => ((curve A B)⁄L)
local notation "FF" => Affine.FunctionField ((curve A C)⁄L)
local notation "GG" => Affine.FunctionField ((curve A B)⁄L)

/-- Compatibility of a field pullback and the geometric map on a
cofinite set. -/
def Pulls (p : Point L A C →+ Point L A B) (ρ : ((curve A B)⁄L).FunctionField →+* ((curve A C)⁄L).FunctionField) : Prop :=
  (∀ a, ρ (coefficient V a) = coefficient W a) ∧
    ∃ s : Set (Point L A C), sᶜ.Finite ∧ ∀ P ∈ s, ∃ (h : P ≠ 0) (h' : p P ≠ 0),
      ∀ f a, Regular (ev (p P) h') f a → Regular (ev P h) (ρ f) a

namespace Pulls

variable {p : Point L A C →+ Point L A B} {ρ : ((curve A B)⁄L).FunctionField →+* ((curve A C)⁄L).FunctionField} (H : Pulls p ρ)
  (hc : C ≠ 0) (hb : B ≠ 0)

include H in
theorem translate_coordinate (Q : Point L A C) (g : GG) (z : Point L A B → L)
    (hz : ∀ U, ∀ hU : U ≠ 0, Regular (ev U hU) g (z U)) :
    Translation.shift hc Q (ρ g) = ρ (Translation.shift hb (p Q) g) := by
  let _ := infinite_points (L := L) A hc
  let _ : (W).IsElliptic := Translation.base_elliptic hc
  by_contra hn
  obtain ⟨s,hs,h⟩ := H.2
  have hz' := finite_regular_zeros (sub_ne_zero.mpr hn)
  have ht : {P | P+Q ∈ sᶜ}.Finite := hs.preimage (Equiv.addRight Q).injective.injOn
  obtain ⟨P,hP⟩ := ((hs.union ht).union hz').exists_notMem
  simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_ofPred_eq,not_or,not_not] at hP
  obtain ⟨h₁,h₂,h₃⟩ := h P hP.1.1
  obtain ⟨h₁',h₂',h₃'⟩ := h (P+Q) hP.1.2
  have he := Translation.regular hc P Q h₁ h₁' _ _ (h₃' g _ (hz _ h₂'))
  have hne : p P+p Q ≠ 0 := by rwa [← map_add]
  have hf := h₃ _ _ (Translation.regular hb (p P) (p Q) h₂ hne _ _ (hz _ hne))
  apply hP.2
  refine ⟨h₁,?_⟩
  have hh := he.sub hf
  rw [map_add,sub_self] at hh
  exact hh

include H in
theorem translate (Q : Point L A C) (g : GG) :
    Translation.shift hc Q (ρ g) = ρ (Translation.shift hb (p Q) g) := by
  have he : (Translation.shift hc Q).comp ρ = ρ.comp (Translation.shift hb (p Q)) := by
    apply Generic.field_ext
    · intro a
      rw [RingHom.comp_apply,RingHom.comp_apply,H.1,Translation.on_constants,
        Translation.on_constants,H.1]
    · exact H.translate_coordinate hc hb Q _ _ (fun _ hu => fieldX_regular hu)
    · exact H.translate_coordinate hc hb Q _ _ (fun _ hu => fieldY_regular hu)
  exact DFunLike.congr_fun he g

include H hc hb in
theorem regular {P : Point L A C} (h : P ≠ 0) (h' : p P ≠ 0)
    {g : GG} {a : L} (he : Regular (ev (p P) h') g a) : Regular (ev P h) (ρ g) a := by
  let _ := infinite_points (L := L) A hc
  obtain ⟨s,hs,hs'⟩ := H.2
  obtain ⟨R,hR⟩ := hs.exists_notMem
  obtain ⟨hr,hr',hrg⟩ := hs' R (by simpa using hR)
  have hn : R+(P-R) ≠ 0 := by rwa [add_sub_cancel]
  have hn' : p R+p (P-R) ≠ 0 := by rwa [← map_add,add_sub_cancel]
  have hg : Regular (ev (p R+p (P-R)) hn') g a := by
    simpa only [← map_add,add_sub_cancel] using he
  have hm := hrg _ _ (Translation.regular hb (p R) (p (P-R)) hr' hn' _ _ hg)
  rw [← H.translate hc hb] at hm
  have ht := (Translation.regular_iff hc R (P-R) hr hn _ _).mpr hm
  simpa only [add_sub_cancel] using ht

variable {π : Point L A C →+ Point L A C} {π' : Point L A B →+ Point L A B}
  (σ : L ≃+* L)
  (hW : ((curve A C)⁄L).map σ.toRingHom = ((curve A C)⁄L))
  (hV : ((curve A B)⁄L).map σ.toRingHom = ((curve A B)⁄L))
  (hπ : ∀ x y (h : ((curve A C)⁄L).Nonsingular x y),
    ∃ h' : ((curve A C)⁄L).Nonsingular (σ x) (σ y), π (.some x y h) = .some _ _ h')
  (hπ' : ∀ x y (h : ((curve A B)⁄L).Nonsingular x y),
    ∃ h' : ((curve A B)⁄L).Nonsingular (σ x) (σ y), π' (.some x y h) = .some _ _ h')
  (hi : Function.Injective π) (hi' : Function.Injective π')
  (hp : ∀ U, p (π U) = π' (p U))

include H hc hb hπ hπ' hi hi' hp in
theorem fixes_coordinate (g : GG) (z : Point L A B → L)
    (hz : ∀ U, ∀ hU : U ≠ 0, Regular (ev U hU) g (z U))
    (hg : coefficientAction σ hV g = g) :
    coefficientAction σ hW (ρ g) = ρ g := by
  let _ := infinite_points (L := L) A hc
  let _ : (W).IsElliptic := Translation.base_elliptic hc
  obtain ⟨s,hs,h⟩ := H.2
  have hinf : s.Infinite := by
    intro hfin
    exact Set.infinite_univ (by simpa using hfin.union hs)
  apply fixed_of_regular σ hW hπ hinf hi
  intro P hP
  obtain ⟨h₁,h₂,h₃⟩ := h P hP
  have h₄ : π P ≠ 0 := fun he => h₁ (hi (he.trans (map_zero _).symm))
  have h₅ : π' (p P) ≠ 0 := fun he => h₂ (hi' (he.trans (map_zero _).symm))
  have h₆ : p (π P) ≠ 0 := by rwa [hp]
  refine ⟨h₁,h₄,z (p P),h₃ _ _ (hz _ h₂),H.regular hc hb h₄ h₆ ?_⟩
  have ht := (hz _ h₂).action σ hV hπ' h₂ h₅
  rw [hg] at ht
  simpa only [hp] using ht

include H hc hb hπ hπ' hi hi' hp in
theorem coefficients (g : GG) :
    coefficientAction σ hW (ρ g) = ρ (coefficientAction σ hV g) := by
  have he : (coefficientAction σ hW).comp ρ = ρ.comp (coefficientAction σ hV) := by
    apply Generic.field_ext
    · intro a
      rw [RingHom.comp_apply,RingHom.comp_apply,H.1,act_coeff,act_coeff,H.1]
    · rw [RingHom.comp_apply,RingHom.comp_apply,Translation.act_X]
      exact H.fixes_coordinate hc hb σ hW hV hπ hπ' hi hi' hp _ _
        (fun _ hu => fieldX_regular hu) (Translation.act_X σ hV)
    · rw [RingHom.comp_apply,RingHom.comp_apply,Translation.act_Y]
      exact H.fixes_coordinate hc hb σ hW hV hπ hπ' hi hi' hp _ _
        (fun _ hu => fieldY_regular hu) (Translation.act_Y σ hV)
  exact DFunLike.congr_fun he g

include H hc hb hπ hπ' hi hi' hp in
theorem fixed {g : GGˣ} (hg : action σ hV g = g) :
    action σ hW (Units.map ρ.toMonoidHom g) = Units.map ρ.toMonoidHom g := by
  apply Units.ext
  exact (H.coefficients hc hb σ hW hV hπ hπ' hi hi' hp g.val).trans
    (congrArg ρ (show coefficientAction σ hV g.val = g.val from congrArg Units.val hg))

end Pulls
end BinaryCircle.Weight.Divisors.Weierstrass
