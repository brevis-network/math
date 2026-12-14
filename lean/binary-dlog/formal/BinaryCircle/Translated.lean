import BinaryCircle.JetTranslate
import BinaryCircle.NuBasic

/-!
# Conjugate interchange of the two translated projections

Write `D = R - (ω + π ω)`. A half of this point supplies the same
projective coordinate change for the two charts. Their mates have
sums `ω - π ω + R` and `ω - π ω - R`. Twisted Frobenius exchanges the
charts and reverses the common parameter. Each chart also acquires
its own projective unit factor.
-/

namespace BinaryCircle.Plane

open BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [DecidableEq K]

theorem Jet.UnitMul.direction_eq {J L : Jet K} (h : J.UnitMul L) :
    direction J.value = direction L.value := by
  obtain ⟨a,_,_,_,ha,he,_⟩ := h
  rw [he,direction_smul ha]

variable [Algebra k K] [CharP K 2] {A C : k} {H ω R : Point K A C}

theorem translated_left (hc : algebraMap k K C ≠ 0) (M : Mobius K)
    (H ω R : Point K A C) (hr : R ≠ -R) (t : Point K A C) :
    direction (((translated hc M H ω R hr).left.jet t).value) = cover M H (t-ω) := by
  simp only [translated,centered,Jet.move,Jet.horizontal_value,cover,sub_add_eq_sub_sub]

theorem translated_right (hc : algebraMap k K C ≠ 0) (M : Mobius K)
    (H ω R : Point K A C) (hr : R ≠ -R) (t : Point K A C) :
    direction (((translated hc M H ω R hr).right.jet t).value) = cover M H (t-ω+R) := by
  simp only [translated,centered,Jet.move,Jet.horizontal_value,cover]
  rw [show t-(ω+H-R) = t-ω+R-H by abel]

variable [Fintype k]

theorem translated_mates (hc : algebraMap k K C ≠ 0) (M : Mobius K)
    (hr : R ≠ -R) (hH : 2 • H = R-(ω+π K A C ω)) (t : Point K A C) :
    (translated hc M H ω R hr).left.mate t = ω-π K A C ω+R-t ∧
    (translated hc M H ω R hr).right.mate t = ω-π K A C ω-R-t := by
  have he : R = 2 • H + (ω+π K A C ω) := (eq_sub_iff_add_eq.mp hH).symm
  simp only [translated,centered,he,two_nsmul]
  constructor <;> abel

omit [CharP K 2] in
theorem translated_fixed (hR : π K A C R = R) (hω : π K A C (π K A C ω) = ω) :
    π K A C (R-(ω+π K A C ω)) = R-(ω+π K A C ω) := by
  rw [map_sub,map_add,hR,hω,add_comm ω]

variable [CharP k 2]

/-- The two jet identities needed to transport every multiplicity test
of a degree-four plane section. -/
theorem translated_twist (hc : C ≠ 0) (hr : R ≠ -R) (hR : π K A C R = R)
    (hω : π K A C (π K A C ω) = ω) (hH : 2 • H = R-(ω+π K A C ω)) :
    let D := translated ((map_ne_zero_iff _ (algebraMap k K).injective).mpr hc)
      (coverMatrix H hc) H ω R hr
    (∀ t, Jet.UnitMul (D.left.jet (-π K A C t))
      (((D.right.jet t).conj (Fintype.card k)).flip)) ∧
    (∀ t, Jet.UnitMul (D.right.jet (-π K A C t))
      (((D.left.jet t).conj (Fintype.card k)).flip)) := by
  have hfix : π K A C (2 • H) = 2 • H := by rw [hH,translated_fixed hR hω]
  have hsum : π K A C H + π K A C H = R-(ω+π K A C ω) := by
    rw [← two_nsmul,← map_nsmul,hfix,hH]
  simp only [translated,centered]
  constructor
  · intro t
    have he : -π K A C t - (ω+H) =
        -π K A C (t-(ω+H-R)) + (π K A C H-H) := by
      rw [map_sub,map_sub,map_add,hR]
      calc
        _ = -π K A C t + π K A C ω - R +
            (π K A C H + π K A C H) - H := by rw [hsum]; abel
        _ = _ := by abel
    rw [he]
    exact Jet.horizontal_twist H hc hfix _
  · intro t
    have he : -π K A C t - (ω+H-R) =
        -π K A C (t-(ω+H)) + (π K A C H-H) := by
      rw [map_sub,map_add]
      calc
        _ = -π K A C t + π K A C ω +
            (π K A C H + π K A C H) - H := by rw [hsum]; abel
        _ = _ := by abel
    rw [he]
    exact Jet.horizontal_twist H hc hfix _

theorem translated_frob (hc : C ≠ 0) (hr : R ≠ -R) (hR : π K A C R = R)
    (hω : π K A C (π K A C ω) = ω) (hH : 2 • H = R-(ω+π K A C ω)) (t : Point K A C) :
    let F := cover (coverMatrix H hc) H
    F (-π K A C t-ω) = frob (Fintype.card k) (F (t-ω+R)) ∧
    F (-π K A C t-ω+R) = frob (Fintype.card k) (F (t-ω)) := by
  obtain ⟨hl,hr'⟩ := translated_twist hc hr hR hω hH
  have hq := (Fintype.card_pos (α := k)).ne'
  have h₁ := (hl t).direction_eq
  have h₂ := (hr' t).direction_eq
  simp only [Jet.flip,Jet.conj,direction_bar hq,translated_left,translated_right] at h₁ h₂
  exact ⟨h₁,h₂⟩

section Restrict

variable {E : Type*} [AddGroup E]

/-- Restrict a chart to a subgroup closed under the fiber involution. -/
def Chart.restrict (D : Chart E K) (G : AddSubgroup E)
    (h : ∀ t : G, D.mate t.val ∈ G) : Chart G K where
  jet t := D.jet t.val
  mate t := ⟨D.mate t.val,h t⟩
  nz t := D.nz _
  pair t w := by rw [D.pair,Subtype.ext_iff,Subtype.ext_iff]
  ram t := by rw [D.ram,Subtype.ext_iff]
  branch t he := D.branch _ (congrArg Subtype.val he)

/-- Both charts have precisely the same jets after restriction. -/
def Covers.restrict (D : Covers E K) (G : AddSubgroup E)
    (hl : ∀ t : G, D.left.mate t.val ∈ G) (hr : ∀ t : G, D.right.mate t.val ∈ G) :
    Covers G K where
  left := D.left.restrict G hl
  right := D.right.restrict G hr
  distinct t he := D.distinct t.val (congrArg Subtype.val he)

end Restrict

section Gamma

open BinaryCircle.Nu

local notation "Γ" => Gamma (π K A C)

/-- Both involutions preserve the actual quadratic point group. -/
noncomputable def translatedGamma (hc : algebraMap k K C ≠ 0) (M : Mobius K)
    (H ω R : Γ) (hr : R ≠ -R) : Covers Γ K :=
  (translated hc M H.val ω.val R.val (fun he => hr (Subtype.ext he))).restrict Γ
    (fun t => sub_mem (add_mem (add_mem ω.property H.property) (add_mem ω.property H.property))
      t.property)
    (fun t => sub_mem (add_mem (sub_mem (add_mem ω.property H.property) R.property)
      (sub_mem (add_mem ω.property H.property) R.property)) t.property)

variable {H' ω' R' : Gamma (π K A C)}

omit [CharP k 2] in
theorem translatedGamma_mates (hc : algebraMap k K C ≠ 0) (M : Mobius K)
    (hr : R' ≠ -R') (hH : 2 • H'.val = R'.val-(ω'.val+π K A C ω'.val)) (t : Γ) :
    let D := translatedGamma hc M H' ω' R' hr
    let b := inclT (π K A C) (tr (π K A C) ω')
    D.left.mate t = b+R'-t ∧ D.right.mate t = b-R'-t := by
  obtain ⟨hl,hr'⟩ := translated_mates hc M (fun h => hr (Subtype.ext h)) hH t.val
  exact ⟨Subtype.ext hl,Subtype.ext hr'⟩

/-- The twisted Frobenius is involutive on this restricted domain. -/
theorem translatedGamma_twist (hc : C ≠ 0) (hr : R' ≠ -R')
    (hR : π K A C R'.val = R'.val) (hH : 2 • H'.val = R'.val-(ω'.val+π K A C ω'.val)) :
    let D := translatedGamma ((map_ne_zero_iff _ (algebraMap k K).injective).mpr hc)
      (coverMatrix H'.val hc) H' ω' R' hr
    (∀ t, Jet.UnitMul (D.left.jet (sigma (π K A C) t))
      (((D.right.jet t).conj (Fintype.card k)).flip)) ∧
    (∀ t, Jet.UnitMul (D.right.jet (sigma (π K A C) t))
      (((D.left.jet t).conj (Fintype.card k)).flip)) := by
  obtain ⟨hl,hr'⟩ := translated_twist hc (fun h => hr (Subtype.ext h)) hR
    (square _ ω') hH
  exact ⟨fun t => hl t.val,fun t => hr' t.val⟩

theorem exists_translated_half [IsAlgClosed K] (hc : C ≠ 0) (ω R : Γ)
    (hR : π K A C R.val = R.val) :
    ∃ H : Γ, 2 • H.val = R.val-(ω.val+π K A C ω.val) := by
  obtain ⟨H,_,hH,h₂,_⟩ := exists_cover hc _ (translated_fixed hR (square _ ω))
  exact ⟨⟨H,(mem_Gamma _ _).mpr h₂⟩,hH⟩

end Gamma

end BinaryCircle.Plane
