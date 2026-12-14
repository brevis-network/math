import BinaryCircle.BoundaryTypes

/-!
# Exceptional modification rows, direction by direction

Two exceptional directions suffice for a pair of rational lines and one
for a self-extension. For an unstable transverse flag the translation
space is a rational plane. Evaluation at the rational place and at the
quadratic place determines which affine modifications admit a rational
splitting. Equal target labels are retained with their full multiplicities.
-/

namespace BinaryCircle.Modifications

open Boundary Finset
open Multiset (replicate)

variable {q : ℕ} {T Γ X I R k : Type*}

namespace Directions

variable {A : Type*} {Y : Fin (q+1) → A}

private theorem enumerate (Y : Fin (q+1) → A) :
    (univ : Finset (Fin (q+1))).val.map Y =
      ∑ i, ({Y i} : Multiset A) := by
  rw [Finset.sum_eq_multiset_sum]
  exact (Multiset.sum_map_singleton _).symm.trans (by rw [Multiset.map_map]; rfl)

theorem constant (v : A) (h : ∀ i, Y i = v) :
    (univ : Finset (Fin (q+1))).val.map Y = replicate (q+1) v := by
  simp only [enumerate,h,sum_const,card_univ,Fintype.card_fin,Multiset.nsmul_singleton]

theorem one (z v : A) (i : Fin (q+1)) (hi : Y i = z)
    (h : ∀ j, j ≠ i → Y j = v) :
    (univ : Finset (Fin (q+1))).val.map Y = replicate q v + {z} := by
  rw [enumerate,← sum_erase_add _ _ (mem_univ i),hi]
  have he : ∑ j ∈ univ.erase i, ({Y j} : Multiset A) =
      ∑ _j ∈ univ.erase i, ({v} : Multiset A) :=
    sum_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1]
  rw [he,sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    Nat.add_sub_cancel,Multiset.nsmul_singleton]

theorem two (z z' v : A) (i j : Fin (q+1)) (hne : i ≠ j)
    (hi : Y i = z) (hj : Y j = z') (h : ∀ r, r ≠ i → r ≠ j → Y r = v) :
    (univ : Finset (Fin (q+1))).val.map Y = replicate (q-1) v + {z} + {z'} := by
  have hmem : i ∈ univ.erase j := mem_erase.mpr ⟨hne,mem_univ _⟩
  rw [enumerate,← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ _ hmem,hi,hj]
  have he : ∑ r ∈ (univ.erase j).erase i, ({Y r} : Multiset A) =
      ∑ _r ∈ (univ.erase j).erase i, ({v} : Multiset A) := by
    apply sum_congr rfl
    intro r hr
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hr
    rw [h r h₁ (mem_erase.mp h₂).1]
  rw [he,sum_const,card_erase_of_mem hmem,card_erase_of_mem (mem_univ j),card_univ,
    Fintype.card_fin,Nat.add_sub_cancel,Multiset.nsmul_singleton]

end Directions

variable [Field k]

/-- A point in the affine flag chart has a rational splitting iff
there is a section attaining the specified values at both places. -/
structure Translation (k : Type*) [Field k] (t : T)
    (Y : Fin (q+1) → Target T X) where
  pre : k × k →ₗ[k] k
  ev : k × k →ₗ[k] k × k
  μ : k × k
  joint : ∀ x, ev x = 0 → pre x = 0 → x = 0
  index : Option k ≃ Fin (q+1)
  high : Y (index none) = .zero
  split : ∀ c, (∃ x, ev x = μ ∧ pre x = c) → Y (index (some c)) = .rational t
  nonsplit : ∀ c, ¬(∃ x, ev x = μ ∧ pre x = c) → Y (index (some c)) = .outside t

namespace Translation

variable {t : T} {Y : Fin (q+1) → Target T X} (H : Translation k t Y)

/-- In the rank-one case a nonzero section in the quadratic kernel has
nonzero value at the rational place. Adding its multiples attains every
affine coordinate while keeping the flag value fixed. -/
theorem all (h : ¬Function.Injective H.ev) (hμ : H.μ ∈ Set.range H.ev) (c : k) :
    ∃ x, H.ev x = H.μ ∧ H.pre x = c := by
  obtain ⟨x,hx⟩ := hμ
  rw [Function.Injective] at h
  push Not at h
  obtain ⟨u,v,huv,hne⟩ := h
  have hz : H.ev (u-v) = 0 := by rw [map_sub,huv,sub_self]
  have hw : H.pre (u-v) ≠ 0 :=
    fun he => hne (sub_eq_zero.mp (H.joint _ hz he))
  refine ⟨x + ((c-H.pre x) / H.pre (u-v)) • (u-v),?_,?_⟩
  · rw [map_add,map_smul,hz,smul_zero,add_zero,hx]
  · rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hw,add_sub_cancel]

theorem constant_tail (v : Target T X) (h : ∀ c, Y (H.index (some c)) = v) :
    (univ : Finset (Fin (q+1))).val.map Y = replicate q v + {.zero} := by
  refine Directions.one _ _ _ H.high ?_
  intro i hi
  obtain ⟨_|c,rfl⟩ := H.index.surjective i
  · exact (hi rfl).elim
  · exact h c

theorem transverse_split (h : ¬Function.Injective H.ev) (hμ : H.μ ∈ Set.range H.ev) :
    (univ : Finset (Fin (q+1))).val.map Y = replicate q (.rational t) + {.zero} :=
  H.constant_tail _ fun c => H.split c (H.all h hμ c)

theorem transverse_extension (hμ : H.μ ∉ Set.range H.ev) :
    (univ : Finset (Fin (q+1))).val.map Y = replicate q (.outside t) + {.zero} :=
  H.constant_tail _ fun c => H.nonsplit c fun ⟨x,hx,_⟩ => hμ ⟨x,hx⟩

/-- In the isomorphic case just one affine direction has a rational
splitting. Its location is computed from the unique section. -/
theorem transverse_pair [Finite k] (h : Function.Injective H.ev) :
    (univ : Finset (Fin (q+1))).val.map Y =
      replicate (q-1) (.outside t) + {.zero} + {.rational t} := by
  obtain ⟨x,hx⟩ := (Finite.surjective_of_injective h) H.μ
  refine Directions.two _ _ _ _ (H.index (some (H.pre x)))
    (H.index.injective.ne (by simp)) H.high (H.split _ ⟨x,hx,rfl⟩) ?_
  intro i hi hj
  obtain ⟨_|c,rfl⟩ := H.index.surjective i
  · exact (hi rfl).elim
  · refine H.nonsplit c ?_
    rintro ⟨y,hy,hc⟩
    have he := h (hy.trans hx.symm)
    exact hj (by rw [← hc,he])

end Translation

variable [AddCommGroup T] [AddCommGroup Γ] [CommRing R]

/-- A geometric description of the exceptional rows. The final
constructor covers all three transverse unstable cases. The type of
the modified bundle is determined by injectivity of evaluation and
the position of the flag relative to its image. -/
inductive SpecialMaps (k : Type*) [Field k] (D : Data T Γ X I R) (j : Bool)
    (a : T) (Y : Fin (q+1) → Target T X) :
    Option (Semistable T Γ) → Option (Semistable T Γ) → Prop
  | alignedPair (t w : T) (i i' : Fin (q+1)) (hne : i ≠ i')
      (hi : Y i = .zero) (hi' : Y i' = .rational t)
      (rest : ∀ r, r ≠ i → r ≠ i' → Y r = .stable (D.z j t)) :
      SpecialMaps k D j a Y (some (.pair t w)) none
  | alignedExtension (t : T) (i : Fin (q+1)) (hi : Y i = .zero)
      (rest : ∀ r, r ≠ i → Y r = .stable (D.z j t)) :
      SpecialMaps k D j a Y (some (.self t false)) none
  | alignedRepeated (t : T) (i : Fin (q+1)) (hi : Y i = .zero)
      (rest : ∀ r, r ≠ i → Y r = .rational t) :
      SpecialMaps k D j a Y (some (.self t true)) none
  | transverseRepeated (t : T) (rest : ∀ r, Y r = .outside t) :
      SpecialMaps k D j a Y (some (.self t true)) (some (.conj (D.ι (t+a) + D.A)))
  | vanishing (rest : ∀ r, Y r = .zero) :
      SpecialMaps k D j a Y none none
  | transverse (t : T) (B : Semistable T Γ) (H : Translation k t Y)
      (pair : Function.Injective H.ev → ∃ w, B = .pair t w)
      (split : ¬Function.Injective H.ev → H.μ ∈ Set.range H.ev → B = .self t true)
      (extension : H.μ ∉ Set.range H.ev → B = .self t false) :
      SpecialMaps k D j a Y none (some B)

/-- No multiplicities are assumed in these eight configurations. -/
theorem SpecialMaps.special [Finite k] {D : Data T Γ X I R} {j : Bool} {a : T}
    {Y : Fin (q+1) → Target T X} {A B : Option (Semistable T Γ)}
    (h : SpecialMaps k D j a Y A B) :
    Special (q:=q) D j a A B ((univ : Finset (Fin (q+1))).val.map Y) := by
  cases h with
  | alignedPair t w i i' hne hi hi' rest =>
    rw [Directions.two _ _ _ i i' hne hi hi' rest]
    exact Special.alignedPair t w
  | alignedExtension t i hi rest =>
    rw [Directions.one _ _ i hi rest]
    exact Special.alignedExtension t
  | alignedRepeated t i hi rest =>
    rw [Directions.one _ _ i hi rest]
    exact Special.alignedRepeated t
  | transverseRepeated t rest =>
    rw [Directions.constant _ rest]
    exact Special.transverseRepeated t
  | vanishing rest =>
    rw [Directions.constant _ rest]
    exact Special.vanishing
  | transverse t B H hp hs he =>
    by_cases hi : Function.Injective H.ev
    · obtain ⟨w,rfl⟩ := hp hi
      rw [H.transverse_pair hi]
      exact Special.transversePair t w
    by_cases hr : H.μ ∈ Set.range H.ev
    · rw [hs hi hr,H.transverse_split hi hr]
      exact Special.transverseSplit t
    · rw [he hr,H.transverse_extension hr]
      exact Special.transverseExtension t

end BinaryCircle.Modifications
