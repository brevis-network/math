import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.ZMod.Basic
import BinaryHecke.GaloisArithmetic

/-!
# Kummer radicals in a possibly infinite Galois extension

For a finite character of the Galois group and an equivariant embedding
of its values into the field's units, sum the distinct restrictions of
the automorphisms to the fixed field of the character's kernel, with
inverse character weights. Dedekind independence gives a nonzero value.
Its transformation law is the required Kummer equation.

The extension need not be a separable closure. In particular one can
stay inside the maximal extension unramified off the marked point.
-/

noncomputable section

namespace BinaryHecke.KummerRadical

open IntermediateField

variable {F Ω C : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
  [CommGroup C] [Finite C]

/-- A nonzero value of a weighted sum of distinct characters. -/
private theorem sum_ne_zero {X I : Type*} [MulOneClass X] [Fintype I] [Nonempty I]
    (σ : I → X →* Ω) (hσ : Function.Injective σ)
    (a : I → Ω) (ha : ∀ i, a i ≠ 0) :
    ∃ x : X, ∑ i, a i * σ i x ≠ 0 := by
  have hi : LinearIndependent Ω (fun i => (σ i : X → Ω)) :=
    (linearIndependent_monoidHom X Ω).comp σ hσ
  by_contra! h
  have he : ∑ i, a i • (σ i : X → Ω) = 0 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h, Pi.zero_apply]
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ha i (Fintype.linearIndependent_iff.mp hi a he i)

/-- A closed kernel suffices to separate the restrictions of automorphisms.
Taking the finite image as the index set allows nonsurjective characters. -/
theorem eigenvector (χ : Gal(Ω/F) →* C) (hc : IsLocallyConstant χ)
    (ζ : C →* Ωˣ) (hfixed : ∀ g : Gal(Ω/F), ∀ i : C, g (ζ i).val = (ζ i).val) :
    ∃ w : Ωˣ, ∀ g : Gal(Ω/F), g w.val = (ζ (χ g)).val * w.val := by
  classical
  let L := fixedField χ.ker
  have hL : L.fixingSubgroup = χ.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨χ.ker, hc.isClosed_fiber 1⟩
  have same (g h : Gal(Ω/F)) (he : χ g = χ h) (x : L) : g x.val = h x.val := by
    have hh : h⁻¹*g ∈ χ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
    have hx := (mem_fixedField_iff χ.ker x.val).mp x.property _ hh
    have he' := congrArg h hx
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at he'
    exact he'
  let lift := Function.surjInv χ.rangeRestrict_surjective
  have hl (i : χ.range) : χ (lift i) = i.val :=
    congrArg Subtype.val (Function.surjInv_eq χ.rangeRestrict_surjective i)
  let σ : χ.range → L →* Ω := fun i =>
    { toFun := fun x => lift i x.val
      map_one' := map_one (lift i)
      map_mul' := fun x y => map_mul (lift i) x.val y.val }
  have hinj : Function.Injective σ := by
    intro i j he
    have hk : (lift j)⁻¹ * lift i ∈ χ.ker := by
      rw [← hL, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have h : lift i x = lift j x := DFunLike.congr_fun he (⟨x,hx⟩ : L)
      rw [AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, inv_mul_cancel]
      rfl
    rw [MonoidHom.mem_ker, map_mul, map_inv, hl, hl, inv_mul_eq_one] at hk
    exact Subtype.ext hk.symm
  let _ := Fintype.ofFinite χ.range
  let a : χ.range → Ω := fun i => (ζ i.val⁻¹).val
  obtain ⟨x,hx⟩ := sum_ne_zero σ hinj a (fun i => (ζ i.val⁻¹).ne_zero)
  refine ⟨Units.mk0 _ hx, fun g => ?_⟩
  change g (∑ i, a i * σ i x) = (ζ (χ g)).val * ∑ i, a i * σ i x
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_bijective (fun i => χ.rangeRestrict g * i)
    (Group.mulLeft_bijective _) _ _ ?_
  intro i
  have hact : g (σ i x) = σ (χ.rangeRestrict g * i) x := by
    change (g * lift i) x.val = lift (χ.rangeRestrict g * i) x.val
    exact same _ _ (by rw [map_mul, hl, hl]; rfl) x
  have ha : (ζ (χ g)).val * a (χ.rangeRestrict g * i) = a i := by
    change (ζ (χ g)).val * (ζ (χ g * i.val)⁻¹).val = (ζ i.val⁻¹).val
    rw [← Units.val_mul, ← map_mul, mul_inv, mul_inv_cancel_left]
  have hfix : g (a i) = a i := hfixed g i.val⁻¹
  rw [map_mul, hfix, hact, ← mul_assoc, ha]

section Character

variable {G B : Type*} [Group G] [TopologicalSpace G] [Group B]
    {π : G →* B} [MulDistribMulAction G Ωˣ] {r : ℕ}

/-- Identify the kernel cutting out the extended cover with its Galois
group. The topology is the Krull topology. Only one direction of the
continuity of this identification is needed. -/
structure Model (π : G →* B) (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω]
    [MulDistribMulAction G Ωˣ] where
  equivalence : π.ker ≃* Gal(Ω/F)
  continuous : Continuous equivalence.symm
  transport : ∀ g : π.ker, ∀ w : Ωˣ,
    (g.val • w).val = equivalence g w.val

theorem character_zero {H : Type*} [Group H] {ζ : ZMod r → H}
    (hz : ∀ x y, ζ (x+y) = ζ x * ζ y) : ζ 0 = 1 := by
  have h := hz 0 0
  rw [zero_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem character_pow {H : Type*} [Group H] {ζ : ZMod r → H}
    (hz : ∀ x y, ζ (x+y) = ζ x * ζ y) (x : ZMod r) : (ζ x)^r = 1 := by
  have hpow (n : ℕ) : (ζ x)^n = ζ ((n : ZMod r) * x) := by
    induction n with
    | zero => rw [pow_zero, Nat.cast_zero, zero_mul, character_zero hz]
    | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, hz]
  rw [hpow, ZMod.natCast_self, zero_mul, character_zero hz]

open GaloisBound

/-- Construct a radical for a locally constant additive character on
the kernel. Its r-th power descends to the cover. The character may have
arbitrary values outside the kernel. -/
theorem Model.radical [NeZero r] (M : Model π F Ω) (ζ : ZMod r → Ωˣ)
    (hz : ∀ x y, ζ (x+y) = ζ x * ζ y)
    (hfixed : ∀ g : G, π g = 1 → ∀ x, g • ζ x = ζ x)
    (b : G → ZMod r) (hc : IsLocallyConstant b) (hb : AddOn π b) :
    ∃ w : Ωˣ, (∀ g, π g = 1 → g • w = ζ (b g) * w) ∧
      ∀ g, π g = 1 → g • (w^r) = w^r := by
  let ψ : π.ker →* Multiplicative (ZMod r) :=
    { toFun := fun g => Multiplicative.ofAdd (b g.val)
      map_one' := congrArg Multiplicative.ofAdd hb.one
      map_mul' := fun g t => congrArg Multiplicative.ofAdd (hb g t g.property t.property) }
  let χ := ψ.comp M.equivalence.symm.toMonoidHom
  let ε : Multiplicative (ZMod r) →* Ωˣ :=
    { toFun := fun x => ζ x.toAdd
      map_one' := character_zero hz
      map_mul' := fun x y => hz x.toAdd y.toAdd }
  have hc' : IsLocallyConstant χ :=
    (hc.comp_continuous (continuous_subtype_val.comp M.continuous)).comp Multiplicative.ofAdd
  have he (g : Gal(Ω/F)) (x : Multiplicative (ZMod r)) : g (ε x).val = (ε x).val := by
    have h := M.transport (M.equivalence.symm g) (ζ x.toAdd)
    rw [hfixed _ (M.equivalence.symm g).property, M.equivalence.apply_symm_apply] at h
    exact h.symm
  obtain ⟨w, hw⟩ := eigenvector χ hc' ε he
  have hr (g : G) (hg : π g = 1) : g • w = ζ (b g) * w := by
    let y : π.ker := ⟨g,hg⟩
    apply Units.ext
    change (y.val • w).val = _
    rw [M.transport, hw, Units.val_mul]
    change (ζ (b (M.equivalence.symm (M.equivalence y)).val)).val * w.val = _
    rw [M.equivalence.symm_apply_apply]
  refine ⟨w, hr, fun g hg => ?_⟩
  rw [smul_pow', hr g hg, mul_pow, character_pow hz, one_mul]

end Character

end BinaryHecke.KummerRadical
