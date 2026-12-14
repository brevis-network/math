import BinaryCircle.Rank
import Mathlib.FieldTheory.Finite.Basic

/-!
# Finite indexing of the geometric directions

The geometric projective line is infinite. Its Frobenius-fixed subsets
are finite and can be indexed by any type of the right size. For an
actual finite coefficient field the indexing is the usual inclusion
of the affine chart together with the point at infinity.
-/

noncomputable section

namespace BinaryCircle.Rank

open Polynomial Finset

variable (F : Type*) [Field F] {q : ℕ}

theorem sigma_injective [CharP F 2] (hp : ∃ n : ℕ, q = 2^n) :
    Function.Injective (σ (F := F) q) := by
  obtain ⟨n,rfl⟩ := hp
  apply Option.map_injective
  intro x y h
  apply (iterateFrobenius F 2 n).injective
  rw [iterateFrobenius_def,iterateFrobenius_def]
  exact h

theorem cast_zero [CharP F 2] (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n) :
    (q : F) = 0 := by
  obtain ⟨n,rfl⟩ := hp
  have hn : n ≠ 0 := by intro h; rw [h,pow_zero] at hq; omega
  rw [Nat.cast_pow,CharP.cast_eq_zero F 2,zero_pow hn]

def fixedSet (q : ℕ) : Finset (Option F) := by
  classical
  exact insert none ((X^q-X : F[X]).roots.toFinset.image some)

theorem fixedSet_mem (hq : 1 < q) (x : Option F) :
    x ∈ fixedSet F q ↔ σ q x = x := by
  classical
  have hn : (X^q-X : F[X]) ≠ 0 := by
    intro h
    have hh := congrArg natDegree (sub_eq_zero.mp h)
    rw [natDegree_X_pow,natDegree_X] at hh
    omega
  cases x <;> simp [fixedSet,mem_roots hn,IsRoot.def,sub_eq_zero]

theorem sigma_square (q : ℕ) (x : Option F) : σ (q^2) x = σ q (σ q x) := by
  cases x <;> simp [sq,pow_mul]

theorem square_fixed (hq : 1 < q) : Rational q (fixedSet F (q^2)) := by
  intro x
  rw [fixedSet_mem F (Nat.one_lt_pow (by decide) hq),sigma_square]

variable [IsAlgClosed F] [CharP F 2]

theorem fixedSet_card (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n) :
    (fixedSet F q).card = q+1 := by
  apply Projectivity.count (LinearEquiv.refl F (F × F)) hq (cast_zero F hq hp)
  intro x
  rw [fixedSet_mem F hq]
  constructor
  · intro h
    rw [Graph,h,LinearEquiv.refl_apply,row_vec]
  · intro h
    exact row_unique (vec_ne x) h (row_vec x)

private theorem square_power (hp : ∃ n : ℕ, q = 2^n) : ∃ n : ℕ, q^2 = 2^n := by
  obtain ⟨n,rfl⟩ := hp
  exact ⟨n*2,(pow_mul _ _ _).symm⟩

theorem exists_fixed (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n)
    (H : Type*) [Fintype H] (hH : Fintype.card H = q+1) :
    ∃ ρ : H → Option F, Function.Injective ρ ∧ ∀ x, x ∈ Set.range ρ ↔ σ q x = x := by
  let e : H ≃ ↥(fixedSet F q) :=
    Fintype.equivOfCardEq (by rw [hH,Fintype.card_coe,fixedSet_card F hq hp])
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun x => ?_⟩
  rw [← fixedSet_mem F hq]
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · intro hx
    exact ⟨e.symm ⟨x,hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem exists_rational (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n) :
    ∃ ρ : Fin (q+1) → Option F, Function.Injective ρ ∧
      ∀ x, x ∈ Set.range ρ ↔ σ q x = x :=
  exists_fixed F hq hp _ (Fintype.card_fin _)

theorem exists_quadratic (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n)
    (H : Type*) [Fintype H] (hH : Fintype.card H = q^2+1) :
    ∃ ρ : H → Option F, Function.Injective ρ ∧
      ∀ x, x ∈ Set.range ρ ↔ σ q (σ q x) = x := by
  obtain ⟨ρ,hi,h⟩ := exists_fixed F (Nat.one_lt_pow (by decide) hq) (square_power hp) H hH
  exact ⟨ρ,hi,fun x => by rw [h,sigma_square]⟩

variable {F K : Type*} [Field F] [IsAlgClosed F] [CharP F 2] [Field K]

omit [IsAlgClosed F] [CharP F 2] in
theorem lift_sigma (ι : K →+* F) (q : ℕ) (x : Option K) :
    σ q (x.map ι) = (σ q x).map ι := by
  cases x <;> simp [map_pow]

variable [Fintype K]

theorem lift_fixed (ι : K →+* F) (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n)
    (hK : Fintype.card K = q) :
    Function.Injective (Option.map ι) ∧
      ∀ x, x ∈ Set.range (Option.map ι) ↔ σ q x = x := by
  classical
  have hi := Option.map_injective ι.injective
  let P := (univ : Finset (Option K)).image (Option.map ι)
  have hP : P ⊆ fixedSet F q := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    rw [fixedSet_mem F hq,lift_sigma]
    cases y <;> simp [← hK,FiniteField.pow_card]
  have he : P = fixedSet F q :=
    Finset.eq_of_subset_of_card_le hP (by
      rw [fixedSet_card F hq hp]
      simp only [P,Finset.card_image_of_injective _ hi,card_univ,Fintype.card_option,hK,le_refl])
  refine ⟨hi,fun x => ?_⟩
  rw [← fixedSet_mem F hq, ← he]
  simp [P,Set.mem_range]

theorem lift_quadratic (ι : K →+* F) (hq : 1 < q) (hp : ∃ n : ℕ, q = 2^n)
    (hK : Fintype.card K = q^2) :
    Function.Injective (Option.map ι) ∧
      ∀ x, x ∈ Set.range (Option.map ι) ↔ σ q (σ q x) = x := by
  obtain ⟨hi,h⟩ := lift_fixed ι (Nat.one_lt_pow (by decide) hq) (square_power hp) hK
  exact ⟨hi,fun x => by rw [h,sigma_square]⟩

end BinaryCircle.Rank
