import BinaryKummer.Polar
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Realizing the norm-one circle in a quadratic finite field extension

For a given field map from the field of size `q` to the field of size `q²`,
the subgroup of `(q+1)`st roots of unity supplies the circle. The
coordinate `u + u⁻¹` descends to the small field and is unique there.
-/

namespace BinaryKummer.Realize

open Polynomial

variable {F K : Type*} [Field F] [Field K] {q : ℕ}

/-- A finite enumeration may be chosen for each root subgroup. -/
noncomputable abbrev enumeration (q : ℕ) (K : Type*) [Field K] :
    Fintype (rootsOfUnity (q+1) K) :=
  Fintype.ofFinite _

/-- The inclusion of the norm-one subgroup into the quadratic field. -/
def inclusion (q : ℕ) (K : Type*) [Field K] : rootsOfUnity (q+1) K →* K :=
  (Units.coeHom K).comp (rootsOfUnity (q+1) K).subtype

theorem inclusion_injective : Function.Injective (inclusion q K) :=
  rootsOfUnity.coe_injective

theorem inclusion_conj (u : rootsOfUnity (q+1) K) :
    (inclusion q K u)^q = inclusion q K (u⁻¹) := by
  have hp : inclusion q K u ^ (q+1) = 1 := (mem_rootsOfUnity' _ _).mp u.property
  have hn : inclusion q K u ≠ 0 := (u : Kˣ).ne_zero
  apply (mul_left_inj' hn).mp
  rw [← pow_succ, hp, ← map_mul, inv_mul_cancel, map_one]

/-- Characterize the small subfield by its fixed-point polynomial. -/
theorem fixed_iff [Fintype F] (hF : Fintype.card F = q) (e : F →+* K) (y : K) :
    y ^ q = y ↔ ∃ x, e x = y := by
  subst q
  constructor
  · intro hy
    have hdeg := FiniteField.X_pow_card_sub_X_natDegree_eq F
      (Fintype.one_lt_card (α := F))
    have hs : (X ^ Fintype.card F - X : F[X]).Splits := by
      rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
        ← Finset.card_def, Finset.card_univ, hdeg]
    apply RingHom.mem_range.mp
    apply hs.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card)
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, IsRoot, eval_sub, eval_pow, eval_X, hy,
      sub_self]
  · rintro ⟨x,rfl⟩
    rw [← map_pow, FiniteField.pow_card]

/-- The trace of a point of the circle always has a unique small-field
coordinate. -/
theorem trace [Fintype F] (hF : Fintype.card F = q) (e : F →+* K)
    (u : rootsOfUnity (q+1) K) :
    ∃! t : F, e t = inclusion q K u + inclusion q K (u⁻¹) := by
  let _ : Algebra F K := e.toAlgebra
  obtain ⟨t,ht⟩ := (fixed_iff hF e (inclusion q K u + inclusion q K (u⁻¹))).mp (by
    rw [show ∀ x y : K, (x+y)^q = x^q + y^q from by
      intro x y
      rw [← hF]
      exact map_add (FiniteField.frobeniusAlgHom F K) x y]
    rw [inclusion_conj, inclusion_conj, inv_inv, add_comm])
  exact ⟨t,ht, fun _ h => e.injective (h.trans ht.symm)⟩

theorem card [Fintype K] (hK : Fintype.card K = q^2) :
    Nat.card (rootsOfUnity (q+1) K) = q+1 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hdvd : q+1 ∣ orderOf g := by
    rw [hg, Nat.card_units, Nat.card_eq_fintype_card, hK]
    exact ⟨q-1, by simpa using Nat.sq_sub_sq q 1⟩
  have hn : orderOf g ≠ 0 := (orderOf_pos g).ne'
  exact (IsPrimitiveRoot.iff_orderOf.mpr (orderOf_pow_orderOf_div hn hdvd)).card_rootsOfUnity'

/-- Circle data for the given field embedding. -/
noncomputable def circle [Fintype F] (hF : Fintype.card F = q) (e : F →+* K) :
    Circle F K (rootsOfUnity (q+1) K) q where
  e := e
  u := inclusion q K
  inj := inclusion_injective
  conj := inclusion_conj
  tr := fun i => (trace hF e i).exists.choose
  tr_eq := fun i => (trace hF e i).exists.choose_spec

theorem polar [Fintype F] [Fintype K] [Fintype (rootsOfUnity (q+1) K)]
    (hF : Fintype.card F = q) (hK : Fintype.card K = q^2) (e : F →+* K) :
    Polar (circle hF e) :=
  ⟨hF, hK, by rw [← Nat.card_eq_fintype_card, card hK]⟩

theorem exists_circle [Fintype F] [Fintype K] [Fintype (rootsOfUnity (q+1) K)]
    (hF : Fintype.card F = q) (hK : Fintype.card K = q^2) (e : F →+* K) :
    ∃ A : Circle F K (rootsOfUnity (q+1) K) q, A.e = e ∧ Polar A :=
  ⟨circle hF e, rfl, polar hF hK e⟩

end BinaryKummer.Realize
