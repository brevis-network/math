import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.ZMod

/-!
# Recovering a cyclic group from reductions of the relation matrix

The rows of the matrix have coefficients in the *composite* ring `ZMod L`.
For every prime dividing L we only need the assertion that every solution
over the prime field is proportional to the reduced true logarithm vector.
The proof uses a prime quotient of any hypothetical nonzero residual group.
It does not require a list of the prime factors as part of the presentation.
-/

namespace BinaryKummer.Presentation

variable {L : ℕ}

/-- Every nontrivial finite module over the residue ring admits
a surjective additive map to some prime quotient of the ring. -/
theorem prime_quotient (M : Type*) [AddCommGroup M] [Module (ZMod L) M]
    [Finite M] [Nontrivial M] :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ L ∧ ∃ f : M →+ ZMod ℓ, Function.Surjective f := by
  classical
  obtain ⟨ι, fi, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' M
  let E := e.trans (DirectSum.addEquivProd _)
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨i, _⟩ : ∃ i, E x i ≠ 0 := by
    by_contra! h
    exact hx (E.injective (by rw [map_zero]; exact funext h))
  obtain ⟨ℓ, hp, hd⟩ := Nat.exists_prime_and_dvd (hn i).ne'
  let g : M →+ ZMod (n i) :=
    (Pi.evalAddMonoidHom (fun j => ZMod (n j)) i).comp E.toAddMonoidHom
  have hg : Function.Surjective g := by
    intro z
    refine ⟨E.symm (Pi.single i z), ?_⟩
    change E (E.symm (Pi.single i z)) i = z
    rw [E.apply_symm_apply, Pi.single_eq_same]
  let f := (ZMod.castHom hd (ZMod ℓ)).toAddMonoidHom.comp g
  have hf : Function.Surjective f := (ZMod.castHom_surjective hd).comp hg
  obtain ⟨v, hv⟩ := hf 1
  refine ⟨ℓ, hp, (ZMod.natCast_eq_zero_iff _ _).mp ?_, f, hf⟩
  have hz : L • v = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod L), ZMod.natCast_self, zero_smul]
  simpa only [map_nsmul, hv, nsmul_eq_mul, mul_one, map_zero] using congrArg f hz

variable {I J : Type*} [Fintype I]

/-- Linear evaluation on the true logarithm vector. -/
def evaluate (p : I → ZMod L) : (I → ZMod L) →ₗ[ZMod L] ZMod L where
  toFun x := x ⬝ᵥ p
  map_add' x y := add_dotProduct x y p
  map_smul' r x := smul_dotProduct r x p

@[simp]
theorem evaluate_apply (p x : I → ZMod L) :
    evaluate p x = x ⬝ᵥ p := rfl

@[simp]
theorem evaluate_unit [DecidableEq I] (p : I → ZMod L) (i : I) :
    evaluate p (Pi.single i 1) = p i := by
  rw [evaluate_apply, single_dotProduct, one_mul]

/-- The vector has no annihilator except zero in `ZMod L`. -/
def Primitive (p : I → ZMod L) : Prop :=
  ∀ r : ℕ, (∀ i, p i * (r : ZMod L) = 0) → L ∣ r

/-- A congruence vector is primitive exactly when its linear evaluation
surjects onto the cyclic group. -/
theorem primitive_iff_surjective [NeZero L] (p : I → ZMod L) :
    Primitive p ↔ Function.Surjective (evaluate p) := by
  classical
  constructor
  · intro hp
    let A := LinearMap.range (evaluate p)
    have hcard : L ∣ Nat.card A := by
      apply hp
      intro i
      have hz : Nat.card A • (evaluate p).rangeRestrict (Pi.single i 1) = 0 :=
        card_nsmul_eq_zero'
      have h := congrArg A.subtype hz
      rw [map_nsmul, map_zero] at h
      change Nat.card A • evaluate p (Pi.single i 1) = 0 at h
      rwa [evaluate_unit, nsmul_eq_mul, mul_comm] at h
    have hsize : Nat.card A = Nat.card (ZMod L) := by
      refine le_antisymm (Nat.card_le_card_of_injective A.subtype A.subtype_injective) ?_
      rw [Nat.card_zmod]
      exact Nat.le_of_dvd Nat.card_pos hcard
    have hb := (Nat.bijective_iff_injective_and_card A.subtype).mpr
      ⟨A.subtype_injective, hsize⟩
    intro y
    obtain ⟨z, rfl⟩ := hb.2 y
    exact z.property
  · intro h r hr
    obtain ⟨x, hx⟩ := h 1
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hz : (x ⬝ᵥ p) * (r : ZMod L) = 0 := by
      simp [dotProduct, Finset.sum_mul, mul_assoc, hr]
    rwa [← evaluate_apply, hx, one_mul] at hz

/-- The row span over `ZMod L`. -/
def relations (R : J → I → ZMod L) : Submodule (ZMod L) (I → ZMod L) :=
  Submodule.span (ZMod L) (Set.range R)

/-- Every solution over each residue field is proportional to the
reduction of the given vector. -/
def LocalRankOne (R : J → I → ZMod L) (p : I → ZMod L) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∀ h : ℓ ∣ L, ∀ a : I → ZMod ℓ,
    (∀ j, (∑ i, ZMod.castHom h (ZMod ℓ) (R j i) * a i) = 0) →
    ∃ t : ZMod ℓ, ∀ i, a i = t * ZMod.castHom h (ZMod ℓ) (p i)

variable [NeZero L]

/-- The same condition can be checked one prime at a time in a proof.
Each prime may use a different nonzero entry of the true vector. -/
theorem primitive_iff_local (p : I → ZMod L) :
    Primitive p ↔ ∀ ℓ : ℕ, ℓ.Prime → ∀ h : ℓ ∣ L,
      ∃ i, ZMod.castHom h (ZMod ℓ) (p i) ≠ 0 := by
  classical
  rw [primitive_iff_surjective]
  constructor
  · intro h ℓ hℓ hd
    have : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨x, hx⟩ := h 1
    by_contra! hzero
    have hu := congrArg (ZMod.castHom hd (ZMod ℓ)) hx
    rw [map_one] at hu
    simp [evaluate_apply, dotProduct, map_sum, map_mul, hzero] at hu
  · intro hl
    rw [← LinearMap.range_eq_top]
    by_contra hproper
    let S := LinearMap.range (evaluate p)
    have : Nontrivial (ZMod L ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hproper
    obtain ⟨ℓ, hℓ, hd, f, hf⟩ := prime_quotient (L := L) (ZMod L ⧸ S)
    have : Fact ℓ.Prime := ⟨hℓ⟩
    let g := f.comp S.mkQ.toAddMonoidHom
    have hg : Function.Surjective g := hf.comp S.mkQ_surjective
    have he (z : ZMod L) : g z = ZMod.castHom hd (ZMod ℓ) z * g 1 := by
      have hz : z.val • (1 : ZMod L) = z := by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      calc
        g z = g (z.val • (1 : ZMod L)) := congrArg g hz.symm
        _ = ZMod.castHom hd (ZMod ℓ) (z.val : ZMod L) * g 1 := by
          rw [map_nsmul, nsmul_eq_mul, map_natCast]
        _ = _ := by rw [ZMod.natCast_zmod_val]
    obtain ⟨i, hi⟩ := hl ℓ hℓ hd
    have hm : p i ∈ S := ⟨Pi.single i 1, evaluate_unit p i⟩
    have hx : g (p i) = 0 := by
      change f (Submodule.Quotient.mk (p i)) = 0
      rw [(Submodule.Quotient.mk_eq_zero S).mpr hm, map_zero]
    rw [he] at hx
    obtain ⟨u, hu⟩ := hg 1
    rw [he, (mul_eq_zero.mp hx).resolve_left hi, mul_zero] at hu
    exact zero_ne_one hu

/-- Coordinates of a homomorphism out of the free module. -/
theorem expand_hom [DecidableEq I] {ℓ : ℕ} (h : ℓ ∣ L)
    (f : (I → ZMod L) →+ ZMod ℓ) (x : I → ZMod L) :
    f x = ∑ i, ZMod.castHom h (ZMod ℓ) (x i) * f (Pi.single i 1) := by
  have hx : (∑ i, (Pi.single i (x i) : I → ZMod L)) = x := by
    ext i
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single i x
  calc
    f x = ∑ i, f (Pi.single i (x i)) := by rw [← map_sum, hx]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have he : Pi.single i (x i) = (x i).val • (Pi.single i 1 : I → ZMod L) := by
        rw [← Pi.single_smul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]
      have hc : ZMod.castHom h (ZMod ℓ) (x i) = ((x i).val : ZMod ℓ) := by
        rw [← map_natCast (ZMod.castHom h (ZMod ℓ)), ZMod.natCast_zmod_val]
      rw [he, hc, map_nsmul, nsmul_eq_mul]

/-- After adding a word of value one, all generators are in the row span.
Otherwise the residual group has a prime quotient, giving a second solution
over that prime field. -/
theorem span_with_word {R : J → I → ZMod L} {p u : I → ZMod L}
    (hlocal : LocalRankOne R p) (hu : evaluate p u = 1) :
    relations R ⊔ Submodule.span (ZMod L) {u} = ⊤ := by
  classical
  let B := relations R ⊔ Submodule.span (ZMod L) {u}
  by_contra hproper
  have : Nontrivial ((I → ZMod L) ⧸ B) :=
    Submodule.Quotient.nontrivial_iff.mpr hproper
  obtain ⟨ℓ, hℓ, hd, g, hg⟩ := prime_quotient (L := L) ((I → ZMod L) ⧸ B)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let f := g.comp B.mkQ.toAddMonoidHom
  have hf : Function.Surjective f := hg.comp B.mkQ_surjective
  have hzero : ∀ x ∈ B, f x = 0 := by
    intro x hx
    change g (Submodule.Quotient.mk x) = 0
    rw [(Submodule.Quotient.mk_eq_zero B).mpr hx, map_zero]
  have ha : ∀ j, (∑ i, ZMod.castHom hd (ZMod ℓ) (R j i) * f (Pi.single i 1)) = 0 := by
    intro j
    rw [← expand_hom hd f (R j)]
    exact hzero _ (le_sup_left (a := relations R) (b := Submodule.span (ZMod L) {u})
      (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨t, ht⟩ := hlocal ℓ hℓ hd (fun i => f (Pi.single i 1)) ha
  have he : ∀ x, f x = t * ZMod.castHom hd (ZMod ℓ) (evaluate p x) := by
    intro x
    rw [expand_hom hd f x, evaluate_apply]
    simp only [ht, dotProduct, map_sum, map_mul, Finset.mul_sum, mul_left_comm]
  have ht0 : t = 0 := by
    have h := hzero u (le_sup_right (a := relations R) (b := Submodule.span (ZMod L) {u})
      (Submodule.subset_span (Set.mem_singleton u)))
    rwa [he, hu, map_one, mul_one] at h
  obtain ⟨x, hx⟩ := hf 1
  rw [he, ht0, zero_mul] at hx
  exact zero_ne_one hx

/-- The supplied relations include every relation on the true logarithms. -/
theorem span_eq_ker {R : J → I → ZMod L} {p : I → ZMod L}
    (hp : Primitive p) (htrue : ∀ j, (R j) ⬝ᵥ p = 0) (hlocal : LocalRankOne R p) :
    relations R = LinearMap.ker (evaluate p) := by
  have hle : relations R ≤ LinearMap.ker (evaluate p) := by
    rw [relations, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact htrue j
  refine le_antisymm hle ?_
  obtain ⟨u, hu⟩ := (primitive_iff_surjective p).mp hp 1
  intro x hx
  have hb : x ∈ relations R ⊔ Submodule.span (ZMod L) {u} := by
    rw [span_with_word hlocal hu]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hb
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hz' : evaluate p (y + a • u) = 0 := he.symm ▸ LinearMap.mem_ker.mp hx
  have hy' := LinearMap.mem_ker.mp (hle hy)
  rw [map_add, hy', zero_add, map_smul, hu, smul_eq_mul, mul_one] at hz'
  rw [← he, hz', zero_smul, add_zero]
  exact hy

/-- The presentation is exactly cyclic of order L, with the quotient
coordinates mapping to the prescribed logarithms. -/
noncomputable def quotientEquiv {R : J → I → ZMod L} {p : I → ZMod L}
    (hp : Primitive p) (htrue : ∀ j, (R j) ⬝ᵥ p = 0) (hlocal : LocalRankOne R p) :
    ((I → ZMod L) ⧸ relations R) ≃ₗ[ZMod L] ZMod L :=
  ((relations R).quotEquivOfEq _ (span_eq_ker hp htrue hlocal)).trans
    ((evaluate p).quotKerEquivOfSurjective ((primitive_iff_surjective p).mp hp))

theorem cyclic_of_local {R : J → I → ZMod L} {p : I → ZMod L}
    (hp : Primitive p) (htrue : ∀ j, (R j) ⬝ᵥ p = 0) (hlocal : LocalRankOne R p) :
    IsAddCyclic ((I → ZMod L) ⧸ relations R) ∧
    Nat.card ((I → ZMod L) ⧸ relations R) = L := by
  let E := quotientEquiv hp htrue hlocal
  exact ⟨E.toAddEquiv.isAddCyclic.mpr inferInstance,
    (Nat.card_congr E.toEquiv).trans (Nat.card_zmod L)⟩

/-- The abstract isomorphism sends a word to its genuine value. -/
@[simp]
theorem quotientEquiv_mk {R : J → I → ZMod L} {p : I → ZMod L}
    (hp : Primitive p) (htrue : ∀ j, (R j) ⬝ᵥ p = 0) (hlocal : LocalRankOne R p)
    (x : I → ZMod L) :
    quotientEquiv hp htrue hlocal (Submodule.Quotient.mk x) = x ⬝ᵥ p := by
  rw [quotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, evaluate_apply]

/-- Every solution of the large-modulus system is a scalar multiple of
the true one. This uses the entire modulus, even when it is not squarefree. -/
theorem global_rank_one {R : J → I → ZMod L} {p : I → ZMod L}
    (hp : Primitive p) (htrue : ∀ j, (R j) ⬝ᵥ p = 0) (hlocal : LocalRankOne R p)
    {c : I → ZMod L} (hc : ∀ j, (R j) ⬝ᵥ c = 0) :
    ∃ t : ZMod L, ∀ x : I → ZMod L, x ⬝ᵥ c = (x ⬝ᵥ p) * t := by
  have hle : LinearMap.ker (evaluate p) ≤ LinearMap.ker (evaluate c) := by
    rw [← span_eq_ker hp htrue hlocal, relations, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hc j
  obtain ⟨u, hu⟩ := (primitive_iff_surjective p).mp hp 1
  refine ⟨evaluate c u, fun x => ?_⟩
  have h : x - evaluate p x • u ∈ LinearMap.ker (evaluate p) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]
  have he := LinearMap.mem_ker.mp (hle h)
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he
  exact he

/-- Any consistent proposed coordinate system with `w` of coordinate one
gives a generator of the true group. This is the certificate checked after
Smith reduction. No knowledge of the true logarithms is needed to check
the two hypotheses concerning `w` and `c`. -/
theorem coordinates {R : J → I → ZMod L} {p : I → ZMod L}
    (hp : Primitive p) (htrue : ∀ j, (R j) ⬝ᵥ p = 0) (hlocal : LocalRankOne R p)
    {c w : I → ZMod L} (hc : ∀ j, (R j) ⬝ᵥ c = 0) (hw : w ⬝ᵥ c = 1) :
    IsUnit (w ⬝ᵥ p) ∧ ∀ i, (w ⬝ᵥ p) * c i = p i := by
  classical
  obtain ⟨t, ht⟩ := global_rank_one hp htrue hlocal hc
  have he := (ht w).symm.trans hw
  refine ⟨IsUnit.of_mul_eq_one t he, fun i => ?_⟩
  have hi := ht (Pi.single i 1)
  rw [single_dotProduct, single_dotProduct, one_mul, one_mul] at hi
  rw [hi, mul_left_comm, he, mul_one]

omit [NeZero L] in
/-- The Smith output consists of a coordinate for each standard basis
element, and a word lifting the inverse image of one. -/
theorem coordinates_of_equiv [DecidableEq I] (R : J → I → ZMod L)
    (E : ((I → ZMod L) ⧸ relations R) ≃ₗ[ZMod L] ZMod L)
    (w : I → ZMod L) (hw : E (Submodule.Quotient.mk w) = 1) :
    let c := fun i => E (Submodule.Quotient.mk (Pi.single i 1))
    (∀ j, R j ⬝ᵥ c = 0) ∧ w ⬝ᵥ c = 1 := by
  let f := E.toLinearMap.comp (relations R).mkQ
  let c := fun i => f (Pi.single i 1)
  have hf (x : I → ZMod L) : x ⬝ᵥ c = f x := by
    have hx : (∑ i, (x i) • (Pi.single i 1 : I → ZMod L)) = x := by
      simp_rw [← Pi.single_smul, smul_eq_mul, mul_one]
      ext i
      rw [Finset.sum_apply]
      exact Fintype.sum_pi_single i x
    conv_rhs => rw [← hx]
    simp [map_sum, dotProduct, c]
  change (∀ j, R j ⬝ᵥ c = 0) ∧ w ⬝ᵥ c = 1
  refine ⟨fun j => ?_, (hf w).trans hw⟩
  rw [hf]
  change E (Submodule.Quotient.mk (R j)) = 0
  have hm : R j ∈ relations R := Submodule.subset_span ⟨j, rfl⟩
  rw [(Submodule.Quotient.mk_eq_zero _).mpr hm, map_zero]

section Realization

variable {G : Type*} [CommGroup G] [Finite G]

/-- Interpretation of a word in the original multiplicative group. -/
def realize (z : I → G) (w : I → ZMod L) : G :=
  ∏ i, (z i) ^ (w i).val

omit [Finite G] in
theorem realize_as_power {g : G} (hg : orderOf g = L)
    {z : I → G} {p : I → ZMod L} (hz : ∀ i, g ^ (p i).val = z i) (w : I → ZMod L) :
    realize z w = g ^ (w ⬝ᵥ p).val := by
  have hg' : g ^ L = 1 := hg ▸ pow_orderOf_eq_one g
  simp_rw [realize, ← hz, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  apply pow_eq_pow_of_modEq _ hg'
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp [Nat.cast_sum, dotProduct, mul_comm]

/-- Any successful linear solution gives the correct group element and
all discrete logarithms to that element, in the component of order L. -/
theorem recover {g : G} (hg : orderOf g = L)
    {R : J → I → ZMod L} {p : I → ZMod L} {z : I → G}
    (hz : ∀ i, g ^ (p i).val = z i) (hp : Primitive p)
    (htrue : ∀ j, (R j) ⬝ᵥ p = 0) (hlocal : LocalRankOne R p)
    {c w : I → ZMod L} (hc : ∀ j, (R j) ⬝ᵥ c = 0) (hw : w ⬝ᵥ c = 1) :
    orderOf (realize z w) = L ∧ ∀ i, realize z w ^ (c i).val = z i := by
  obtain ⟨hu, he⟩ := coordinates hp htrue hlocal hc hw
  rw [realize_as_power hg hz]
  constructor
  · have hc' : (w ⬝ᵥ p).val.Coprime L := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact hu
    rw [orderOf_pow, hg, hc'.symm.gcd_eq_one, Nat.div_one]
  · intro i
    rw [← pow_mul, ← hz]
    apply pow_eq_pow_of_modEq _ (show g ^ L = 1 from hg ▸ pow_orderOf_eq_one g)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, he]

end Realization

end BinaryKummer.Presentation
