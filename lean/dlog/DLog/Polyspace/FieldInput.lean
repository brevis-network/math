import DLog.Polyspace.BlockPlan
import DLog.Polyspace.ContinuousSolver

/-!
# From polynomial-basis field elements to the prefix solver

The input supplies a monic irreducible polynomial over the prime field and
two nonzero elements of its quotient. We form the nonnegative relation,
lift the standard representatives and construct the inverse target using
the field cardinality. The prefix counts and the least-exponent predicate
are transported back to the original field.

The continuous specialization uses the mathematical estimator of
`DLog.ContinuousSolver`. It rounds exact integral values and is
noncomputable. Its value theorem introduces no analytic accuracy
hypothesis. Bit costs and the numerical implementation are separate.
-/

noncomputable section

namespace PrefixBlocks

open Polynomial Finset LiftedFilter

/-- Original mathematical data, before the integer lift or the common shift.
No generator, inverse, group order or relative logarithm is supplied. -/
structure FieldInput (p m : ℕ) where
  f : (ZMod p)[X]
  monic : f.Monic
  degree : f.natDegree = m
  irreducible : Irreducible f
  g : AdjoinRoot f
  h : AdjoinRoot f
  base : g ≠ 0
  target : h ≠ 0

namespace FieldInput

variable {p m : ℕ}

/-- Use the degree of the supplied polynomial as the extension degree. -/
def ofPolynomial (f : (ZMod p)[X]) (hf : f.Monic) (hi : Irreducible f)
    (g h : AdjoinRoot f) (hg : g ≠ 0) (hh : h ≠ 0) : FieldInput p f.natDegree :=
  ⟨f, hf, rfl, hi, g, h, hg, hh⟩

variable (R : FieldInput p m)

include R in
theorem positive_degree : 0 < m := by
  refine Nat.pos_of_ne_zero fun h => R.irreducible.ne_one ?_
  exact R.monic.natDegree_eq_zero.mp (R.degree.trans h)

/-- The nonnegative lower terms of the relation, chosen modulo p. -/
def relation : ℤ[X] := Digits.standard (X^m - R.f)

/-- The integer polynomial reduces to the original monic polynomial modulo p. -/
def defining : ℤ[X] := X^m - R.relation

theorem relation_nonnegative : Height.Pos R.relation := by
  intro i
  rw [relation, Digits.standard_coeff]
  exact Int.natCast_nonneg _

theorem relation_degree : R.relation.natDegree < m := by
  by_cases hz : R.relation = 0
  · rw [hz, natDegree_zero]
    exact R.positive_degree
  rw [natDegree_lt_iff_degree_lt hz, degree_lt_iff_coeff_zero]
  intro i hi
  have hmi : m ≤ i := Nat.cast_le.mp hi
  rw [relation, Digits.standard_coeff, coeff_sub, coeff_X_pow]
  rcases hmi.eq_or_lt with h|h
  · subst i
    have hl : R.f.coeff m = 1 := (congrArg R.f.coeff R.degree).symm.trans R.monic.coeff_natDegree
    rw [if_pos rfl, hl, sub_self]
    simp
  · rw [if_neg h.ne', coeff_eq_zero_of_natDegree_lt (R.degree.trans_lt h)]
    simp

variable [Fact p.Prime]

theorem coefficient_bound (i : ℕ) : R.relation.coeff i < p := by
  rw [relation, Digits.standard_coeff]
  exact Int.ofNat_lt.mpr (ZMod.val_lt _)

theorem defining_map : R.defining.map (Int.castRingHom (ZMod p)) = R.f := by
  rw [defining, relation, Polynomial.map_sub, Polynomial.map_pow, map_X, Digits.standard_map,
    sub_sub_cancel]

include R in
theorem field_size : 1 < p^m := one_lt_pow₀ (Fact.out : p.Prime).one_lt R.positive_degree.ne'

/-- The lifted quotient is over the ring of characteristic p^m. -/
abbrev lifted := R.defining.map (Int.castRingHom (ZMod (p^m)))

theorem reduction_eq : R.lifted.map (Concrete.lower p R.positive_degree) = R.f := by
  have he : (Concrete.lower p R.positive_degree).comp (Int.castRingHom (ZMod (p^m))) =
      Int.castRingHom (ZMod p) := Subsingleton.elim _ _
  rw [lifted, Polynomial.map_map, he, R.defining_map]

private def identify {f f' : (ZMod p)[X]} (e : f = f') :
    AdjoinRoot f ≃+* AdjoinRoot f' := by
  cases e
  exact RingEquiv.refl _

private theorem identify_mk {f f' : (ZMod p)[X]} (e : f = f') (a : (ZMod p)[X]) :
    identify e (AdjoinRoot.mk f a) = AdjoinRoot.mk f' a := by
  cases e
  rfl

/-- A standard coefficient lift, followed by the integer-to-quotient map. -/
def lift (x : AdjoinRoot R.f) : AdjoinRoot R.lifted :=
  Digits.read R.lifted (Digits.rep R.monic x)

/-- Coefficient reduction, with the target identified with the given field. -/
def project : AdjoinRoot R.lifted →+* AdjoinRoot R.f :=
  (identify R.reduction_eq).toRingHom.comp (Concrete.reduce R.positive_degree R.lifted)

theorem project_lift (x : AdjoinRoot R.f) : R.project (R.lift x) = x := by
  let φ := Int.castRingHom (ZMod (p^m))
  let α := Concrete.lower p R.positive_degree
  have he : α.comp φ = Int.castRingHom (ZMod p) := Subsingleton.elim _ _
  change identify R.reduction_eq (AdjoinRoot.map α R.lifted _ (dvd_refl _)
    (AdjoinRoot.mk _ ((Digits.rep R.monic x).map φ))) = x
  rw [Concrete.project_mk, identify_mk, Polynomial.map_map, he]
  exact Digits.read_rep R.monic x

/-- Inverse in the actual input field by a nonnegative integer power.
This also covers the field with two elements. -/
theorem inverse : R.h^(p^m-2) * R.h = 1 := by
  let _ : Fact (Irreducible R.f) := ⟨R.irreducible⟩
  let e := (AdjoinRoot.powerBasisAux' R.monic).equivFun.toEquiv
  let _ : Fintype (AdjoinRoot R.f) := Fintype.ofEquiv _ e.symm
  have hc : Fintype.card (AdjoinRoot R.f) = p^m := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ZMod.card, R.degree]
  have hq := R.field_size
  rw [← pow_succ, show p^m-2+1 = p^m-1 by omega, ← hc]
  exact FiniteField.pow_card_sub_one_eq_one _ R.target

/-! ## Fitting the balanced digit parameters -/

/-- Bit length of the represented field. -/
abbrev bits (p m : ℕ) := Nat.clog 2 (p^m)

/-- The choice for continuous integration, including the cap at the bit length. -/
abbrev digits (p m : ℕ) := DLog.Cost.dimension (bits p m) 3

theorem degree_le_bits : m ≤ bits p m := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le m).trans
    (Nat.le_pow_clog (by decide) _)

include R in
theorem digit_bounds : 0 < digits p m ∧ digits p m ≤ bits p m := by
  have hn := R.positive_degree.trans_le (degree_le_bits (p := p) (m := m))
  unfold digits DLog.Cost.dimension DLog.Cost.ceilDigits
  omega

/-- The supplied base survives reduction. -/
theorem lift_nonzero :
    Concrete.reduce R.positive_degree R.lifted (R.lift R.g) ≠ 0 := by
  intro h
  apply R.base
  rw [← R.project_lift R.g]
  change identify R.reduction_eq (Concrete.reduce R.positive_degree R.lifted _) = 0
  rw [h, _root_.map_zero]

/-- Only the residue of the inverse is required by the lifted filter. -/
theorem lift_inverse :
    Concrete.reduce R.positive_degree R.lifted (R.lift (R.h^(p^m-2))) *
      Concrete.reduce R.positive_degree R.lifted (R.lift R.h) = 1 := by
  apply (identify R.reduction_eq).injective
  rw [_root_.map_mul, _root_.map_one]
  change R.project (R.lift (R.h^(p^m-2))) * R.project (R.lift R.h) = 1
  rw [project_lift, project_lift, R.inverse]

/-- The common unshifted input. The parameter choices depend only on the field size. -/
def input : Input p m where
  hm := R.positive_degree
  F := R.defining
  A := R.relation
  defining := rfl
  nonnegative := R.relation_nonnegative
  degree := R.relation_degree
  irreducible := by rw [R.defining_map]; exact R.irreducible
  B := DLog.FiniteField.radix (p^m) (digits p m)
  d := digits p m
  radix := by unfold DLog.FiniteField.radix; positivity
  cover := DLog.FiniteField.radix_covers _ R.digit_bounds.1
  g := R.lift R.g
  h := R.lift R.h
  t := R.lift (R.h^(p^m-2))
  base := R.lift_nonzero
  inverse := R.lift_inverse

theorem fits : R.input.Fits := ⟨R.digit_bounds.1, R.digit_bounds.2, rfl⟩

theorem radix_le : R.input.B ≤ 2 ^ bits p m := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact (ceilDiv_le_iff_le_mul R.digit_bounds.1).mpr (Nat.le_mul_of_pos_left _ R.digit_bounds.1)

theorem growth_le : R.input.growth ≤ m*p := by
  have hpos := Nat.mul_pos R.positive_degree (Fact.out : p.Prime).pos
  refine max_le hpos ?_
  change (R.relation.eval 1).toNat ≤ m*p
  rw [Int.toNat_le, eval_eq_sum_range]
  calc
    _ ≤ ∑ _i ∈ range (R.relation.natDegree+1), (p : ℤ) := by
      refine sum_le_sum fun i _ => ?_
      rw [one_pow, mul_one]
      exact (R.coefficient_bound i).le
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact_mod_cast Nat.mul_le_mul_right p R.relation_degree

/-- A uniform initial bound on the coefficient growth. -/
theorem growth : R.input.growth ≤ 2^(2*bits p m) := by
  have hm : m ≤ 2^bits p m := (degree_le_bits (p := p) (m := m)).trans Nat.lt_two_pow_self.le
  have hp : p ≤ 2^bits p m := (Nat.le_self_pow R.positive_degree.ne' p).trans
    (Nat.le_pow_clog (by decide) _)
  rw [two_mul, pow_add]
  exact R.growth_le.trans (Nat.mul_le_mul hm hp)

/-! ## Transport of the exact answer -/

theorem hit (j : ℕ) :
    (R.input.project R.input.g)^j = R.input.project R.input.h ↔ R.g^j = R.h := by
  change (Concrete.reduce R.positive_degree R.lifted (R.lift R.g)) ^ j =
    Concrete.reduce R.positive_degree R.lifted (R.lift R.h) ↔ _
  rw [← (identify R.reduction_eq).injective.eq_iff, _root_.map_pow]
  change R.project (R.lift R.g) ^ j = R.project (R.lift R.h) ↔ _
  rw [project_lift, project_lift]

open scoped Classical in
theorem count (u : ℕ) :
    R.input.count u = ((range u).filter fun i => R.g^i = R.h).card :=
  congrArg Finset.card (Finset.filter_congr fun i _ => R.hit i)

/-- The intended output, in the original quotient field. -/
def Correct : Option ℕ → Prop
  | none => ∀ j : ℕ, R.g^j ≠ R.h
  | some i => i < p^m-1 ∧ IsLeast {j : ℕ | R.g^j = R.h} i

theorem correct (z : Option ℕ) : R.input.Correct z ↔ R.Correct z := by
  cases z <;> simp only [Input.Correct, Correct, ne_eq, hit]

/-! ## From a valid scalar approximation to a raw field answer -/

open scoped Classical in
theorem prefix_correct {S : Task (digits p m) → ℚ × ℚ}
    (hs : ∀ T : Task (digits p m), T.Valid → T.Close (S T))
    {u : ℕ} (hu : u < p^m) :
    R.input.prefixQuery S u = ((range u).filter fun i => R.g^i = R.h).card :=
  (R.input.prefixQuery_correct R.fits hs hu).trans (R.count u)

/-- The finite reference computation uses direct box enumeration. -/
theorem reference_correct : R.Correct (R.input.algorithm reference) :=
  (R.correct _).mp R.input.reference_all

/-- The computed result refers to the original elements and the unshifted
field polynomial. All auxiliary prime, root and basis choices are internal. -/
theorem solution {S : Task (digits p m) → ℚ × ℚ}
    (hs : ∀ T : Task (digits p m), T.Valid → T.Close (S T)) :
    R.Correct (R.input.algorithm S) := by
  apply (R.correct _).mp
  have h := R.input.main R.fits hs
  cases he : R.input.algorithm S <;> rw [he] at h <;> exact h

/-- A solver entry point taking the polynomial and the two original elements. -/
def algorithm (f : (ZMod p)[X]) (hf : f.Monic) (hi : Irreducible f)
    (g h : AdjoinRoot f) (hg : g ≠ 0) (hh : h ≠ 0)
    (S : Task (digits p f.natDegree) → ℚ × ℚ) :=
  (ofPolynomial f hf hi g h hg hh).input.algorithm S

theorem main (f : (ZMod p)[X]) (hf : f.Monic) (hi : Irreducible f)
    (g h : AdjoinRoot f) (hg : g ≠ 0) (hh : h ≠ 0)
    {S : Task (digits p f.natDegree) → ℚ × ℚ}
    (hs : ∀ T : Task (digits p f.natDegree), T.Valid → T.Close (S T)) :
    match algorithm f hf hi g h hg hh S with
    | none => ∀ j : ℕ, g^j ≠ h
    | some i => i < p^f.natDegree-1 ∧ IsLeast {j : ℕ | g^j = h} i := by
  have hc : (ofPolynomial f hf hi g h hg hh).Correct (algorithm f hf hi g h hg hh S) :=
    (ofPolynomial f hf hi g h hg hh).solution hs
  cases he : algorithm f hf hi g h hg hh S <;> rw [he] at hc <;> exact hc

/-! ## The equivalent input by reduced polynomial representatives -/

/-- Low-degree nonzero representatives give nonzero quotient elements. -/
def ofCoefficients (f : (ZMod p)[X]) (hf : f.Monic) (hi : Irreducible f)
    (g h : (ZMod p)[X]) (hg : g ≠ 0) (hh : h ≠ 0)
    (dg : g.natDegree < f.natDegree) (dh : h.natDegree < f.natDegree) :
    FieldInput p f.natDegree :=
  ofPolynomial f hf hi (AdjoinRoot.mk f g) (AdjoinRoot.mk f h)
    (AdjoinRoot.mk_ne_zero_of_natDegree_lt hf hg dg)
    (AdjoinRoot.mk_ne_zero_of_natDegree_lt hf hh dh)

theorem congruence (f g h : (ZMod p)[X]) (i : ℕ) :
    (AdjoinRoot.mk f g)^i = AdjoinRoot.mk f h ↔ f ∣ g^i - h := by
  rw [← sub_eq_zero, ← _root_.map_pow, ← _root_.map_sub, AdjoinRoot.mk_eq_zero]

/-- A version with only polynomial inputs and an explicit divisibility test
in the conclusion. Divisibility is in the prime-field polynomial ring. -/
theorem coefficients_main (f : (ZMod p)[X]) (hf : f.Monic) (hi : Irreducible f)
    (g h : (ZMod p)[X]) (hg : g ≠ 0) (hh : h ≠ 0)
    (dg : g.natDegree < f.natDegree) (dh : h.natDegree < f.natDegree)
    {S : Task (digits p f.natDegree) → ℚ × ℚ}
    (hs : ∀ T : Task (digits p f.natDegree), T.Valid → T.Close (S T)) :
    match (ofCoefficients f hf hi g h hg hh dg dh).input.algorithm S with
    | none => ∀ j : ℕ, ¬ f ∣ g^j - h
    | some i => i < p^f.natDegree-1 ∧ IsLeast {j : ℕ | f ∣ g^j - h} i := by
  have hc := (ofCoefficients f hf hi g h hg hh dg dh).solution hs
  cases he : (ofCoefficients f hf hi g h hg hh dg dh).input.algorithm S with
  | none =>
    rw [he] at hc
    exact fun i hdiv => hc i ((congruence f g h i).mpr hdiv)
  | some i =>
    rw [he] at hc
    refine ⟨hc.1, (congruence f g h i).mp hc.2.1, ?_⟩
    intro j hj
    exact hc.2.2 ((congruence f g h j).mpr hj)

/-! ## The continuous integral specification -/

open DLog.ContinuousSolver (estimate refines_close estimate_refines)

open scoped Classical in
/-- The single prepared plan applies to every prefix of the supplied field elements. -/
theorem continuous_count {u : ℕ} (hu : u < p^m) :
    R.input.prefixQuery estimate u = ((range u).filter fun i => R.g^i = R.h).card :=
  R.prefix_correct (refines_close estimate_refines) hu

theorem continuous_correct : R.Correct (R.input.algorithm estimate) :=
  R.solution (refines_close estimate_refines)

/-- Complete input and output statement for nonzero quotient-field elements. -/
theorem continuous_main (f : (ZMod p)[X]) (hf : f.Monic) (hi : Irreducible f)
    (g h : AdjoinRoot f) (hg : g ≠ 0) (hh : h ≠ 0) :
    match algorithm f hf hi g h hg hh estimate with
    | none => ∀ j : ℕ, g^j ≠ h
    | some i => i < p^f.natDegree-1 ∧ IsLeast {j : ℕ | g^j = h} i :=
  main f hf hi g h hg hh (refines_close estimate_refines)

/-- The same unconditional result in prime-field polynomial arithmetic. -/
theorem continuous_coefficients (f : (ZMod p)[X]) (hf : f.Monic) (hi : Irreducible f)
    (g h : (ZMod p)[X]) (hg : g ≠ 0) (hh : h ≠ 0)
    (dg : g.natDegree < f.natDegree) (dh : h.natDegree < f.natDegree) :
    match (ofCoefficients f hf hi g h hg hh dg dh).input.algorithm estimate with
    | none => ∀ j : ℕ, ¬ f ∣ g^j - h
    | some i => i < p^f.natDegree-1 ∧ IsLeast {j : ℕ | f ∣ g^j - h} i :=
  coefficients_main f hf hi g h hg hh dg dh (refines_close estimate_refines)

end FieldInput
end PrefixBlocks
