import ECIdentity.SeededModel
import ECIdentity.SeriesTransport
import ECIdentity.ParameterTransport
import ECIdentity.CentreUnits
import ECIdentity.IntegralBase
import ECIdentity.IntegralFibre

/-!
# Descent of a single characteristic-zero comparison to every auxiliary prime

The same nodal family over ℤ[1/m!] is mapped into ℚ and into each prime
field of characteristic greater than m. Equality over the rationals
therefore suffices. This includes the regular quotient even when its
variable theta denominator vanishes in the entire residue series.
-/

noncomputable section

namespace ECIdentity.BaseReduction

open NodalPrimes Reassembly IntegralFibre
open CentreUnits (Good node)
open JetHeight (Var)
open JetSpecialize (signedValue)
open TateChange (parameters scale_unit)
open TateParameter (normalizeX)
open PowerSeries (constantCoeff)
open TateAddition (unitMap IsSeriesX)

variable {ι F : Type*} [Fintype ι] [Field F] {ℓ : ℕ}
variable (Y : Encoding F) (s : Seeds ι) (x : Var ι → F)
variable {R S : Type*} [CommRing R] [CommRing S]

section Series
variable (h : Good ι R)

include h in
theorem separated {i j : ι} (hij : i ≠ j) :
    IsUnit (abscissa Y s x R j - abscissa Y s x R i) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, abscissa_start, abscissa_start]
  exact CentreUnits.separated s h hij

theorem unique (i : ι) (e : Bool) :
    ∃! U : (PowerSeries R)ˣ,
      constantCoeff U.val = (node s h i e).val ∧
      IsSeriesX (parameters (familyTate Y s x R) .t) U
        (normalizeX (familyTate Y s x R) (abscissa Y s x R i)) := by
  apply TateParameter.exists_unique_family
  · rw [abscissa_start]
    exact CentreUnits.node_eq s h i e
  · exact CentreUnits.node_simple s h i e

def param (i : ι) (e : Bool) : (PowerSeries R)ˣ :=
  Classical.choose (unique Y s x h i e).exists

theorem param_base (i : ι) (e : Bool) :
    constantCoeff (param Y s x h i e).val = (node s h i e).val :=
  (Classical.choose_spec (unique Y s x h i e).exists).1

theorem param_X (i : ι) (e : Bool) :
    IsSeriesX (parameters (familyTate Y s x R) .t) (param Y s x h i e)
      (normalizeX (familyTate Y s x R) (abscissa Y s x R i)) :=
  (Classical.choose_spec (unique Y s x h i e).exists).2

def chart [Nontrivial R] : TateModel.Coordinates (abscissa Y s x R) where
  t := parameters (familyTate Y s x R) .t
  ht := tateT_zero Y s x R
  linear := by rw [tateT_linear]; exact neg_ne_zero.mpr one_ne_zero
  γ := (scale_unit (familyTate Y s x R)).unit
  offset := parameters (familyTate Y s x R) .r
  X i := normalizeX (familyTate Y s x R) (abscissa Y s x R i)
  x_eq _ := TateParameter.normalizeX_eq _ _
  U := param Y s x h
  uniform := param_X Y s x h

theorem matches_family (f : R →+* S) :
    ParameterTransport.Matches f (familyTate Y s x R) (familyTate Y s x S) :=
  ⟨familyTate_a1_map Y s x f, familyTate_a2_map Y s x f, familyTate_a3_map Y s x f,
    familyTate_a4_map Y s x f, familyTate_a6_map Y s x f⟩

theorem map_node (hs : Good ι S) (f : R →+* S) (i : ι) (e : Bool) :
    f (node s h i e).val = (node s hs i e).val := by
  have h₁ := congrArg f (CentreUnits.node_mul s h i e)
  have h₂ := CentreUnits.node_mul s hs i e
  cases e
  · apply (CentreUnits.pred_unit s hs i).mul_right_cancel
    simpa only [map_mul, map_sub, map_natCast, map_one, Bool.false_eq_true, if_false]
      using h₁.trans (by simpa only [map_natCast, Bool.false_eq_true, if_false] using h₂.symm)
  · apply (CentreUnits.seed_unit s hs i).mul_right_cancel
    simpa only [map_mul, map_sub, map_natCast, map_one, if_true]
      using h₁.trans (by simpa only [map_sub, map_one, map_natCast, if_true] using h₂.symm)

theorem map_param (hs : Good ι S) (f : R →+* S) (i : ι) (e : Bool) :
    PowerSeries.map f (param Y s x h i e).val = (param Y s x hs i e).val := by
  have hX := SeriesTransport.map_X f (param_X Y s x h i e)
  rw [ParameterTransport.parameters_map (matches_family Y s x f),
    ParameterTransport.normalizeX_map (matches_family Y s x f), abscissa_map] at hX
  have h₀ : constantCoeff (PowerSeries.map f (param Y s x h i e).val) = (node s hs i e).val := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, param_base, map_node s h hs f]
  have he : unitMap (PowerSeries.map f) (param Y s x h i e) = param Y s x hs i e :=
    (unique Y s x hs i e).unique ⟨h₀,hX⟩
      ⟨param_base Y s x hs i e, param_X Y s x hs i e⟩
  exact congrArg Units.val he

end Series

section Reduction

variable [LinearOrder ι]
variable (h : Good ι R) (hs : Good ι S)

def rows (ε : ι → Bool) : JetSpecialize.OpenRing ι →+* PowerSeries R :=
  specialize Y s x R (CentreUnits.derivative s h) (fun _ _ hij => separated Y s x h hij.ne) ε

theorem rows_map (f : R →+* S) (ε : ι → Bool) (Φ : JetSpecialize.OpenRing ι) :
    PowerSeries.map f (rows Y s x h ε Φ) = rows Y s x hs ε Φ :=
  specialize_map Y s x f _ _ _ _ ε Φ

variable [Nontrivial R] [Nontrivial S]

def ordinary (ε : ι → Bool) (v : ι → ℤ) : PowerSeries R :=
  (chart Y s x h).net (fun _ _ hij => separated Y s x h hij.ne) ε v

def regular (ε : ι → Bool) (n : ℕ) (v : ι → ℤ) : PowerSeries R :=
  (chart Y s x h).regular (fun _ _ hij => separated Y s x h hij.ne) ε n v

theorem ordinary_map (f : R →+* S) (ε : ι → Bool) (v : ι → ℤ) :
    PowerSeries.map f (ordinary Y s x h ε v) = ordinary Y s x hs ε v :=
  SeriesTransport.net_map f (chart Y s x h) (chart Y s x hs) _ _
    (ParameterTransport.parameters_map (matches_family Y s x f) .t)
    (ParameterTransport.parameters_map (matches_family Y s x f) .u)
    (map_param Y s x h hs f) ε v

theorem regular_map (f : R →+* S) (ε : ι → Bool) (n : ℕ) (v : ι → ℤ) :
    PowerSeries.map f (regular Y s x h ε n v) = regular Y s x hs ε n v :=
  SeriesTransport.regular_map f (chart Y s x h) (chart Y s x hs) _ _
    (ParameterTransport.parameters_map (matches_family Y s x f) .t)
    (ParameterTransport.parameters_map (matches_family Y s x f) .u)
    (map_param Y s x h hs f) ε n v

abbrev rational (ι : Type*) [Fintype ι] := CentreUnits.good_charZero ι ℚ
abbrev universal (ι : Type*) [Fintype ι] : Good ι (IntegralBase.Base (floorBound ι)) :=
  IntegralBase.small_unit (floorBound ι)

variable [Fact ℓ.Prime] (hℓ : floorBound ι < ℓ)

omit [LinearOrder ι] in
theorem arg_agrees (i : ι) (e : Bool) :
    param Y s x (CentreUnits.good_zmod hℓ) i e = SeededModel.arg Y s x hℓ i e := by
  refine (SeededModel.unique_lift Y s x hℓ i e).unique
    ⟨?_,param_X Y s x (CentreUnits.good_zmod hℓ) i e⟩
    ⟨SeededModel.arg_base _ _ _ _ _ _,SeededModel.arg_X _ _ _ _ _ _⟩
  rw [param_base]
  exact CentreUnits.node_field s (CentreUnits.good_zmod hℓ) (RingHom.id _) i e

omit [LinearOrder ι] in
theorem chart_agrees :
    chart Y s x (CentreUnits.good_zmod hℓ) = SeededModel.coords Y s x hℓ := by
  have hu := funext fun i => funext fun e => arg_agrees Y s x hℓ i e
  unfold chart SeededModel.coords
  congr 1

theorem ordinary_mod (ε : ι → Bool) (v : ι → ℤ) :
    ordinary Y s x (CentreUnits.good_zmod hℓ) ε v =
      (SeededModel.coords Y s x hℓ).net (TateModel.separated (SeededModel.split Y s x hℓ)) ε v := by
  rw [ordinary,chart_agrees]
  rfl

theorem regular_mod (ε : ι → Bool) (n : ℕ) (v : ι → ℤ) :
    regular Y s x (CentreUnits.good_zmod hℓ) ε n v =
      (SeededModel.coords Y s x hℓ).regular
        (TateModel.separated (SeededModel.split Y s x hℓ)) ε n v := by
  rw [regular,chart_agrees]
  rfl

/-- An individual determinant equality at one sign vector and one
integer index, simultaneously in every allowed prime field. -/
theorem ordinary_transfer (ε : ι → Bool) (v : ι → ℤ)
    (hq : rows Y s x (rational ι) ε (signedValue v) = ordinary Y s x (rational ι) ε v) :
    TateModel.specialize (SeededModel.split Y s x hℓ) ε (signedValue v) =
      (SeededModel.coords Y s x hℓ).net (TateModel.separated (SeededModel.split Y s x hℓ)) ε v := by
  have hint : rows Y s x (universal ι) ε (signedValue v) = ordinary Y s x (universal ι) ε v := by
    apply IntegralBase.series_injective (floorBound ι)
    rw [rows_map Y s x _ (rational ι), ordinary_map Y s x _ (rational ι)]
    exact hq
  have he := congrArg (PowerSeries.map (IntegralBase.reduce (Fact.out : ℓ.Prime) hℓ)) hint
  rw [rows_map Y s x _ (CentreUnits.good_zmod hℓ),
    ordinary_map Y s x _ (CentreUnits.good_zmod hℓ),ordinary_mod] at he
  exact he

/-- The characteristic-zero quotient equality descends without any
nonvanishing test on a variable argument in the residue field. -/
theorem quotient_transfer (ε : ι → Bool) (i : ι) (n : ℕ) (v : ι → ℤ)
    (hq : rows Y s x (rational ι) ε (JetQuotient.quotient i n v) =
      regular Y s x (rational ι) ε n v) :
    TateModel.specialize (SeededModel.split Y s x hℓ) ε (JetQuotient.quotient i n v) =
      (SeededModel.coords Y s x hℓ).regular
        (TateModel.separated (SeededModel.split Y s x hℓ)) ε n v := by
  have hint : rows Y s x (universal ι) ε (JetQuotient.quotient i n v) =
      regular Y s x (universal ι) ε n v := by
    apply IntegralBase.series_injective (floorBound ι)
    rw [rows_map Y s x _ (rational ι),regular_map Y s x _ (rational ι)]
    exact hq
  have he := congrArg (PowerSeries.map (IntegralBase.reduce (Fact.out : ℓ.Prime) hℓ)) hint
  rw [rows_map Y s x _ (CentreUnits.good_zmod hℓ),
    regular_map Y s x _ (CentreUnits.good_zmod hℓ),regular_mod] at he
  exact he

end Reduction

section Rational

variable [LinearOrder ι]

omit [LinearOrder ι] in
theorem initial (i : ι) (e : Bool) :
    constantCoeff ((chart Y s x (rational ι)).U i e).val =
      NodalDet.branchParameter (s.seed i : ℚ) e := by
  change constantCoeff (param Y s x (rational ι) i e).val = _
  rw [param_base]
  exact CentreUnits.node_field s (rational ι) (RingHom.id _) i e

omit [LinearOrder ι] in
theorem initial_argument (ε : ι → Bool) (v : ι → ℤ) :
    constantCoeff ((chart Y s x (rational ι)).Z ε v).val =
      ∏ i, NodalDet.branchParameter (s.seed i : ℚ) (ε i) ^ v i := by
  rw [TateModel.Coordinates.Z, ← TateAddition.unitMap_val, TateAddition.argument_map]
  simp only [Scales.argument, Units.coe_prod, Units.val_zpow_eq_zpow_val,
    Function.comp_apply,TateAddition.unitMap_val,TateModel.Coordinates.points,initial]

omit [LinearOrder ι] in
theorem difference_unit (ε : ι → Bool) (v : ι → ℤ) (hv : v ≠ 0) :
    IsUnit (1-((chart Y s x (rational ι)).Z ε v).val) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,map_sub,map_one,initial_argument,
    isUnit_iff_ne_zero,sub_ne_zero]
  exact fun he => hv (s.independent ε v he.symm)

/-- Only here, in characteristic zero, do we need multiplicative
independence for products of arbitrarily many parameters. -/
theorem ordinary_unit (ε : ι → Bool) (v : ι → ℤ) (hv : v ≠ 0) :
    IsUnit (ordinary Y s x (rational ι) ε v) := by
  rw [ordinary,TateModel.Coordinates.net]
  apply IsUnit.mul (Units.isUnit _)
  rw [PowerSeries.isUnit_iff_constantCoeff,TateAddition.theta_constant
    (chart Y s x (rational ι)).ht]
  simpa only [map_sub,map_one] using (difference_unit Y s x ε v hv).map constantCoeff

/-- One ordinary comparison and one odd multiplication identity suffice
over ℚ. These predicates contain no finite fields or sums over boxes. -/
def Ordinary : Prop :=
  ∀ ε v, rows Y s x (rational ι) ε (signedValue v) = ordinary Y s x (rational ι) ε v

def Multiplication (i : ι) : Prop :=
  ∀ ε (n : ℕ), Odd n → ∀ v, v ≠ 0 →
    rows Y s x (rational ι) ε (signedValue (n • v)) =
      rows Y s x (rational ι) ε (signedValue v) *
        rows Y s x (rational ι) ε (JetQuotient.quotient i n v)

theorem from_generic {L : Type*} [CommRing L] (i : ι) {τ : JetSpecialize.OpenRing ι →+* L}
    (g : Division.Generic (JetQuotient.curve ι) signedValue
      (JetQuotient.axis i) (JetQuotient.xCoord i) τ) :
    Multiplication Y s x i := by
  intro ε n hn v _
  rw [g.mul_odd hn, map_mul]
  rfl

theorem regular_rational (i : ι) (ho : Ordinary Y s x) (hm : Multiplication Y s x i)
    (ε : ι → Bool) {n : ℕ} (hn : Odd n) (v : ι → ℤ) :
    rows Y s x (rational ι) ε (JetQuotient.quotient i n v) =
      regular Y s x (rational ι) ε n v := by
  by_cases hv : v = 0
  · rw [hv,JetQuotient.quotient_zero i hn,map_natCast,regular,TateModel.Coordinates.regular_zero]
  apply (ordinary_unit Y s x ε v hv).mul_left_cancel
  rw [← ho ε v,← hm ε n hn v hv,ho ε (n • v),ho ε v,mul_comm]
  rw [regular,ordinary,ordinary,TateModel.Coordinates.regular_mul,TateModel.dilate_eq]

theorem geometric {B d h k : ℕ} (M : Synthesis.Product ι B d h k)
    (ho : Ordinary Y s x) (hm : Multiplication Y s x M.first)
    (hp : ℓ.Prime) (hℓ : floorBound ι < ℓ) :
    SeededModel.GeometricAt Y s x M ℓ hp hℓ := by
  letI : Fact ℓ.Prime := ⟨hp⟩
  refine ⟨fun ε z _ i _ => ordinary_transfer Y s x hℓ ε _ (ho ε (M.v z i)),?_⟩
  intro ε z _ j _
  exact quotient_transfer Y s x hℓ ε M.first _ _
    (regular_rational Y s x M.first ho hm ε (M.odd j) (M.w z j))

end Rational

section Polarization

open Uniqueness (axis axes Polarized ShiftIdentity)
open TateAddition (tailSeries dotSeries xInverse)

abbrev ratChart := chart Y s x (rational ι)

/-- The abscissa on the Tate model for any nonzero lattice index. -/
def modelX (ε : ι → Bool) (v : ι → ℤ) : PowerSeries ℚ :=
  let P := ratChart Y s x
  let z := P.Z ε v
  z.val * (Ring.inverse (1-z.val))^2 + tailSeries P.t z

theorem modelX_valid (ε : ι → Bool) (v : ι → ℤ) (hv : v ≠ 0) :
    IsSeriesX (ratChart Y s x).t ((ratChart Y s x).Z ε v) (modelX Y s x ε v) := by
  rw [IsSeriesX,modelX]
  rw [add_sub_cancel_right,mul_left_comm,← mul_pow,
    Ring.mul_inverse_cancel _ (difference_unit Y s x ε v hv),one_pow,mul_one]

variable [LinearOrder ι]

abbrev candidate (ε : ι → Bool) := rows Y s x (rational ι) ε ∘ signedValue

abbrev frac := algebraMap (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))

def abscissae (ε : ι → Bool) (v : ι → ℤ) :=
  frac ((ratChart Y s x).γ.val^2 * modelX Y s x ε v + (ratChart Y s x).offset)

def doubled (ε : ι → Bool) (i : ι) : PowerSeries ℚ :=
  let P := ratChart Y s x
  P.γ.val^3 * dotSeries P.t (P.points ε i)
    (xInverse P.t (P.points ε i) (modelX Y s x ε (axis i)))

/-- A criterion that does not presume the comparison for any index
other than the individual doubles. The ordinary polarization has to
use the abscissae of the products of the parameters. -/
theorem ordinary_of_shift
    (hp : ∀ ε, Polarized (frac ∘ candidate Y s x ε) (abscissae Y s x ε) (axes ι))
    (hw : ∀ ε, ShiftIdentity (frac ∘ candidate Y s x ε) (axes ι))
    (hd : ∀ ε i, candidate Y s x ε (axis i + axis i) = doubled Y s x ε i) :
    Ordinary Y s x := by
  intro ε v
  let P := ratChart Y s x
  let sep := fun i j (hij : i < j) => separated Y s x (rational ι) hij.ne
  have he := TateAddition.series_comparison frac (IsFractionRing.injective _ _)
    P.ht P.g (P.points ε) (P.single ε) (P.pair sep ε) P.γ.val P.offset
    (modelX Y s x ε) (candidate Y s x ε) P.g_val (P.single_val ε)
    (fun _ _ hij => P.pair_val sep ε hij) (modelX_valid Y s x ε)
    (hp ε) (hw ε) (hd ε)
  exact congrFun he.symm v

end Polarization

end ECIdentity.BaseReduction

#print axioms ECIdentity.BaseReduction.separated
#print axioms ECIdentity.BaseReduction.unique
#print axioms ECIdentity.BaseReduction.param_base
#print axioms ECIdentity.BaseReduction.param_X
#print axioms ECIdentity.BaseReduction.matches_family
#print axioms ECIdentity.BaseReduction.map_node
#print axioms ECIdentity.BaseReduction.map_param
#print axioms ECIdentity.BaseReduction.rows_map
#print axioms ECIdentity.BaseReduction.ordinary_map
#print axioms ECIdentity.BaseReduction.regular_map
#print axioms ECIdentity.BaseReduction.arg_agrees
#print axioms ECIdentity.BaseReduction.chart_agrees
#print axioms ECIdentity.BaseReduction.ordinary_mod
#print axioms ECIdentity.BaseReduction.regular_mod
#print axioms ECIdentity.BaseReduction.ordinary_transfer
#print axioms ECIdentity.BaseReduction.quotient_transfer
#print axioms ECIdentity.BaseReduction.initial
#print axioms ECIdentity.BaseReduction.initial_argument
#print axioms ECIdentity.BaseReduction.difference_unit
#print axioms ECIdentity.BaseReduction.ordinary_unit
#print axioms ECIdentity.BaseReduction.from_generic
#print axioms ECIdentity.BaseReduction.regular_rational
#print axioms ECIdentity.BaseReduction.geometric
#print axioms ECIdentity.BaseReduction.modelX_valid
#print axioms ECIdentity.BaseReduction.ordinary_of_shift

