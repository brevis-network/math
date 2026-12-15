import ECIdentity.SplitFibre

/-!
# A common integral family and its signed open-ring evaluations

The five coefficient series and all abscissas use the same integer
polynomials over every base ring. The lift of a prescribed ordinate
root is unique when the signed vertical derivative is a unit. Horizontal
differences are required to be units only for the open-ring evaluation.

Base change of the coefficients and of the unique lifts yields a
commuting square for every ring homomorphism. Specializing to a good
auxiliary prime recovers the full fibre and each finite jet.
-/

noncomputable section

namespace ECIdentity.IntegralFibre

open JetHeight JetSpecialize Reassembly
open PowerSeries (constantCoeff)

variable {ι F : Type*} [Fintype ι] [Field F]
variable (Y : Encoding F) (s : NodalPrimes.Seeds ι) (x : Var ι → F)

section Base

variable (R : Type*) [CommRing R]

/-- Extend the integer family coefficientwise to a formal series
over any commutative ring. -/
def seriesMap : Polynomial ℤ →+* PowerSeries R :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (Int.castRingHom R))

theorem series_coeff (p : Polynomial ℤ) (n : ℕ) :
    PowerSeries.coeff n (seriesMap R p) = (p.coeff n : R) := by
  change PowerSeries.coeff n ((p.map (Int.castRingHom R)) : PowerSeries R) = _
  rw [Polynomial.coeff_coe, Polynomial.coeff_map]
  rfl

theorem series_zero (p : Polynomial ℤ) : constantCoeff (seriesMap R p) = (p.coeff 0 : R) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, series_coeff]

def curve : WeierstrassCurve (PowerSeries R) :=
  let a := Y.family s.centers x
  ⟨seriesMap R (a .a₁), seriesMap R (a .a₂), seriesMap R (a .a₃),
    seriesMap R (a .a₄), seriesMap R (a .a₆)⟩

def abscissa (i : ι) : PowerSeries R :=
  seriesMap R (Y.family s.centers x (.x i))

theorem centers_cast (i : ι) :
    (s.centers i : R) = (s.seed i : R)*((s.seed i : R)-1) := by
  simp only [NodalPrimes.Seeds.centers, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_one]

theorem curve_start :
    (curve Y s x R).map constantCoeff = SplitFibre.nodal R := by
  obtain ⟨h₁,h₂,h₃,h₄,h₆,_,_⟩ := Y.family_start s.centers x
  ext <;> simp only [curve, WeierstrassCurve.map, series_zero, h₁, h₂, h₃, h₄, h₆,
    Int.cast_one, Int.cast_zero, SplitFibre.nodal]

theorem abscissa_start (i : ι) :
    constantCoeff (abscissa Y s x R i) = (s.centers i : R) := by
  rw [abscissa, series_zero, Encoding.family, Encoding.lift_zero]

theorem sixth_linear : PowerSeries.coeff 1 (curve Y s x R).a₆ = 1 := by
  change PowerSeries.coeff 1 (seriesMap R (Y.sixth _)) = _
  rw [series_coeff, (Y.sixth_start _).2, Int.cast_one]

def familyTate : TateChange.Family R := by
  let W := curve Y s x R
  have h : W.map constantCoeff = SplitFibre.nodal R := curve_start Y s x R
  exact ⟨W.a₁,W.a₂,W.a₃,W.a₄,W.a₆,
    congrArg WeierstrassCurve.a₁ h, congrArg WeierstrassCurve.a₂ h,
    congrArg WeierstrassCurve.a₃ h, congrArg WeierstrassCurve.a₄ h,
    congrArg WeierstrassCurve.a₆ h⟩

theorem familyTate_curve :
    let a := familyTate Y s x R
    (⟨a.a1,a.a2,a.a3,a.a4,a.a6⟩ : WeierstrassCurve _) = curve Y s x R := rfl

theorem tateT_zero :
    constantCoeff (TateChange.parameters (familyTate Y s x R) .t) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact congrFun (TateChange.parameters_base (familyTate Y s x R)) .t

theorem tateT_linear :
    PowerSeries.coeff 1 (TateChange.parameters (familyTate Y s x R) .t) = -1 := by
  rw [TateChange.t_linear]
  exact congrArg Neg.neg (sixth_linear Y s x R)

end Base

section BaseChange

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

theorem series_map (p : Polynomial ℤ) :
    PowerSeries.map f (seriesMap R p) = seriesMap S p := by
  ext n
  rw [PowerSeries.coeff_map, series_coeff, series_coeff, map_intCast]

theorem abscissa_map (i : ι) :
    PowerSeries.map f (abscissa Y s x R i) = abscissa Y s x S i := series_map _ _

theorem curve_map :
    (curve Y s x R).map (PowerSeries.map f) = curve Y s x S := by
  ext <;> simp only [curve, WeierstrassCurve.map, series_map]

theorem familyTate_a1_map : PowerSeries.map f (familyTate Y s x R).a1 =
    (familyTate Y s x S).a1 := congrArg WeierstrassCurve.a₁ (curve_map Y s x f)

theorem familyTate_a2_map : PowerSeries.map f (familyTate Y s x R).a2 =
    (familyTate Y s x S).a2 := congrArg WeierstrassCurve.a₂ (curve_map Y s x f)

theorem familyTate_a3_map : PowerSeries.map f (familyTate Y s x R).a3 =
    (familyTate Y s x S).a3 := congrArg WeierstrassCurve.a₃ (curve_map Y s x f)

theorem familyTate_a4_map : PowerSeries.map f (familyTate Y s x R).a4 =
    (familyTate Y s x S).a4 := congrArg WeierstrassCurve.a₄ (curve_map Y s x f)

theorem familyTate_a6_map : PowerSeries.map f (familyTate Y s x R).a6 =
    (familyTate Y s x S).a6 := congrArg WeierstrassCurve.a₆ (curve_map Y s x f)

theorem familyTate_map :
    PowerSeries.map f (familyTate Y s x R).a1 = (familyTate Y s x S).a1 ∧
    PowerSeries.map f (familyTate Y s x R).a2 = (familyTate Y s x S).a2 ∧
    PowerSeries.map f (familyTate Y s x R).a3 = (familyTate Y s x S).a3 ∧
    PowerSeries.map f (familyTate Y s x R).a4 = (familyTate Y s x S).a4 ∧
    PowerSeries.map f (familyTate Y s x R).a6 = (familyTate Y s x S).a6 :=
  ⟨familyTate_a1_map Y s x f, familyTate_a2_map Y s x f, familyTate_a3_map Y s x f,
    familyTate_a4_map Y s x f, familyTate_a6_map Y s x f⟩

theorem series_mod (ℓ : ℕ) : seriesMap (ZMod ℓ) = jetMap ℓ := rfl

theorem abscissa_mod (ℓ : ℕ) (i : ι) :
    abscissa Y s x (ZMod ℓ) i = SplitFibre.abscissa ℓ (Y.family s.centers x) i := rfl

theorem curve_mod (ℓ : ℕ) :
    curve Y s x (ZMod ℓ) = SplitFibre.curve ℓ (Y.family s.centers x) := rfl

theorem familyTate_mod (ℓ : ℕ) :
    familyTate Y s x (ZMod ℓ) = SplitFibre.familyTate Y s.seed x ℓ := rfl

end BaseChange

section Roots

variable (R : Type*) [CommRing R]
variable (hd : ∀ i, IsUnit ((s.seed i : R)*((s.seed i : R)-1)*(2*(s.seed i : R)-1)))

include hd in
theorem lift_exists (i : ι) (t : Bool) :
    ∃! y : PowerSeries R, constantCoeff y = SplitFibre.seed (s.seed i : R) t ∧
      (curve Y s x R).toAffine.Equation (abscissa Y s x R i) y := by
  apply SplitFibre.weierstrass_lift
  · rw [curve_start, abscissa_start, centers_cast]
    exact SplitFibre.seed_point _ _
  · rw [curve_start, abscissa_start, centers_cast, SplitFibre.seed_vertical]
    split
    · exact hd i
    · exact (hd i).neg

/-- The prescribed signed branch is well defined even over rings
with zero divisors. Only the vertical derivative must be a unit. -/
def ordinate (i : ι) (t : Bool) : PowerSeries R :=
  Classical.choose (lift_exists Y s x R hd i t).exists

theorem ordinate_start (i : ι) (t : Bool) :
    constantCoeff (ordinate Y s x R hd i t) = SplitFibre.seed (s.seed i : R) t :=
  (Classical.choose_spec (lift_exists Y s x R hd i t).exists).1

theorem ordinate_equation (i : ι) (t : Bool) :
    (curve Y s x R).toAffine.Equation (abscissa Y s x R i) (ordinate Y s x R hd i t) :=
  (Classical.choose_spec (lift_exists Y s x R hd i t).exists).2

theorem ordinate_unique (i : ι) (t : Bool) {y : PowerSeries R}
    (h₀ : constantCoeff y = SplitFibre.seed (s.seed i : R) t)
    (he : (curve Y s x R).toAffine.Equation (abscissa Y s x R i) y) :
    y = ordinate Y s x R hd i t :=
  (lift_exists Y s x R hd i t).unique ⟨h₀,he⟩
    ⟨ordinate_start Y s x R hd i t, ordinate_equation Y s x R hd i t⟩

theorem ordinate_gap (i : ι) :
    IsUnit (ordinate Y s x R hd i true - ordinate Y s x R hd i false) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, ordinate_start, ordinate_start,
    SplitFibre.seed_difference]
  exact hd i

theorem vertical_unit (i : ι) (t : Bool) :
    IsUnit (Z (curve Y s x R) (abscissa Y s x R i) (ordinate Y s x R hd i t)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_Z, curve_start, abscissa_start,
    centers_cast, ordinate_start, SplitFibre.seed_vertical]
  split
  · exact hd i
  · exact (hd i).neg

variable [LinearOrder ι]
variable (hs : ∀ i j, i < j → IsUnit (abscissa Y s x R j - abscissa Y s x R i))

include hd hs in
theorem denominator_unit : IsUnit (D (curve Y s x R) (abscissa Y s x R)) := by
  rw [unit_D_iff _ _ (fun i => ordinate Y s x R hd i true)
    (fun i => ordinate_equation Y s x R hd i true)]
  exact ⟨fun i => vertical_unit Y s x R hd i true, hs⟩

/-- The universal open-ring homomorphism for one full branch. -/
def specialize (ε : ι → Bool) : OpenRing ι →+* PowerSeries R :=
  atOpenPoints (curve Y s x R) (abscissa Y s x R)
    (fun i => ordinate Y s x R hd i (ε i))
    (fun i => ordinate_equation Y s x R hd i (ε i)) (denominator_unit Y s x R hd hs)

theorem specialize_restrict (ε : ι → Bool) :
    (specialize Y s x R hd hs ε).comp (JetQuotient.includeGround ι) =
      subst (assignments (curve Y s x R) (abscissa Y s x R)
        (fun i => ordinate Y s x R hd i (ε i))) :=
  JetQuotient.specialize_ground _ _ _ _ _

theorem specialize_delta (ε : ι → Bool) :
    specialize Y s x R hd hs ε (JetQuotient.delta ι) =
      D (curve Y s x R) (abscissa Y s x R) :=
  JetQuotient.specialize_delta _ _ _ _ _

end Roots

section Naturality

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
variable (hd : ∀ i, IsUnit ((s.seed i : R)*((s.seed i : R)-1)*(2*(s.seed i : R)-1)))
variable (hd' : ∀ i, IsUnit ((s.seed i : S)*((s.seed i : S)-1)*(2*(s.seed i : S)-1)))

include f hd in
theorem vertical_map (i : ι) :
    IsUnit ((s.seed i : S)*((s.seed i : S)-1)*(2*(s.seed i : S)-1)) := by
  simpa only [map_mul, map_sub, map_one, map_natCast, map_ofNat] using (hd i).map f

theorem ordinate_map (i : ι) (t : Bool) :
    PowerSeries.map f (ordinate Y s x R hd i t) = ordinate Y s x S hd' i t := by
  apply ordinate_unique Y s x S hd' i t
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, ordinate_start]
    cases t <;> simp [SplitFibre.seed]
  · have h := SplitFibre.map_point (PowerSeries.map f) _ _ _
      (ordinate_equation Y s x R hd i t)
    rwa [curve_map, abscissa_map] at h

variable [LinearOrder ι]
variable (hs : ∀ i j, i < j → IsUnit (abscissa Y s x R j - abscissa Y s x R i))
variable (hs' : ∀ i j, i < j → IsUnit (abscissa Y s x S j - abscissa Y s x S i))

include f hs in
theorem horizontal_map (i j : ι) (hij : i < j) :
    IsUnit (abscissa Y s x S j - abscissa Y s x S i) := by
  simpa only [map_sub, abscissa_map] using (hs i j hij).map (PowerSeries.map f)

theorem specialize_natural
    (hd : ∀ i, IsUnit ((s.seed i : R)*((s.seed i : R)-1)*(2*(s.seed i : R)-1)))
    (hs : ∀ i j, i < j → IsUnit (abscissa Y s x R j - abscissa Y s x R i))
    (hd' : ∀ i, IsUnit ((s.seed i : S)*((s.seed i : S)-1)*(2*(s.seed i : S)-1)))
    (hs' : ∀ i j, i < j → IsUnit (abscissa Y s x S j - abscissa Y s x S i))
    (ε : ι → Bool) :
    (PowerSeries.map f).comp (specialize Y s x R hd hs ε) =
      specialize Y s x S hd' hs' ε := by
  apply SplitFibre.open_ext
  rw [RingHom.comp_assoc, specialize_restrict, specialize_restrict]
  have hx : PowerSeries.map f ∘ abscissa Y s x R = abscissa Y s x S :=
    funext (abscissa_map Y s x f)
  have hy : PowerSeries.map f ∘ (fun i => ordinate Y s x R hd i (ε i)) =
      (fun i => ordinate Y s x S hd' i (ε i)) :=
    funext fun i => ordinate_map Y s x f hd hd' i (ε i)
  apply RingHom.ext
  intro p
  rw [RingHom.comp_apply, subst_map, SplitFibre.map_assignment, curve_map, hx, hy]

theorem specialize_map
    (hd : ∀ i, IsUnit ((s.seed i : R)*((s.seed i : R)-1)*(2*(s.seed i : R)-1)))
    (hs : ∀ i j, i < j → IsUnit (abscissa Y s x R j - abscissa Y s x R i))
    (hd' : ∀ i, IsUnit ((s.seed i : S)*((s.seed i : S)-1)*(2*(s.seed i : S)-1)))
    (hs' : ∀ i j, i < j → IsUnit (abscissa Y s x S j - abscissa Y s x S i))
    (ε : ι → Bool) (Φ : OpenRing ι) :
    PowerSeries.map f (specialize Y s x R hd hs ε Φ) =
      specialize Y s x S hd' hs' ε Φ :=
  DFunLike.congr_fun (specialize_natural Y s x f hd hs hd' hs' ε) Φ

theorem specialize_map_auto (ε : ι → Bool) (Φ : OpenRing ι) :
    PowerSeries.map f (specialize Y s x R hd hs ε Φ) =
      specialize Y s x S (vertical_map s f hd) (horizontal_map Y s x f hs) ε Φ :=
  specialize_map Y s x f hd hs _ _ ε Φ

end Naturality

section Reduction

variable [LinearOrder ι]
variable (ℓ : ℕ) (hp : ℓ.Prime) (hℓ : NodalPrimes.floorBound ι < ℓ)

include hp hℓ in
omit [LinearOrder ι] in
theorem vertical_mod (i : ι) :
    IsUnit ((s.seed i : ZMod ℓ)*((s.seed i : ZMod ℓ)-1)*(2*(s.seed i : ZMod ℓ)-1)) :=
  SplitFibre.family_simple s.seed ℓ hp (s.good hℓ).1 (s.good hℓ).2.1 i

include hp hℓ in
theorem horizontal_mod (i j : ι) (hij : i < j) :
    IsUnit (abscissa Y s x (ZMod ℓ) j - abscissa Y s x (ZMod ℓ) i) := by
  letI : Fact ℓ.Prime := ⟨hp⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, abscissa_start, abscissa_start]
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((s.good hℓ).2.2.ne hij.ne.symm))

variable (hd : ∀ i, IsUnit ((s.seed i : ZMod ℓ)*((s.seed i : ZMod ℓ)-1)*(2*(s.seed i : ZMod ℓ)-1)))
variable (hs : ∀ i j, i < j →
  IsUnit (abscissa Y s x (ZMod ℓ) j - abscissa Y s x (ZMod ℓ) i))

theorem ordinate_mod (i : ι) (t : Bool) :
    ordinate Y s x (ZMod ℓ) hd i t = (SplitFibre.primeSplit Y x ℓ hp s hℓ).y i t := rfl

theorem specialize_mod (ε : ι → Bool) :
    specialize Y s x (ZMod ℓ) hd hs ε =
      ((SplitFibre.primeSplit Y x ℓ hp s hℓ).full ε).φ := rfl

theorem specialize_mod_apply (ε : ι → Bool) (Φ : OpenRing ι) :
    specialize Y s x (ZMod ℓ) hd hs ε Φ =
      ((SplitFibre.primeSplit Y x ℓ hp s hℓ).full ε).φ Φ := rfl

variable {R : Type*} [CommRing R] (f : R →+* ZMod ℓ)
variable (hR : ∀ i, IsUnit ((s.seed i : R)*((s.seed i : R)-1)*(2*(s.seed i : R)-1)))
variable (hX : ∀ i j, i < j → IsUnit (abscissa Y s x R j - abscissa Y s x R i))

theorem map_primeSplit (ε : ι → Bool) (Φ : OpenRing ι) :
    PowerSeries.map f (specialize Y s x R hR hX ε Φ) =
      ((SplitFibre.primeSplit Y x ℓ hp s hℓ).full ε).φ Φ :=
  specialize_map_auto Y s x f hR hX ε Φ

theorem map_frame {γ μ ν : Type*} (M : MixedRecovery.Mixed ι γ μ ν) (K : ℕ)
    (ε : ι → Bool) (Φ : OpenRing ι) :
    Uniqueness.cut (ZMod ℓ) K (PowerSeries.map f (specialize Y s x R hR hX ε Φ)) =
      (((SplitFibre.primeSplit Y x ℓ hp s hℓ).frame M K).fib ε).φ Φ :=
  congrArg (Uniqueness.cut (ZMod ℓ) K) (map_primeSplit Y s x ℓ hp hℓ f hR hX ε Φ)

end Reduction

end ECIdentity.IntegralFibre

end

#print axioms ECIdentity.IntegralFibre.series_coeff
#print axioms ECIdentity.IntegralFibre.series_zero
#print axioms ECIdentity.IntegralFibre.centers_cast
#print axioms ECIdentity.IntegralFibre.curve_start
#print axioms ECIdentity.IntegralFibre.abscissa_start
#print axioms ECIdentity.IntegralFibre.sixth_linear
#print axioms ECIdentity.IntegralFibre.familyTate_curve
#print axioms ECIdentity.IntegralFibre.tateT_zero
#print axioms ECIdentity.IntegralFibre.tateT_linear
#print axioms ECIdentity.IntegralFibre.series_map
#print axioms ECIdentity.IntegralFibre.abscissa_map
#print axioms ECIdentity.IntegralFibre.curve_map
#print axioms ECIdentity.IntegralFibre.familyTate_a1_map
#print axioms ECIdentity.IntegralFibre.familyTate_a2_map
#print axioms ECIdentity.IntegralFibre.familyTate_a3_map
#print axioms ECIdentity.IntegralFibre.familyTate_a4_map
#print axioms ECIdentity.IntegralFibre.familyTate_a6_map
#print axioms ECIdentity.IntegralFibre.familyTate_map
#print axioms ECIdentity.IntegralFibre.series_mod
#print axioms ECIdentity.IntegralFibre.abscissa_mod
#print axioms ECIdentity.IntegralFibre.curve_mod
#print axioms ECIdentity.IntegralFibre.familyTate_mod
#print axioms ECIdentity.IntegralFibre.lift_exists
#print axioms ECIdentity.IntegralFibre.ordinate_start
#print axioms ECIdentity.IntegralFibre.ordinate_equation
#print axioms ECIdentity.IntegralFibre.ordinate_unique
#print axioms ECIdentity.IntegralFibre.ordinate_gap
#print axioms ECIdentity.IntegralFibre.vertical_unit
#print axioms ECIdentity.IntegralFibre.denominator_unit
#print axioms ECIdentity.IntegralFibre.specialize_restrict
#print axioms ECIdentity.IntegralFibre.specialize_delta
#print axioms ECIdentity.IntegralFibre.vertical_map
#print axioms ECIdentity.IntegralFibre.ordinate_map
#print axioms ECIdentity.IntegralFibre.horizontal_map
#print axioms ECIdentity.IntegralFibre.specialize_natural
#print axioms ECIdentity.IntegralFibre.specialize_map
#print axioms ECIdentity.IntegralFibre.specialize_map_auto
#print axioms ECIdentity.IntegralFibre.vertical_mod
#print axioms ECIdentity.IntegralFibre.horizontal_mod
#print axioms ECIdentity.IntegralFibre.ordinate_mod
#print axioms ECIdentity.IntegralFibre.specialize_mod
#print axioms ECIdentity.IntegralFibre.specialize_mod_apply
#print axioms ECIdentity.IntegralFibre.map_primeSplit
#print axioms ECIdentity.IntegralFibre.map_frame
