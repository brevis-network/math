import ECIdentity.TateParameter

/-!
# Base change of the integral Tate parameters

The coefficient ring map need not be injective. The five residual equations
and their initial data are preserved, so uniqueness identifies the images
of all five parameters at once. In particular no root extraction is
required after reducing to a new characteristic.
-/

namespace ECIdentity.ParameterTransport

open PowerSeries TateChange TateParameter

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The coefficients of the second long Weierstrass family are the
coefficientwise images of the first. -/
structure Matches (f : R →+* S) (a : Family R) (b : Family S) : Prop where
  h1 : PowerSeries.map f a.a1 = b.a1
  h2 : PowerSeries.map f a.a2 = b.a2
  h3 : PowerSeries.map f a.a3 = b.a3
  h4 : PowerSeries.map f a.a4 = b.a4
  h6 : PowerSeries.map f a.a6 = b.a6

theorem A4_map (f : R →+* S) : PowerSeries.map f (A4 : R⟦X⟧) = (A4 : S⟦X⟧) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_map, A4, A4, coeff_mk, coeff_mk, map_mul, map_neg, map_ofNat, map_natCast]

/-- The integer division by twelve in the definition of the coefficients
of A6 has already taken place before either cast. -/
theorem A6_map (f : R →+* S) : PowerSeries.map f (A6 : R⟦X⟧) = (A6 : S⟦X⟧) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_map, A6, A6, coeff_mk, coeff_mk, map_neg, map_natCast]

theorem subst_map (f : R →+* S) {t : R⟦X⟧} (ht : constantCoeff t = 0) (F : R⟦X⟧) :
    PowerSeries.map f (F.subst t) = (PowerSeries.map f F).subst (PowerSeries.map f t) :=
  PowerSeries.map_subst (h := f) (HasSubst.of_constantCoeff_zero' ht) F

variable {f : R →+* S} {a : Family R} {b : Family S}

theorem residual_map (h : Matches f a b) (p : Five R⟦X⟧)
    (ht : constantCoeff (p .t) = 0) (j : Slot) :
    PowerSeries.map f (TateChange.residual a p j) = TateChange.residual b (fun i => PowerSeries.map f (p i)) j := by
  cases j <;> simp only [TateChange.residual, B1, B2, B3, B4, B6, map_add, map_sub, map_mul, map_pow,
    map_ofNat, h.h1, h.h2, h.h3, h.h4, h.h6, subst_map f ht, A4_map, A6_map]

/-- The simultaneous lift of t, w, r, s and γ commutes with base change. -/
theorem parameters_map (h : Matches f a b) (j : Slot) :
    PowerSeries.map f (parameters a j) = parameters b j := by
  let p : Five S⟦X⟧ := fun i => PowerSeries.map f (parameters a i)
  have hp : row 0 p = base := by
    funext i
    have hi : coeff 0 (parameters a i) = base i := congrFun (parameters_base a) i
    rw [row, show p i = _ by rfl, coeff_map, hi]
    cases i <;> simp [base]
  have he : TateChange.residual b p = 0 := by
    funext i
    unfold p
    rw [← residual_map h _ (t_zero a), parameters_solve, Pi.zero_apply, Pi.zero_apply,
      map_zero]
  have hu : p = parameters b := (exists_unique_change b).unique
    ⟨hp, he⟩ ⟨parameters_base b, parameters_solve b⟩
  exact congrFun hu j

theorem scale_map (h : Matches f a b) :
    Units.map (PowerSeries.map f).toMonoidHom (scale_unit a).unit = (scale_unit b).unit := by
  apply Units.ext
  change PowerSeries.map f (scale_unit a).unit.val = (scale_unit b).unit.val
  rw [IsUnit.unit_spec, IsUnit.unit_spec, parameters_map h]

/-- The normalized coordinate (x-r)/γ² is compatible with the same
coefficientwise map, since γ is already a unit of the source ring. -/
theorem normalizeX_map (h : Matches f a b) (x : PowerSeries R) :
    PowerSeries.map f (normalizeX a x) = normalizeX b (PowerSeries.map f x) := by
  have hi : PowerSeries.map f (scale_unit a).unit⁻¹.val = (scale_unit b).unit⁻¹.val := by
    change (Units.map (PowerSeries.map f).toMonoidHom (scale_unit a).unit⁻¹).val = _
    rw [map_inv, scale_map h]
  rw [normalizeX, normalizeX, map_mul, map_pow, hi, map_sub, parameters_map h]

#print axioms A4_map
#print axioms A6_map
#print axioms subst_map
#print axioms residual_map
#print axioms parameters_map
#print axioms scale_map
#print axioms normalizeX_map

end ECIdentity.ParameterTransport
