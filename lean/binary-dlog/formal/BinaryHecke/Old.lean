import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.Ring

/-!
# The old-line pairing and the augmentation ideal

We isolate the integral argument needed for the congruence bound.
The representation-theoretic multiplicity-one input is a rank-one
space **over the fraction field**. Nondegeneracy of the pairing on the
entire Hecke lattice is not needed. It suffices that one lattice vector
has unit pairing with the chosen old vector.

The geometric counting formulas for the two degeneracy maps and the
vanishing of constant terms under a Hecke difference are explicit
inputs below.
-/

namespace BinaryHecke.Old

variable {R T S : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [AddCommGroup S] [Module R S]

section Integral

/-- The simultaneous eigenspace condition at a character of the algebra. -/
def Eigen (χ : T →ₐ[R] R) (ρ : T →ₐ[R] Module.End R S) (h : S) : Prop :=
  ∀ a : T, ρ a h = χ a • h

/-- The form of multiplicity one obtained by clearing denominators. -/
def Line (χ : T →ₐ[R] R) (ρ : T →ₐ[R] Module.End R S) (h : S) : Prop :=
  ∀ x : S, Eigen χ ρ x → ∃ a b : R, b ≠ 0 ∧ b • x = a • h

variable {χ : T →ₐ[R] R} {ρ : T →ₐ[R] Module.End R S} {h y : S}

/-- A member of the annihilator of the augmentation ideal carries
every vector into the simultaneous eigenspace. -/
theorem annihilator_eigen {t : T}
    (ht : t ∈ Module.annihilator T (RingHom.ker χ)) (y : S) :
    Eigen χ ρ (ρ t y) := by
  intro a
  have hI : a - algebraMap R T (χ a) ∈ RingHom.ker χ := by
    rw [RingHom.mem_ker,map_sub,χ.commutes,Algebra.algebraMap_self_apply,sub_self]
  have hm : t * (a - algebraMap R T (χ a)) = 0 :=
    congrArg Subtype.val (Module.mem_annihilator.mp ht ⟨_,hI⟩)
  have ha : a*t = algebraMap R T (χ a) * t := by
    rw [mul_comm, mul_comm _ t]
    exact sub_eq_zero.mp (by rw [← mul_sub,hm])
  rw [← Module.End.mul_apply, ← map_mul, ha, ← Algebra.smul_def, map_smul,
    LinearMap.smul_apply]

variable [IsDomain R]

/-- A one-dimensional generic eigenspace yields the denominator-cleared
line condition. The common eigenspace over the fraction field may be
supplied by any model of scalar extension. -/
theorem line_of_rank_one {K V : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    (j : S →ₗ[R] V) (hj : Function.Injective j) (E : Submodule K V)
    (hE : Module.finrank K E = 1)
    (he : ∀ x, Eigen χ ρ x → j x ∈ E)
    (hh : Eigen χ ρ h) (hn : h ≠ 0) :
    Line χ ρ h := by
  intro x hx
  have hx' := he x hx
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hE (he h hh)
    ((map_ne_zero_iff j hj).mpr hn)] at hx'
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hx'
  obtain ⟨a,b,hb,hdiv⟩ := IsFractionRing.div_surjective R k
  refine ⟨a,b,mem_nonZeroDivisors_iff_ne_zero.mp hb, hj ?_⟩
  rw [map_smul, map_smul, ← hk,
    ← IsScalarTower.algebraMap_smul K, ← IsScalarTower.algebraMap_smul K a,
    ← mul_smul, ← hdiv,
    mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)]

/-- Integral cross multiplication keeps the valuation of the self-pairing
even if the scalar on the generic line was initially a fraction. -/
theorem pairing_identity (B : LinearMap.BilinForm R S)
    (ha : ∀ (a : T) (x y : S), B (ρ a x) y = B x (ρ a y))
    (hh : Eigen χ ρ h) (hl : Line χ ρ h) (y : S)
    {t : T} (ht : t ∈ Module.annihilator T (RingHom.ker χ)) :
    χ t * (B h y)^2 = B (ρ t y) y * B h h := by
  obtain ⟨a,b,hb,he⟩ := hl _ (annihilator_eigen ht y)
  have h₁ : b * (χ t * B h y) = a * B h h := by
    have h₀ := congrArg (B h) he
    rwa [map_smul, ← ha t, hh t, map_smul, LinearMap.smul_apply,
      map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h₀
  have h₂ : b * B (ρ t y) y = a * B h y := by
    have h₀ := congrArg (fun z => B z y) he
    simpa only [map_smul,LinearMap.smul_apply,smul_eq_mul] using h₀
  apply mul_left_cancel₀ hb
  rw [sq, ← mul_assoc (χ t), ← mul_assoc b, h₁, ← mul_assoc b, h₂]
  ring

/-- Divisibility version, in particular for a prime power in a DVR. -/
theorem annihilator_dvd (B : LinearMap.BilinForm R S)
    (ha : ∀ (a : T) (x y : S), B (ρ a x) y = B x (ρ a y))
    (hh : Eigen χ ρ h) (hl : Line χ ρ h) (hy : IsUnit (B h y))
    {r : R} (hd : r ∣ B h h) :
    ∀ t ∈ Module.annihilator T (RingHom.ker χ), r ∣ χ t := by
  intro t ht
  rw [← (hy.pow 2).dvd_mul_right, pairing_identity B ha hh hl y ht]
  exact dvd_mul_of_dvd_right hd _

/-- Reduction to an arbitrary coefficient algebra, ready to be used
with the cotangent-space argument. -/
theorem annihilator_zero {A : Type*} [CommRing A] [Algebra R A]
    (B : LinearMap.BilinForm R S)
    (ha : ∀ (a : T) (x y : S), B (ρ a x) y = B x (ρ a y))
    (hh : Eigen χ ρ h) (hl : Line χ ρ h) (hy : IsUnit (B h y))
    (hz : algebraMap R A (B h h) = 0) :
    ∀ t ∈ Module.annihilator T (RingHom.ker χ), algebraMap R A (χ t) = 0 := by
  intro t ht
  apply ((hy.pow 2).map (algebraMap R A)).mul_right_cancel
  rw [← map_mul, pairing_identity B ha hh hl y ht, map_mul, hz, mul_zero, zero_mul]

end Integral

section Degeneracy

variable {V C : Type*} [AddCommGroup V] [Module R V] [AddCommGroup C] [Module R C]

/-- The sign-minus line and its normalization. The two scalar identities
on the pullback vector are the geometric degeneracy formulas. -/
theorem degeneracy_self (B : LinearMap.BilinForm R V) (W : Module.End R V)
    (hadj : ∀ x y, B (W x) y = B x (W y)) (hw : Function.Involutive W)
    {f : V} {d a e : R} (hdiag : B f f = d * a) (hcross : B f (W f) = e * a) :
    B (f - W f) (f - W f) = 2 * (d - e) * a := by
  rw [map_sub B,LinearMap.sub_apply,map_sub,map_sub,hadj,hadj,hw f,hdiag,hcross]
  ring

/-- The level-raising factor has the indicated two factors integrally.
Here u is a unit, q is the cardinality at a rational point, and the
marked point has degree two. -/
theorem raising_factor (q : R) (u : Rˣ) :
    q^2 + 1 - q*((u:R)^2 + (u⁻¹:Rˣ).val^2) =
      (q - (u:R)^2) * (q - (u⁻¹:Rˣ).val^2) := by
  have hu : (u:R)^2 * (u⁻¹:Rˣ).val^2 = 1 := by
    rw [← mul_pow, ← Units.val_mul, mul_inv_cancel,Units.val_one,one_pow]
  calc
    _ = q^2 + (u:R)^2 * (u⁻¹:Rˣ).val^2 - q*((u:R)^2 + (u⁻¹:Rˣ).val^2) := by rw [hu]
    _ = _ := by ring

theorem degeneracy_zero {A : Type*} [CommRing A] [Algebra R A]
    (B : LinearMap.BilinForm R V) (W : Module.End R V)
    (hadj : ∀ x y, B (W x) y = B x (W y)) (hw : Function.Involutive W)
    {f : V} {a q : R} {u : Rˣ}
    (hdiag : B f f = (q^2 + 1) * a)
    (hcross : B f (W f) = q*((u:R)^2 + (u⁻¹:Rˣ).val^2) * a)
    (hu : algebraMap R A ((u:R)^2) = algebraMap R A q) :
    algebraMap R A (B (f - W f) (f - W f)) = 0 := by
  rw [degeneracy_self B W hadj hw hdiag hcross, raising_factor, map_mul, map_mul,
    map_mul, map_sub, hu, sub_self, zero_mul, mul_zero, zero_mul]

/-- The auxiliary difference eigenvalue is a unit whenever q, q−1 and
q⁵−1 are units in the relevant residue calculation. We state the unit
hypotheses on the lifted even powers of u. -/
theorem difference_unit {q : R} {u : Rˣ} (hq : IsUnit q)
    (h₂ : IsUnit ((u:R)^2 - 1)) (h₁₀ : IsUnit ((u:R)^10 - 1)) :
    IsUnit (q * ((u:R)^4 + (u⁻¹:Rˣ).val^4 - (u:R)^6 - (u⁻¹:Rˣ).val^6)) := by
  have h : ((u:R)^4 + (u⁻¹:Rˣ).val^4 - (u:R)^6 - (u⁻¹:Rˣ).val^6) * (u:R)^6 =
      -(((u:R)^2 - 1) * ((u:R)^10 - 1)) := by
    have he (n : ℕ) : (u⁻¹:Rˣ).val^n * (u:R)^n = 1 := by
      rw [← mul_pow,← Units.val_mul, inv_mul_cancel,Units.val_one,one_pow]
    have h4 : (u⁻¹:Rˣ).val^4 * (u:R)^6 = (u:R)^2 := by
      rw [show 6 = 4 + 2 by rfl, pow_add, ← mul_assoc, he, one_mul]
    rw [sub_mul, sub_mul, add_mul, h4, he]
    ring
  apply hq.mul
  exact (IsUnit.mul_iff.mp (h.symm ▸ (h₂.mul h₁₀).neg)).1

/-- A difference of two operators with identical constant-term
actions kills every constant term. -/
theorem difference_kills (C₀ : V →ₗ[R] C) (T₂ T₃ : Module.End R V)
    (h : ∀ z, C₀ (T₂ z) = C₀ (T₃ z)) (z : V) :
    C₀ ((T₂ - T₃) z) = 0 := by
  rw [LinearMap.sub_apply, map_sub, h, sub_self]

/-- Taking the negative sign after killing constant terms produces a
cusp vector. We use 1-W, which multiplies the normalized projector by
the unit 2. This needs no inverse in the coefficient ring. -/
theorem projected_unit
    (B : LinearMap.BilinForm R S) (b : LinearMap.BilinForm R V) (j : S →ₗ[R] V)
    (hb : ∀ h y, B h y = b (j h) (j y))
    (C₀ : V →ₗ[R] C) (W L : Module.End R V)
    (hs : ∀ v, C₀ v = 0 → W v = -v → v ∈ j.range)
    (hw : Function.Involutive W) (hcomm : ∀ x, W (L x) = L (W x))
    (hkill : ∀ x, C₀ (L x) = 0)
    (hwAdj : ∀ x y, b (W x) y = b x (W y))
    (hLAdj : ∀ x y, b (L x) y = b x (L y))
    {h : S} {z : V} {e : R} (hh : W (j h) = -j h)
    (he : L (j h) = e • j h) (hu : IsUnit e) (ht : IsUnit (2:R))
    (hz : IsUnit (b (j h) z)) :
    ∃ y : S, IsUnit (B h y) := by
  have hsign : W (L (z - W z)) = -L (z - W z) := by
    rw [hcomm, map_sub W, hw z, ← neg_sub, map_neg]
  obtain ⟨y,hy⟩ := LinearMap.mem_range.mp (hs _ (hkill _) hsign)
  have heq : B h y = e * (2 * b (j h) z) := by
    rw [hb,hy,← hLAdj,he,map_smul,LinearMap.smul_apply,smul_eq_mul,
      map_sub,← hwAdj,hh,map_neg,LinearMap.neg_apply, sub_neg_eq_add, two_mul]
  refine ⟨y, ?_⟩
  rw [heq]
  exact hu.mul (ht.mul hz)

end Degeneracy

section Primitive

variable [IsLocalRing R]

/-- Propagate a unit coordinate if the difference across an edge is a
nonunit. This needs only the local-ring axiom. -/
theorem propagate {a b : R} (ha : IsUnit a) (he : ¬IsUnit (a - b)) : IsUnit b := by
  obtain ⟨v,hv⟩ := ha.exists_left_inv
  have h : v * (a - b) + v * b = 1 := by rw [← mul_add,sub_add_cancel,hv]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h with hbad | hgood
  · exact False.elim (he (IsUnit.mul_iff.mp hbad).2)
  · exact (IsUnit.mul_iff.mp hgood).2

/-- A path from a unit vertex to a vertex outside the support certifies
primitivity of the pullback difference. The graph may be infinite. -/
theorem primitive_edge {V E : Type*} (s t : E → V) (f : V → R)
    {x y : V} (hx : IsUnit (f x)) (hy : f y = 0)
    (hp : Relation.ReflTransGen (fun i j => ∃ e, s e = i ∧ t e = j) x y) :
    ∃ e, IsUnit (f (s e) - f (t e)) := by
  by_contra! hn
  have h : ∀ z, Relation.ReflTransGen (fun i j => ∃ e, s e = i ∧ t e = j) x z →
      IsUnit (f z) := by
    intro z hz
    induction hz with
    | refl => exact hx
    | tail _ he ih =>
      obtain ⟨e,he,he'⟩ := he
      exact propagate ih (by rw [← he,← he']; exact hn e)
  exact (h y hp).ne_zero hy

end Primitive

section Weighted

variable {E V : Type*} [Fintype E] [Fintype V]

/-- Finite weighted pairing, after restricting to the relevant flags. -/
def weighted (w : E → R) : LinearMap.BilinForm R (E → R) :=
  LinearMap.mk₂ R (fun f g => ∑ e, w e * f e * g e)
    (by intro f g h; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (by
      intro a f h
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Fintype.sum_congr
      intro i
      ring)
    (by intro f g h; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro a f h
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Fintype.sum_congr
      intro i
      ring)

theorem weighted_apply (w f g : E → R) :
    weighted w f g = ∑ e, w e * f e * g e := rfl

theorem weighted_delta [DecidableEq E] (w f : E → R) (e : E) :
    weighted w f (Pi.single e 1) = w e * f e := by
  rw [weighted_apply,Fintype.sum_eq_single e]
  · simp
  · intro i hi
    simp [hi]

theorem weighted_swap {w : E → R} (W : E ≃ E)
    (hw : Function.Involutive W) (h : ∀ e, w (W e) = w e) (f g : E → R) :
    weighted w (f ∘ W) g = weighted w f (g ∘ W) := by
  rw [weighted_apply,weighted_apply]
  exact Fintype.sum_equiv W _ _ (fun i => by simp [Function.comp_apply, h, hw i])

variable [DecidableEq V]

/-- Push forward the flag weights along the forgetful map. It suffices
to know the weighted fiber sum above the support of f. -/
theorem weighted_fibers (w : E → R) (b : V → R) (s : E → V)
    (f : V → R) (g : E → R) (a : R)
    (h : ∀ v, f v ≠ 0 → (∑ e with s e = v, w e * g e) = a * b v * f v) :
    weighted w (f ∘ s) g = a * weighted b f f := by
  rw [weighted_apply,weighted_apply,← Finset.sum_fiberwise _ s,Finset.mul_sum]
  apply Fintype.sum_congr
  intro v
  calc
    _ = (∑ e with s e = v, w e * g e) * f v := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      rw [Function.comp_apply, (Finset.mem_filter.mp he).2]
      ring
    _ = _ := by
      by_cases hv : f v = 0
      · rw [hv]; ring
      · rw [h v hv]; ring

/-- The two degeneracy identities from weighted flag counts. -/
theorem weighted_degeneracy (w : E → R) (b : V → R) (s t : E → V)
    (f : V → R) (d a : R)
    (hsize : ∀ v, f v ≠ 0 → (∑ e with s e = v, w e) = d * b v)
    (hstep : ∀ v, f v ≠ 0 → (∑ e with s e = v, w e * f (t e)) = a * b v * f v) :
    weighted w (f ∘ s) (f ∘ s) = d * weighted b f f ∧
    weighted w (f ∘ s) (f ∘ t) = a * weighted b f f := by
  refine ⟨weighted_fibers w b s f _ d ?_,weighted_fibers w b s f _ a hstep⟩
  intro v hv
  rw [← hsize v hv,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun e he => by
    rw [Function.comp_apply,(Finset.mem_filter.mp he).2])

end Weighted

section Bound

variable [IsDomain R] [IsLocalRing R] {A : Type*} [CommRing A] [Nontrivial A]
    [Algebra R A]

omit [IsDomain R] in
/-- A surjective reduction to a nonzero ring reflects units for a
local source, including when the target has zero divisors. -/
theorem unit_of_reduction (hred : Function.Surjective (algebraMap R A))
    {x : R} (hx : IsUnit (algebraMap R A x)) : IsUnit x := by
  obtain ⟨a,ha⟩ := hx.exists_right_inv
  obtain ⟨v,rfl⟩ := hred a
  have hb : ¬IsUnit (1 - x*v) := by
    intro h
    have hz := h.map (algebraMap R A)
    rw [map_sub,map_one,map_mul,ha,sub_self] at hz
    exact hz.ne_zero rfl
  exact (IsUnit.mul_iff.mp (propagate isUnit_one hb)).1

omit [IsDomain R] in
/-- The difference eigenvalue is a unit if q is not a first or fifth
root of unity in any residue field of the indicated quotient. -/
theorem difference_unit_of_reduction (hred : Function.Surjective (algebraMap R A))
    {q : R} {u : Rˣ} (hcong : algebraMap R A ((u:R)^2) = algebraMap R A q)
    (h₁ : IsUnit (algebraMap R A q - 1))
    (h₅ : IsUnit ((algebraMap R A q)^5 - 1)) :
    IsUnit (q * ((u:R)^4 + (u⁻¹:Rˣ).val^4 - (u:R)^6 - (u⁻¹:Rˣ).val^6)) := by
  apply difference_unit
  · apply unit_of_reduction hred
    rw [← hcong]
    exact (u.isUnit.pow 2).map _
  · apply unit_of_reduction hred
    rw [map_sub,hcong,map_one]
    exact h₁
  · apply unit_of_reduction hred
    rw [map_sub,show 10 = 2 * 5 by rfl,pow_mul,map_pow,hcong,map_one]
    exact h₅

variable {V C : Type*} [AddCommGroup V] [Module R V] [AddCommGroup C] [Module R C]

/-- All the integral steps in the lower bound at once. The scalar ring
A may be the quotient by the full retained prime power. The generic
line condition follows from `line_of_rank_one`. The two degeneracy
inputs can be checked using `weighted_degeneracy`, and the unit
test vector can be supplied by `primitive_edge` and `weighted_delta`. -/
theorem old_line_bound
    {χ : T →ₐ[R] R} {ρ : T →ₐ[R] Module.End R S}
    (B : LinearMap.BilinForm R S) (b : LinearMap.BilinForm R V) (j : S →ₗ[R] V)
    (hb : ∀ h y, B h y = b (j h) (j y))
    (hadj : ∀ (a : T) (x y : S), B (ρ a x) y = B x (ρ a y))
    (C₀ : V →ₗ[R] C) (W L : Module.End R V)
    (hs : ∀ v, C₀ v = 0 → W v = -v → v ∈ j.range)
    (hw : Function.Involutive W)
    (hcomm : ∀ x, W (L x) = L (W x))
    (hkill : ∀ x, C₀ (L x) = 0)
    (hwAdj : ∀ x y, b (W x) y = b x (W y))
    (hLAdj : ∀ x y, b (L x) y = b x (L y))
    {h : S} {f z : V} {a q : R} {u : Rˣ}
    (hline : Line χ ρ h) (heig : Eigen χ ρ h)
    (hdef : j h = f - W f)
    (hdiag : b f f = (q^2 + 1) * a)
    (hcross : b f (W f) = q*((u:R)^2 + (u⁻¹:Rˣ).val^2) * a)
    (he : L (j h) = (q * ((u:R)^4 + (u⁻¹:Rˣ).val^4 - (u:R)^6 -
      (u⁻¹:Rˣ).val^6)) • j h)
    (hz : IsUnit (b (j h) z)) (ht : IsUnit (2:R))
    (hred : Function.Surjective (algebraMap R A))
    (hcong : algebraMap R A ((u:R)^2) = algebraMap R A q)
    (h₁ : IsUnit (algebraMap R A q - 1))
    (h₅ : IsUnit ((algebraMap R A q)^5 - 1)) :
    ∀ t ∈ Module.annihilator T (RingHom.ker χ), algebraMap R A (χ t) = 0 := by
  have hsign : W (j h) = -j h := by rw [hdef, map_sub,hw f,neg_sub]
  have hu := difference_unit_of_reduction hred hcong h₁ h₅
  obtain ⟨y,hy⟩ := projected_unit B b j hb C₀ W L hs hw hcomm hkill hwAdj hLAdj
    hsign he hu ht hz
  apply annihilator_zero B hadj heig hline hy
  rw [hb,hdef]
  exact degeneracy_zero b W hwAdj hw hdiag hcross hcong

end Bound

end BinaryHecke.Old
