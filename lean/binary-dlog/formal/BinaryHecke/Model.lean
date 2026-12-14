import BinaryHecke.Avoid
import BinaryHecke.Ordinary
import BinaryHecke.EvenCoordinates
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Ordinary binary curves in affine coordinates

The curve and its point group are the ones from Mathlib. The identification
of the base-field points with the fixed points is simultaneous with the
coordinate computation of the Frobenius map.
-/

namespace BinaryHecke.Model

open WeierstrassCurve
open scoped WeierstrassCurve.Affine

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A C : k}

/-- The ordinary binary curve with affine equation
`y² + xy = x³ + Ax² + C²`. -/
def curve (A C : k) : Affine k := ⟨1,A,0,0,C^2⟩

theorem discriminant [CharP k 2] (A C : k) : (curve A C).Δ = C^2 := by
  rw [Δ_of_char_two,b₈_of_char_two]
  simp [curve]

theorem elliptic [CharP k 2] (A : k) (hc : C ≠ 0) : (curve A C).IsElliptic := by
  rw [isElliptic_iff,discriminant]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hc)

theorem equation (A C x y : k) :
    (curve A C).Equation x y ↔ Kloosterman.eqn A C x y := by
  simp [Affine.equation_iff,curve,Kloosterman.eqn]

theorem equation_ext (A C : k) (x y : K) :
    ((curve A C)⁄K).Equation x y ↔
      Kloosterman.eqn (algebraMap k K A) (algebraMap k K C) x y := by
  simp [Affine.equation_iff,curve,Affine.baseChange,baseChange,map,Kloosterman.eqn]

/-- Rational points over the chosen extension. -/
abbrev Point (K : Type*) [Field K] [Algebra k K] (A C : k) := ((curve A C)⁄K).Point

def x : Point K A C → K
  | .zero => 0
  | .some z _ _ => z

def y : Point K A C → K
  | .zero => 0
  | .some _ w _ => w

theorem x_neg (P : Point K A C) : x (-P) = x P := by cases P <;> rfl

theorem y_neg [CharP K 2] (P : Point K A C) : y (-P) = y P + x P := by
  cases P with
  | zero => exact (add_zero (0 : K)).symm
  | some z w h =>
    change ((curve A C)⁄K).negY z w = w + z
    simp [Affine.negY,curve,Affine.baseChange,baseChange,map,CharTwo.sub_eq_add,CharTwo.neg_eq]

theorem pair (P Q : Point K A C) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hx : x P = x Q) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some z w h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v g => exact Affine.Point.X_eq_iff.mp hx

theorem affine (P : Point K A C) (hp : P ≠ 0) :
    Kloosterman.eqn (algebraMap k K A) (algebraMap k K C) (x P) (y P) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some z w h => exact (equation_ext A C z w).mp h.1

theorem realize [CharP k 2] (hc : C ≠ 0) (z w : K)
    (h : Kloosterman.eqn (algebraMap k K A) (algebraMap k K C) z w) :
    ∃ P : Point K A C, P ≠ 0 ∧ x P = z ∧ y P = w := by
  have hΔ : ((curve A C)⁄K).Δ ≠ 0 := by
    change ((curve A C).map (algebraMap k K)).Δ ≠ 0
    rw [map_Δ,discriminant]
    exact (map_ne_zero_iff _ (algebraMap k K).injective).mpr (pow_ne_zero _ hc)
  have hs := (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ((equation_ext A C z w).mpr h)
  exact ⟨.some z w hs,Affine.Point.some_ne_zero hs,rfl,rfl⟩

/-- The secant formula on the genuine group of points. -/
theorem secant [DecidableEq K] [CharP K 2] (P Q : Point K A C) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hne : x P + x Q ≠ 0) :
    let r := (y P + y Q) / (x P + x Q)
    r * (x P + x Q) = y P + y Q ∧
      x (P+Q) = r^2 + r + x P + x Q + algebraMap k K A := by
  refine ⟨div_mul_cancel₀ _ hne,?_⟩
  cases P with
  | zero => exact (hp rfl).elim
  | some z w h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v g =>
      have hzu : z ≠ u := mt CharTwo.add_eq_zero.mpr hne
      rw [Affine.Point.add_of_X_ne hzu]
      simp [x,y,Affine.addX,Affine.slope_of_X_ne hzu,curve,Affine.baseChange,
        baseChange,map,CharTwo.sub_eq_add]
      ring

variable [Fintype k] [DecidableEq k] [DecidableEq K]

/-- The point at infinity and all affine solutions give exactly the group order. -/
theorem card [CharP k 2] (A : k) (hc : C ≠ 0) :
    Nat.card (Point k A C) = Kloosterman.count A C := by
  have hΔ : ((curve A C)⁄k).Δ ≠ 0 := by
    change ((curve A C).map (algebraMap k k)).Δ ≠ 0
    rw [map_Δ,discriminant]
    exact pow_ne_zero _ hc
  let e : Point k A C ≃ Option {p : k × k // Kloosterman.eqn A C p.1 p.2} :=
    ((curve A C)⁄k).nonsingularPointEquiv.trans <| Equiv.optionCongr <|
      Equiv.subtypeEquivRight fun p =>
        (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).symm.trans (equation_ext A C p.1 p.2)
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_subtype]
  rfl

variable (K A C) in
/-- The additive endomorphism raising coordinates to the base-field size. -/
noncomputable def π : Point K A C →+ Point K A C :=
  Affine.Point.map (W' := curve A C) (FiniteField.frobeniusAlgHom k K)

omit [DecidableEq k] in
theorem x_frob (P : Point K A C) : x (π K A C P) = x P ^ Fintype.card k := by
  cases P with
  | zero => exact (zero_pow Fintype.card_pos.ne').symm
  | some _ _ _ => rfl

omit [DecidableEq k] in
theorem y_frob (P : Point K A C) : y (π K A C P) = y P ^ Fintype.card k := by
  cases P with
  | zero => exact (zero_pow Fintype.card_pos.ne').symm
  | some _ _ _ => rfl

variable (K A C) in
/-- Extend scalars on points from k to K. -/
noncomputable def includePoint : Point k A C →+ Point K A C :=
  Affine.Point.baseChange k K (W' := curve A C)

omit [Fintype k] in
theorem include_injective : Function.Injective (includePoint K A C) :=
  Affine.Point.map_injective (W' := curve A C) (Algebra.ofId k K)

omit [Fintype k] in
theorem include_order (Q : Point k A C) :
    addOrderOf (includePoint K A C Q) = addOrderOf Q :=
  addOrderOf_injective _ include_injective Q

theorem include_fixed (Q : Point k A C) :
    π K A C (includePoint K A C Q) = includePoint K A C Q := by
  cases Q with
  | zero => rfl
  | some z w h =>
    rw [π,includePoint,Affine.Point.baseChange,Affine.Point.map_some,
      Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨AlgHom.commutes _ z,AlgHom.commutes _ w⟩

theorem fixed_iff (P : Point K A C) :
    π K A C P = P ↔ ∃ Q : Point k A C, includePoint K A C Q = P := by
  constructor
  · intro hp
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some z w h =>
      rw [π,Affine.Point.map_some,Affine.Point.some.injEq] at hp
      obtain ⟨u,rfl⟩ := Kloosterman.preimage (algebraMap k K) rfl
        (show z ^ Fintype.card k = z from hp.1)
      obtain ⟨v,rfl⟩ := Kloosterman.preimage (algebraMap k K) rfl
        (show w ^ Fintype.card k = w from hp.2)
      have h' := ((curve A C).baseChange_nonsingular (Algebra.ofId k K).injective u v).mp h
      exact ⟨.some u v h',rfl⟩
  · rintro ⟨Q,rfl⟩
    exact include_fixed Q

theorem card_fixed [CharP k 2] (A : k) (hc : C ≠ 0) :
    Nat.card {P : Point K A C // π K A C P = P} = Kloosterman.count A C := by
  let e : Point k A C → {P : Point K A C // π K A C P = P} :=
    fun Q => ⟨includePoint K A C Q,include_fixed Q⟩
  have he : Function.Bijective e := by
    refine ⟨fun Q R h => include_injective (congrArg Subtype.val h),?_⟩
    rintro ⟨P,h⟩
    obtain ⟨Q,hQ⟩ := (fixed_iff P).mp h
    exact ⟨Q,Subtype.ext hQ⟩
  exact (Nat.card_congr (Equiv.ofBijective e he)).symm.trans (card A hc)

variable {q d : ℕ} (hk : Fintype.card k = q) (hd : 2 < d)
  (Q P : Point K A C) (hQ : addOrderOf Q = d) (hfix : π K A C Q = Q)
  (hlang : π K A C P = P + Q)

/-- Construct all the elliptic data used in the degree computation from
a rational point of order d and a solution to its Lang equation. -/
noncomputable def data : Elliptic.Data q d (Point K A C) K where
  π := π K A C
  x := x
  Q := Q
  P := P
  large := hd
  order := hQ
  fixed := hfix
  lang := hlang
  frob_ne := by
    intro Z hz
    have hinj : Function.Injective (π K A C) :=
      Affine.Point.map_injective (W' := curve A C) (FiniteField.frobeniusAlgHom k K)
    exact fun h => hz (hinj (h.trans (map_zero _).symm))
  coord := fun Z _ => by rw [x_frob,hk]
  neg := fun Z _ => x_neg Z
  pair := pair

/-- The ordinate data needed for the anti-rational line and interpolation. -/
noncomputable def ordinary [CharP k 2] [CharP K 2] (hc : C ≠ 0) :
    Anti.Ordinary (data hk hd Q P hQ hfix hlang) (algebraMap k K A) (algebraMap k K C) where
  y := y
  coord := fun Z _ => (y_frob Z).trans (congrArg (fun m => y Z ^ m) hk)
  neg := fun Z _ => y_neg Z
  affine := affine
  realize := fun z w _ h => realize hc z w h

include hk hd hQ hfix hlang in
omit [DecidableEq k] in
/-- The Lang solution on the ordinary curve satisfies the explicit sparse
polynomial in its abscissa. The secant hypotheses follow from orbit length. -/
theorem lang_polynomial [CharP K 2] :
    x P ^ (2*q+2) + x Q ^ 2 * (x P ^ 2 + x P ^ (2*q)) +
      x Q * x P ^ (q+1) + algebraMap k K C ^ 2 = 0 := by
  let D := data hk hd Q P hQ hfix hlang
  have hp : P ≠ 0 := by simpa [D,data] using D.orbit_nonzero 0
  have hq : Q ≠ 0 := D.Q_ne
  have hx : x Q ^ q = x Q := by rw [← hk,← x_frob,hfix]
  have hne : x P + x Q ≠ 0 := D.alpha_shift_ne hx
  obtain ⟨hr,hz⟩ := secant P Q hp hq hne
  rw [← hlang,x_frob,hk] at hz
  exact EvenCoordinates.lang_polynomial q (affine P hp) (affine Q hq) hne hr hz

end BinaryHecke.Model
