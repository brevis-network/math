import BinaryCircle.Restrictions
import BinaryCircle.WeightEvaluate

/-!
# Regular evaluation via the residue of an affine point

Intermediate sums and products in a bilinear expression can vanish.
The regularity relation therefore includes the value zero. A unit
with nonzero residue agrees with the multiplicative value map of
the geometric functions.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine FreeAbelianGroup

variable {k R J : Type*} [Field k] [CommRing R] [Field J] [Algebra R J]

/-- Evaluation of a fraction in the local ring of an affine point. -/
def Regular (e : R →+* k) (f : J) (x : k) : Prop :=
  ∃ a b : R, e b ≠ 0 ∧ algebraMap R J a = f * algebraMap R J b ∧ e a = x * e b

namespace Regular

variable {e : R →+* k} {f g : J} {x y : k}

theorem ofRing (e : R →+* k) (a : R) : Regular e (algebraMap R J a) (e a) :=
  ⟨a,1,by simp,by simp,by simp⟩

theorem mul (hf : Regular e f x) (hg : Regular e g y) : Regular e (f*g) (x*y) := by
  obtain ⟨a,b,hb,he,ha⟩ := hf
  obtain ⟨c,d,hd,he',hc⟩ := hg
  refine ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_mul,map_mul,he,he',mul_mul_mul_comm]
  · rw [map_mul,map_mul,ha,hc,mul_mul_mul_comm]

theorem add (hf : Regular e f x) (hg : Regular e g y) : Regular e (f+g) (x+y) := by
  obtain ⟨a,b,hb,he,ha⟩ := hf
  obtain ⟨c,d,hd,he',hc⟩ := hg
  refine ⟨a*d+c*b,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,he,he']
    ring
  · rw [map_add,map_mul,map_mul,map_mul,ha,hc]
    ring

theorem neg (hf : Regular e f x) : Regular e (-f) (-x) := by
  obtain ⟨a,b,hb,he,ha⟩ := hf
  exact ⟨-a,b,hb,by rw [map_neg,he,neg_mul],by rw [map_neg,ha,neg_mul]⟩

theorem sub (hf : Regular e f x) (hg : Regular e g y) : Regular e (f-g) (x-y) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact hf.add hg.neg

theorem inv (hf : Regular e f x) (hx : x ≠ 0) (hn : f ≠ 0) : Regular e f⁻¹ x⁻¹ := by
  obtain ⟨a,b,hb,he,ha⟩ := hf
  exact ⟨b,a,by rw [ha]; exact mul_ne_zero hx hb,by rw [he,inv_mul_cancel_left₀ hn],
    by rw [ha,inv_mul_cancel_left₀ hx]⟩

variable [IsFractionRing R J]

theorem zero (hf : Regular e (0 : J) x) : x = 0 := by
  obtain ⟨a,b,hb,he,ha⟩ := hf
  rw [zero_mul,← map_zero (algebraMap R J)] at he
  have h := IsFractionRing.injective R J he
  rw [h,map_zero] at ha
  exact (mul_eq_zero.mp ha.symm).resolve_right hb

theorem ne_zero (hf : Regular e f x) (hx : x ≠ 0) : f ≠ 0 := by
  rintro rfl
  exact hx hf.zero

theorem unique (hf : Regular e f x) (hg : Regular e f y) : x = y := by
  have h := hf.sub hg
  rw [sub_self] at h
  exact sub_eq_zero.mp h.zero

theorem div (hf : Regular e f x) (hg : Regular e g y) (hy : y ≠ 0) :
    Regular e (f/g) (x/y) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact hf.mul (hg.inv hy (hg.ne_zero hy))

theorem value {z : Jˣ} (hf : Regular e z.val x) (hx : x ≠ 0) :
    (At.value e z).val = x := by
  have he : At e z (Units.mk0 x hx) := hf
  rw [he.value_eq]
  rfl

end Regular

variable {W : Affine k}

def coefficient (W : Affine k) : k →+* W.FunctionField :=
  (algebraMap W.CoordinateRing W.FunctionField).comp (algebraMap k W.CoordinateRing)

def coefficientAction (σ : k ≃+* k) (hW : W.map σ.toRingHom = W) :
    W.FunctionField →+* W.FunctionField :=
  (IsFractionRing.ringEquivOfRingEquiv (K := W.FunctionField) (L := W.FunctionField)
    (coefEquiv σ hW)).toRingHom

theorem act_coeff (σ : k ≃+* k) (hW : W.map σ.toRingHom = W) (a : k) :
    coefficientAction σ hW (coefficient W a) = coefficient W (σ a) := by
  change IsFractionRing.ringEquivOfRingEquiv (K := W.FunctionField) (L := W.FunctionField)
    (coefEquiv σ hW) (algebraMap W.CoordinateRing W.FunctionField
      (algebraMap k W.CoordinateRing a)) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap,coefEquiv_scalar]
  rfl

theorem regular_coeff {U : W.Point} (hU : U ≠ 0) (a : k) :
    Regular (ev U hU) (coefficient W a) a := by
  have he := Regular.ofRing (J := W.FunctionField) (ev U hU) (algebraMap k W.CoordinateRing a)
  rw [ev_scalar] at he
  exact he

variable [DecidableEq k] {E Z K F F₁ A H : Type*}
  [AddCommGroup E] [AddCommGroup Z] [CommGroup K] [CommGroup A]
  [AddCommGroup H] [Fintype H]
  {π : E →+ E} {π₁ : W.Point →+ W.Point} {ν : W.Point →+ E} {Q : E}
  {pt : E → Z} {div : F → Z} {div₁ : F₁ → FreeAbelianGroup W.Point}
  {eval : F → K} {q m : ℕ}
  {κ : H →+ W.Point} {S : Source π Q pt div eval q m}
  {C : Cover S π₁ ν of (Divisors.conjugate π₁) div₁ κ A kˣ}

/-- The coefficient action and the values are the ones on the
geometric function field and the coordinate ring. -/
def evaluation (G : GeometricFunctions C W.FunctionFieldˣ)
    (σ : k ≃+* k) (hW : W.map σ.toRingHom = W) (hσ : ∀ a : k, σ a = a^q)
    (Y : H → W.Point) (hy : ∀ i, Y i ≠ 0)
    (hb : G.bar = action σ hW)
    (hv : ∀ z i, G.value z i = At.value (ev (Y i) (hy i)) z) :
    Evaluation G (fun z => z.val) where
  coeff := coefficient W
  act := coefficientAction σ hW
  action z := by rw [hb]; rfl
  constant a := by rw [act_coeff,hσ]
  atPoint i := Regular (ev (Y i) (hy i))
  scalar i := regular_coeff (hy i)
  mul hf hg := hf.mul hg
  add hf hg := hf.add hg
  zero hf := hf.zero
  value z _ hf hx := by rw [hv]; exact hf.value hx

end BinaryCircle.Weight.Divisors.Weierstrass
