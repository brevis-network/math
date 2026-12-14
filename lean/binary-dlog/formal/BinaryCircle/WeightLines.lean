import BinaryCircle.WeightDivisor

/-!
# Principal representatives and norm descent from elementary divisors

The needed part of the elliptic principal divisor criterion follows
by adding line divisors. A representative normalized at O with
Frobenius-fixed divisor is itself fixed. The pushforward of the divisor
of a rational function is once again rational, of degree zero and with
point sum zero. This gives the required norm descent using only
constants, with no separate theorem on invariant rational functions.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors

open FreeAbelianGroup

variable {E E₁ K F F₁ L A : Type*} [AddCommGroup E] [AddCommGroup E₁]
  [CommGroup K] [CommGroup F] [CommGroup L] [CommGroup A]
  {π : E →+ E} {Q : E} {q : ℕ}

theorem class_fourth (Z : Div π) : π (π (π (π (cls π Z)))) = cls π Z := by
  rw [← fr_class, ← fr_class, ← fr_class, ← fr_class, fourth]

/-- A normalized line divided by the vertical line at the group sum.
These are the only required principal representatives over the fourth
extension. The group L allows products and quotients of them. -/
structure Lines (π : E →+ E) (L : Type*) [CommGroup L] where
  divisor : L → Div π
  mul : ∀ a b, divisor (a*b) = divisor a + divisor b
  line : ∀ U V : E, π (π (π (π U))) = U → π (π (π (π V))) = V →
    ∃ t, divisor t = pt π U + pt π V - pt π (U+V) - pt π 0

namespace Lines

variable (B : Lines π L)

theorem one : B.divisor 1 = 0 := by
  have h := B.mul 1 1
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem inv (a : L) : B.divisor a⁻¹ = -B.divisor a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← B.mul, inv_mul_cancel, B.one]

/-- The degree and the point sum are the only corrections necessary
to produce an explicit principal representative. -/
theorem corrected (Z : Div π) :
    ∃ t, B.divisor t =
      Z - degree π Z • pt π 0 - (pt π (cls π Z) - pt π 0) := by
  induction Z using FreeAbelianGroup.induction_on with
  | zero =>
    refine ⟨1,?_⟩
    simp only [B.one, map_zero, zero_smul, sub_self]
  | of x =>
    refine ⟨1,?_⟩
    rw [B.one, degree, cls, lift_apply_of, lift_apply_of, pt_of x.property, one_smul, sub_self]
  | neg x _ =>
    obtain ⟨t,ht⟩ := B.line x.val (-x.val) x.property (by simp only [map_neg,x.property])
    refine ⟨t⁻¹,?_⟩
    rw [B.inv, ht, add_neg_cancel, pt_of x.property, map_neg, map_neg, degree, cls,
      lift_apply_of, lift_apply_of, neg_smul, one_smul]
    abel
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    obtain ⟨t,ht⟩ := B.line _ _ (class_fourth x) (class_fourth y)
    refine ⟨a*b*t,?_⟩
    rw [B.mul, B.mul, ha, hb, ht, map_add, map_add, add_smul]
    abel

omit [CommGroup F] in
/-- Coefficient Frobenius preserves the normalization. Thus it suffices
to descend fixed normalized functions, which is field descent for
coefficients. -/
theorem principal (div : F → Div π)
    (hi : Function.Injective B.divisor)
    (σ : L → L) (hσ : ∀ t, B.divisor (σ t) = fr π (B.divisor t))
    (hfix : ∀ t, σ t = t → ∃ f, div f = B.divisor t)
    (Z : Div π) (hr : fr π Z = Z) (hd : degree π Z = 0) (hc : cls π Z = 0) :
    ∃ f, div f = Z := by
  obtain ⟨t,ht⟩ := B.corrected Z
  rw [hd, hc, zero_smul, sub_zero, sub_self, sub_zero] at ht
  obtain ⟨f,hf⟩ := hfix t (hi (by rw [hσ, ht, hr]))
  exact ⟨f,hf.trans ht⟩

end Lines

section Push

variable {π₁ : E₁ →+ E₁} {ν : E₁ →+ E}

def deg₁ (E₁ : Type*) : FreeAbelianGroup E₁ →+ ℤ := lift (fun _ => 1)

def cls₁ (E₁ : Type*) [AddCommGroup E₁] : FreeAbelianGroup E₁ →+ E₁ := lift id

/-- Degree and point sum of the restricted pushforward. -/
theorem push_class (hν : ∀ U, ν (π₁ U) = π (ν U))
    {Z : FreeAbelianGroup E₁} (hZ : ∀ U ∈ Z.support, π₁ (π₁ (π₁ (π₁ U))) = U) :
    degree π (push π ν Z) = deg₁ E₁ Z ∧ cls π (push π ν Z) = ν (cls₁ E₁ Z) := by
  have h := support_generated hZ
  clear hZ
  induction h using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨U,hU,rfl⟩ := hx
    have hv : π (π (π (π (ν U)))) = ν U := by rw [← hν, ← hν, ← hν, ← hν, hU]
    rw [push_point, pt_of hv, degree, deg₁, cls, cls₁, lift_apply_of, lift_apply_of,
      lift_apply_of, lift_apply_of]
    exact ⟨rfl,rfl⟩
  | zero => simp
  | neg x _ hx => simp only [map_neg,hx.1,hx.2,and_self]
  | add x y _ _ hx hy => simp only [map_add,hx.1,hx.2,hy.1,hy.2,and_self]

variable {div : F → Div π} {ev : F →* K} {hQ : π Q = Q}

/-- A rational principal divisor supported on the fourth extension
has a rational principal pushforward. This uses additivity of ν. -/
theorem Functions.push_principal (B : Functions hQ div ev q)
    (hi : Function.Injective π) (hν : ∀ U, ν (π₁ U) = π (ν U))
    {Z : FreeAbelianGroup E₁} (hZ : ∀ U ∈ Z.support, π₁ (π₁ (π₁ (π₁ U))) = U)
    (hr : conjugate π₁ Z = Z) (hd : deg₁ E₁ Z = 0) (hc : cls₁ E₁ Z = 0) :
    ∃ f, div f = push π ν Z := by
  obtain ⟨hdeg,hcls⟩ := push_class hν hZ
  exact B.principal _ (by rw [← push_fr hi hν, hr]) (hdeg.trans hd)
    (by rw [hcls,hc,map_zero])

omit [AddCommGroup E₁] in
/-- Two rational functions with equal divisor differ by a ground-field
constant. Every such constant is pulled back from the base. -/
theorem adjust_constant (divisor : A → FreeAbelianGroup E₁)
    (hm : ∀ a b, divisor (a*b) = divisor a + divisor b)
    (pull : F →* A) (h0 : ∀ a, divisor a = 0 → ∃ f, pull f = a)
    {a : A} {f : F} (he : divisor a = divisor (pull f)) : ∃ g, pull g = a := by
  have hz : divisor (a / pull f) = 0 := by
    have h := hm (a / pull f) (pull f)
    rw [div_mul_cancel, he] at h
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  obtain ⟨c,hc⟩ := h0 _ hz
  exact ⟨c*f, by rw [map_mul, hc, div_mul_cancel]⟩

variable [Fintype ν.ker] {hs : Function.Surjective ν}

/-- This is precisely the descent field of Along, including the
form in which the orbit product will be used. It does not require a
general theorem identifying invariant subfields. -/
theorem Functions.descent (B : Functions hQ div ev q)
    (hi : Function.Injective π) (hν : ∀ U, ν (π₁ U) = π (ν U))
    (div₁ : F₁ → FreeAbelianGroup E₁)
    (hsupp : ∀ g, ∀ U ∈ (div₁ g).support, π₁ (π₁ (π₁ (π₁ U))) = U)
    (hr : ∀ g, conjugate π₁ (div₁ g) = div₁ g)
    (hd : ∀ g, deg₁ E₁ (div₁ g) = 0) (hc : ∀ g, cls₁ E₁ (div₁ g) = 0)
    (tr : ν.ker → A →* A) (divisor : A → FreeAbelianGroup E₁)
    (hm : ∀ a b, divisor (a*b) = divisor a + divisor b)
    (pull : F →* A) (hp : ∀ f, divisor (pull f) = pullDiv π hs (div f))
    (h0 : ∀ a, divisor a = 0 → ∃ f, pull f = a) :
    ∀ g a, (∀ i, tr i a = a) →
    divisor a = pullDiv π hs (push π ν (div₁ g)) → ∃ f, pull f = a := by
  intro g a _ ha
  obtain ⟨f,hf⟩ := B.push_principal hi hν (hsupp g) (hr g) (hd g) (hc g)
  exact adjust_constant divisor hm pull h0 (f := f) (by rw [hp, hf, ha])

end Push

end BinaryCircle.Weight.Divisors
