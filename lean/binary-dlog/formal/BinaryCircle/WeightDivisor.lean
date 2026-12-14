import BinaryCircle.WeightNorm
import BinaryCircle.Nu
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# The divisor groups in the weight construction

Use the free abelian group on the points rational over the fourth
extension on the source, and the free abelian group on all geometric
points on the quotient. Point maps, degrees, point sums, translations,
pushforward with restriction of support, and pullback over a separable
isogeny are given explicitly.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors

open FreeAbelianGroup

variable {E E₁ K F : Type*} [AddCommGroup E] [AddCommGroup E₁]
  [CommGroup K] [CommGroup F] {π : E →+ E} {Q : E} {q : ℕ}

abbrev Fourth (π : E →+ E) := {x : E // π (π (π (π x))) = x}
abbrev Div (π : E →+ E) := FreeAbelianGroup (Fourth π)

open scoped Classical in
def pt (π : E →+ E) (x : E) : Div π :=
  if h : π (π (π (π x))) = x then of (⟨x,h⟩ : Fourth π) else 0

theorem pt_of {x : E} (h : π (π (π (π x))) = x) :
    pt π x = of (⟨x,h⟩ : Fourth π) := dif_pos h

theorem pt_zero_of {x : E} (h : π (π (π (π x))) ≠ x) :
    pt π x = 0 := dif_neg h

def degree (π : E →+ E) : Div π →+ ℤ := lift (fun _ => 1)
def cls (π : E →+ E) : Div π →+ E := lift Subtype.val

def rotate (π : E →+ E) (x : Fourth π) : Fourth π := ⟨π x.val, congrArg π x.property⟩

def translate (hQ : π Q = Q) (x : Fourth π) : Fourth π :=
  ⟨x.val-Q, by simp only [map_sub, hQ, x.property]⟩

def fr (π : E →+ E) : Div π →+ Div π := FreeAbelianGroup.map (rotate π)
def shift (hQ : π Q = Q) : Div π →+ Div π := FreeAbelianGroup.map (translate hQ)

theorem degree_origin (π : E →+ E) : degree π (pt π 0) = 1 := by
  rw [pt_of (by simp), degree, lift_apply_of]

theorem fourth (π : E →+ E) (x : Div π) :
    fr π (fr π (fr π (fr π x))) = x := by
  have he : (fr π).comp ((fr π).comp ((fr π).comp (fr π))) = AddMonoidHom.id (Div π) := by
    apply lift_ext
    intro y
    simp only [AddMonoidHom.comp_apply, fr, map_of_apply, AddMonoidHom.id_apply]
    exact congrArg of (Subtype.ext y.property)
  exact DFunLike.congr_fun he x

theorem fr_degree (π : E →+ E) (x : Div π) : degree π (fr π x) = degree π x := by
  have he : (degree π).comp (fr π) = degree π :=
    lift_ext _ _ (by intro y; simp [fr, degree])
  exact DFunLike.congr_fun he x

theorem fr_class (π : E →+ E) (x : Div π) : cls π (fr π x) = π (cls π x) := by
  have he : (cls π).comp (fr π) = π.comp (cls π) :=
    lift_ext _ _ (by intro y; simp [fr, cls, rotate])
  exact DFunLike.congr_fun he x

theorem fr_point (hi : Function.Injective π) (x : E) : fr π (pt π x) = pt π (π x) := by
  by_cases h : π (π (π (π x))) = x
  · rw [pt_of h, pt_of (congrArg π h), fr, map_of_apply]
    rfl
  · rw [pt_zero_of h, pt_zero_of (mt (@hi _ _) h), map_zero]

theorem shift_degree (hQ : π Q = Q) (x : Div π) :
    degree π (shift hQ x) = degree π x := by
  have he : (degree π).comp (shift hQ) = degree π :=
    lift_ext _ _ (by intro y; simp [shift, degree])
  exact DFunLike.congr_fun he x

theorem shift_point (hQ : π Q = Q) (x : E) : shift hQ (pt π x) = pt π (x-Q) := by
  have he : π (π (π (π (x-Q)))) = x-Q ↔ π (π (π (π x))) = x := by
    simp only [map_sub, hQ, sub_left_inj]
  by_cases h : π (π (π (π x))) = x
  · rw [pt_of h, pt_of (he.mpr h), shift, map_of_apply]
    rfl
  · rw [pt_zero_of h, pt_zero_of (mt he.mp h), map_zero]

theorem commute (hQ : π Q = Q) (x : Div π) :
    shift hQ (fr π x) = fr π (shift hQ x) := by
  have he : (shift hQ).comp (fr π) = (fr π).comp (shift hQ) := by
    apply lift_ext
    intro y
    simp only [AddMonoidHom.comp_apply, fr, shift, map_of_apply]
    apply congrArg of
    exact Subtype.ext (show π y.val-Q = π (y.val-Q) by rw [map_sub,hQ])
  exact DFunLike.congr_fun he x

theorem rational_order [Fintype (Nu.G π)] (U : E) (hU : π U = U) :
    Fintype.card (Nu.G π) • U = 0 := by
  let u : Nu.G π := ⟨U,(Nu.mem_G π _).mpr hU⟩
  exact congrArg Subtype.val (card_nsmul_eq_zero (x := u))

/-- The external facts about functions in the source model. The
principal divisor criterion is applied only to rational divisors.
The constant-field and Lang identities are given in multiplicative
form, with no reference to a projection or logarithm. -/
structure Functions (hQ : π Q = Q) (div : F → Div π) (ev : F →* K) (q : ℕ) : Prop where
  principal : ∀ Z, fr π Z = Z → degree π Z = 0 → cls π Z = 0 → ∃ f, div f = Z
  rational : ∀ f, fr π (div f) = div f
  deg_principal : ∀ f, degree π (div f) = 0
  mul : ∀ f g, div (f*g) = div f + div g
  constant : ∀ f, div f = 0 → (ev f)^q = ev f
  pull : ∀ f, ∃ g, div g = shift hQ (div f) ∧ ev g = (ev f)^q

variable {hQ : π Q = Q} {div : F → Div π} {ev : F →* K}

namespace Functions

variable (A : Functions hQ div ev q)

include A in
theorem div_one : div 1 = 0 := by
  have h := A.mul 1 1
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

include A in
theorem constant_ratio (f g : F) (he : div f = div g) :
    (ev f / ev g)^q = ev f / ev g := by
  rw [← map_div]
  apply A.constant
  have h := A.mul (f/g) g
  rw [div_mul_cancel, he] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

/-- The ground-field point count is exactly the integer needed to
kill the rational class of the fourth-extension trace. -/
def source [Fintype (Nu.G π)] (hi : Function.Injective π) :
    Source π Q (pt π) div ev q (Fintype.card (Nu.G π)) where
  degree := Divisors.degree π
  cls := Divisors.cls π
  fr := Divisors.fr π
  shift := Divisors.shift hQ
  degree_zero := degree_origin π
  fourth := fourth π
  fr_degree := fr_degree π
  fr_class := fr_class π
  fr_point := fr_point hi
  shift_degree := shift_degree hQ
  shift_point := shift_point hQ
  commute := commute hQ
  kill := rational_order
  principal := A.principal
  rational := A.rational
  deg_principal := A.deg_principal
  one := ⟨1,A.div_one,map_one ev⟩
  mul := fun f g => ⟨_,A.mul f g,map_mul ev f g⟩
  constant := A.constant_ratio
  translate := A.pull

end Functions

section Quotient

variable {π₁ : E₁ →+ E₁} {ν : E₁ →+ E}

/-- Frobenius on all geometric divisors of the quotient. -/
def conjugate (π₁ : E₁ →+ E₁) := FreeAbelianGroup.map π₁

/-- Push forward and retain the support rational over the fourth
extension. The point rule remains valid outside that extension. -/
def push (π : E →+ E) (ν : E₁ →+ E) : FreeAbelianGroup E₁ →+ Div π :=
  lift (fun U => pt π (ν U))

theorem push_point (π : E →+ E) (ν : E₁ →+ E) (U : E₁) :
    push π ν (of U) = pt π (ν U) := lift_apply_of _ _

theorem push_fr (hi : Function.Injective π) (hν : ∀ U, ν (π₁ U) = π (ν U))
    (Z : FreeAbelianGroup E₁) : push π ν (conjugate π₁ Z) = fr π (push π ν Z) := by
  have he : (push π ν).comp (conjugate π₁) = (fr π).comp (push π ν) := by
    apply lift_ext
    intro U
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, conjugate, map_of_apply,
      push_point, push_point, hν, fr_point hi]
  exact DFunLike.congr_fun he Z

def shift₁ (ν : E₁ →+ E) (i : ν.ker) : FreeAbelianGroup E₁ →+ FreeAbelianGroup E₁ :=
  FreeAbelianGroup.map (fun U => U-i.val)

theorem shift₁_pt (ν : E₁ →+ E) (i : ν.ker) (U : E₁) :
    shift₁ ν i (of U) = of (U-ν.ker.subtype i) := map_of_apply _

theorem finite_kernel {k : Type*} [Field k] {n : ℕ}
    {B : BinaryHecke.Elliptic.Data q n E k} (U : BinaryHecke.Elliptic.Quotient B E₁)
    (hs : Function.Surjective U.φ) [Finite (Nu.G U.π')] :
    Finite (Nu.ν U hs).ker := by
  let i : (Nu.ν U hs).ker → Nu.G U.π' := fun y =>
    ⟨y.val, (Nu.mem_G _ _).mpr (sub_eq_zero.mp
      (by rw [← Nu.phi_ν U hs, AddMonoidHom.mem_ker.mp y.property, map_zero]))⟩
  exact Finite.of_injective i
    (fun _ _ h => Subtype.ext (congrArg (fun y : Nu.G U.π' => y.val) h))

variable [Fintype ν.ker] (hs : Function.Surjective ν)

/-- The pullback of one point is the sum of its geometric fiber.
This is the multiplicity-one convention for a separable isogeny. -/
def pullDiv (π : E →+ E) (hs : Function.Surjective ν) :
    Div π →+ FreeAbelianGroup E₁ :=
  lift (fun x : Fourth π => ∑ i : ν.ker, of ((hs x.val).choose-i.val))

theorem fiber (π : E →+ E) (U : E₁) (h : π (π (π (π (ν U)))) = ν U) :
    pullDiv π hs (pt π (ν U)) = ∑ i : ν.ker, of (U-ν.ker.subtype i) := by
  let a := (hs (ν U)).choose
  let t : ν.ker := ⟨a-U, by
    rw [AddMonoidHom.mem_ker, map_sub, show ν a = ν U from (hs (ν U)).choose_spec, sub_self]⟩
  rw [pt_of h, pullDiv, lift_apply_of]
  refine Fintype.sum_bijective (fun i : ν.ker => i-t) (Equiv.subRight t).bijective _ _ ?_
  intro i
  apply congrArg of
  change a-i.val = U-(i.val-(a-U))
  abel

theorem fiber_of_fourth (hν : ∀ U, ν (π₁ U) = π (ν U)) (U : E₁)
    (hU : π₁ (π₁ (π₁ (π₁ U))) = U) :
    pullDiv π hs (pt π (ν U)) = ∑ i : ν.ker, of (U-ν.ker.subtype i) := by
  apply fiber
  rw [← hν, ← hν, ← hν, ← hν, hU]

/-- Pushforward after pullback multiplies by the degree. -/
theorem push_pull (π : E →+ E) (Z : Div π) :
    push π ν (pullDiv π hs Z) = Fintype.card ν.ker • Z := by
  have he : (push π ν).comp (pullDiv π hs) = Fintype.card ν.ker • AddMonoidHom.id (Div π) := by
    apply lift_ext
    intro x
    rw [AddMonoidHom.comp_apply, pullDiv, lift_apply_of, map_sum]
    have hconst (i : ν.ker) :
        push π ν (of ((hs x.val).choose-i.val)) = of x := by
      rw [push_point, map_sub, (hs x.val).choose_spec, AddMonoidHom.mem_ker.mp i.property,
        sub_zero, pt_of x.property]
    simp only [hconst, Finset.sum_const, Finset.card_univ, AddMonoidHom.smul_apply,
      AddMonoidHom.id_apply]
  exact DFunLike.congr_fun he Z

theorem pull_injective (π : E →+ E) : Function.Injective (pullDiv π hs) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro Z hZ
  have h := push_pull hs π Z
  rw [hZ, map_zero] at h
  apply support_eq_empty.mp
  rw [← support_nsmul (Fintype.card ν.ker) Fintype.card_pos.ne' Z, ← h, support_zero]

theorem support_generated {Z : FreeAbelianGroup E₁}
    (hZ : ∀ U ∈ Z.support, π₁ (π₁ (π₁ (π₁ U))) = U) :
    Z ∈ AddSubgroup.closure {W | ∃ U, π₁ (π₁ (π₁ (π₁ U))) = U ∧ W = of U} := by
  rw [Z.eq_sum_support_coeff_smul_of]
  apply AddSubgroup.sum_mem
  intro U hU
  apply AddSubgroup.zsmul_mem
  apply AddSubgroup.subset_closure
  exact ⟨U,hZ U hU,rfl⟩

end Quotient

section Construction

variable {M A F₁ : Type*} [CommGroup A] [CommGroup M]
  {π₁ : E₁ →+ E₁} {ν : E₁ →+ E} [Fintype ν.ker]
  [Fintype (Nu.G π)] {div₁ : F₁ → FreeAbelianGroup E₁}

/-- External identities on functions along the chosen isogeny. The
input on supports is tested point by point. Pullback on divisors,
including the multiplicities and its injectivity, has already been
constructed from the finite geometric fibers. -/
structure Along (π : E →+ E) (π₁ : E₁ →+ E₁) (ν : E₁ →+ E) [Fintype ν.ker]
    (hs : Function.Surjective ν) (div : F → Div π) (ev : F →* K)
    (div₁ : F₁ → FreeAbelianGroup E₁) (A M : Type*) [CommGroup A] [CommGroup M] where
  support : ∀ g, ∀ U ∈ (div₁ g).support, π₁ (π₁ (π₁ (π₁ U))) = U
  inc : F₁ → A
  tr : ν.ker → A →* A
  compose : ∀ i j a, tr i (tr j a) = tr (i+j) a
  divisor : A → FreeAbelianGroup E₁
  mul : ∀ a b, divisor (a*b) = divisor a + divisor b
  translate : ∀ i g, divisor (tr i (inc g)) = shift₁ ν i (div₁ g)
  pull : F → A
  div_pull : ∀ f, divisor (pull f) = pullDiv π hs (div f)
  invariant : ∀ g a, (∀ i, tr i a = a) →
    divisor a = pullDiv π hs (push π ν (div₁ g)) → ∃ f, pull f = a
  embed : K →* M
  embed_inj : Function.Injective embed
  eval₁ : A →* M
  eval_pull : ∀ f, eval₁ (pull f) = embed (ev f)

variable {hs : Function.Surjective ν}

def Along.cover (H : Along π π₁ ν hs div ev div₁ A M)
    (S : Functions hQ div ev q) (hi : Function.Injective π)
    (hν : ∀ U, ν (π₁ U) = π (ν U)) :
    Cover (S.source hi) π₁ ν of (conjugate π₁) div₁ ν.ker.subtype A M where
  push := push π ν
  point := push_point π ν
  frob := push_fr hi hν
  pullDiv := pullDiv π hs
  injective := pull_injective hs π
  fiber := fiber_of_fourth hs hν
  support := fun g => support_generated (H.support g)
  shift := shift₁ ν
  shiftPoint := shift₁_pt ν
  inc := H.inc
  tr := H.tr
  compose := H.compose
  divisor := H.divisor
  mul := H.mul
  translate := H.translate
  pull := H.pull
  div_pull := H.div_pull
  invariant := H.invariant
  embed := H.embed
  embed_inj := H.embed_inj
  eval₁ := H.eval₁
  eval_pull := H.eval_pull

/-- Weight laws on the concrete free divisor groups. The norm is a
value in K, with its equality to the product in M proved simultaneously. -/
theorem Along.laws {R : Type*} [CommRing R] (H : Along π π₁ ν hs div ev div₁ A M)
    (S : Functions hQ div ev q) (hi : Function.Injective π)
    (hν : ∀ U, ν (π₁ U) = π (ν U))
    (Q₀ : Rˣ) (hq : Q₀.val = (q:R)) (L : K → R)
    (hL : ∀ x y, L (x*y) = L x + L y)
    (h₁ : IsUnit ((q:R)-1)) (hm : IsUnit (Fintype.card (Nu.G π):R)) (h₂ : IsUnit (2:R)) :
    ∃ eval₁ : F₁ → K,
      (∀ g, H.embed (eval₁ g) = ∏ i, H.eval₁ (H.tr i (H.inc g))) ∧
      Nonempty (Laws π π₁ ν Q Q₀ (pt π) of (conjugate π₁) div div₁ ev eval₁ L) :=
  let C := H.cover S hi hν
  ⟨C.normEval, C.norm_value, C.laws hν Q₀ hq L hL h₁ hm h₂⟩

end Construction

end BinaryCircle.Weight.Divisors
