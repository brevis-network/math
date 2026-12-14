import BinaryCircle.CoverSupport

/-!
# Quadratic functions from geometric divisor representatives

The ambient geometric function group can be larger than the group
used in descent along the isogeny. A function over the quadratic
extension carries its divisor as data. Both the coefficient conjugate
and the norm are constructed here. Only a Frobenius-fixed function
with support over the fourth extension needs to have a representative
in the ground-field group.
-/

noncomputable section

namespace BinaryCircle.Weight

open FreeAbelianGroup

variable {E E₁ Z K M F F₁ A H J : Type*}
  [AddCommGroup E] [AddCommGroup E₁] [AddCommGroup Z]
  [CommGroup K] [CommGroup M] [CommGroup A] [AddCommGroup H] [Fintype H]
  {π : E →+ E} {π₁ : E₁ →+ E₁} {ν : E₁ →+ E} {Q : E}
  {pt : E → Z} {div : F → Z} {div₁ : F₁ → FreeAbelianGroup E₁}
  {eval : F → K} {q m : ℕ}
  {κ : H →+ E₁} {S : Source π Q pt div eval q m}

/-- The geometric relation includes degree zero and the finite point
ideal identity. Values away from the stated support are immaterial. -/
structure GeometricFunctions
    (C : Cover S π₁ ν of (Divisors.conjugate π₁) div₁ κ A M)
    (J : Type*) [CommGroup J] where
  rep : J → FreeAbelianGroup E₁ → Prop
  unique : ∀ {f W Z}, rep f W → rep f Z → W = Z
  mul : ∀ {f g W Z}, rep f W → rep g Z → rep (f*g) (W+Z)
  bar : J →* J
  rotate : ∀ {f W}, rep f W → rep (bar f) (Divisors.conjugate π₁ W)
  value : J → H → M
  value_mul : ∀ {f g W Z}, rep f W → rep g Z →
    (∀ U ∈ W.support, π₁ (π₁ (π₁ (π₁ U))) = U) →
    (∀ U ∈ Z.support, π₁ (π₁ (π₁ (π₁ U))) = U) →
    ∀ i, value (f*g) i = value f i * value g i
  ground : ∀ {f W}, rep f W → bar f = f →
    (∀ U ∈ W.support, π₁ (π₁ (π₁ (π₁ U))) = U) →
    ∃ g, div₁ g = W ∧ ∀ i, C.eval₁ (C.tr i (C.inc g)) = value f i

namespace GeometricFunctions

variable [CommGroup J] {C : Cover S π₁ ν of (Divisors.conjugate π₁) div₁ κ A M}
  (G : GeometricFunctions C J)

/-- A function over the quadratic field, with the support condition
needed to evaluate every element of the lift orbit. -/
structure Quad where
  fn : J
  divisor : FreeAbelianGroup E₁
  represents : G.rep fn divisor
  fixed : G.bar (G.bar fn) = fn
  fourth : divisor ∈ fourthDiv π₁ of

def conjugate (f : G.Quad) : G.Quad where
  fn := G.bar f.fn
  divisor := Divisors.conjugate π₁ f.divisor
  represents := G.rotate f.represents
  fixed := congrArg G.bar f.fixed
  fourth := fourthDiv.stable (pt₁ := of) (π₁ := π₁)
    (Divisors.conjugate π₁) (fun _ => map_of_apply _) f.fourth

theorem conjugate_twice (f : G.Quad) :
    Divisors.conjugate π₁ (Divisors.conjugate π₁ f.divisor) = f.divisor := by
  have hr := G.rotate (G.rotate f.represents)
  rw [f.fixed] at hr
  exact G.unique hr f.represents

theorem norm_exists (f : G.Quad) :
    ∃ g, div₁ g = f.divisor + (G.conjugate f).divisor ∧
      ∀ i, C.eval₁ (C.tr i (C.inc g)) = G.value f.fn i * G.value (G.conjugate f).fn i := by
  have hbar : G.bar (f.fn * (G.conjugate f).fn) = f.fn * (G.conjugate f).fn := by
    change G.bar (f.fn * G.bar f.fn) = f.fn * G.bar f.fn
    rw [map_mul,f.fixed,mul_comm]
  obtain ⟨g,hg,he⟩ := G.ground (G.mul f.represents (G.conjugate f).represents) hbar
    (fourthDiv.support_norm f.fourth)
  refine ⟨g,hg,fun i => (he i).trans ?_⟩
  exact G.value_mul f.represents (G.conjugate f).represents
    (fourthDiv.support f.fourth) (fourthDiv.support (G.conjugate f).fourth) i

def quadratic : QuadraticFunctions C G.Quad where
  divisor := Quad.divisor
  bar := G.conjugate
  norm f := (G.norm_exists f).choose
  value f := G.value f.fn
  div_bar _ := rfl
  div_norm f := (G.norm_exists f).choose_spec.1
  eval_norm f := (G.norm_exists f).choose_spec.2

end GeometricFunctions

end BinaryCircle.Weight
