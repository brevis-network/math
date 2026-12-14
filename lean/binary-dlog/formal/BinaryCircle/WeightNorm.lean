import BinaryCircle.Weight
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# The norm formula from descent along the separable isogeny

Let H act by translations in the kernel of ν. For the functions on
the target curve multiply all translates of a function g. Invariance
under H follows by reindexing. The divisor is the pullback of the
pushforward of div g, proved on points and extended by additivity.

The field descent input asserts only that invariant functions with
the specified support come from the base. Evaluation of a descended
function at P takes values in K, although the values on individual
points of the fiber can be in the larger group M.
-/

noncomputable section

namespace BinaryCircle.Weight

variable {E E₁ D D₁ K M F F₁ A H R : Type*} [AddCommGroup E] [AddCommGroup E₁]
  [AddCommGroup D] [AddCommGroup D₁] [CommGroup K] [CommGroup M]
  [CommGroup A] [AddCommGroup H] [Fintype H] [CommRing R]
  {π : E →+ E} {π₁ : E₁ →+ E₁} {ν : E₁ →+ E} {Q : E}
  {pt : E → D} {pt₁ : E₁ → D₁} {conjugate : D₁ → D₁}
  {div : F → D} {div₁ : F₁ → D₁} {eval : F → K} {q m : ℕ}

/-- The ambient multiplicative group A consists of ground-field
functions on E₁ regular and nonvanishing on the chosen fiber. The
operation `eval₁` evaluates at a single lift of P. The subgroup of
translations H is embedded by κ. -/
structure Cover (S : Source π Q pt div eval q m)
    (π₁ : E₁ →+ E₁) (ν : E₁ →+ E) (pt₁ : E₁ → D₁)
    (conjugate : D₁ → D₁) (div₁ : F₁ → D₁) (κ : H →+ E₁)
    (A M : Type*) [CommGroup A] [CommGroup M] where
  push : D₁ →+ D
  point : ∀ U, push (pt₁ U) = pt (ν U)
  frob : ∀ x, push (conjugate x) = S.fr (push x)
  pullDiv : D →+ D₁
  injective : Function.Injective pullDiv
  fiber : ∀ U, π₁ (π₁ (π₁ (π₁ U))) = U → pullDiv (pt (ν U)) = ∑ i, pt₁ (U-κ i)
  support : ∀ g, div₁ g ∈ AddSubgroup.closure
    {Z | ∃ U, π₁ (π₁ (π₁ (π₁ U))) = U ∧ Z = pt₁ U}
  shift : H → D₁ →+ D₁
  shiftPoint : ∀ i U, shift i (pt₁ U) = pt₁ (U-κ i)
  inc : F₁ → A
  tr : H → A →* A
  compose : ∀ i j a, tr i (tr j a) = tr (i+j) a
  divisor : A → D₁
  mul : ∀ a b, divisor (a*b) = divisor a + divisor b
  translate : ∀ i g, divisor (tr i (inc g)) = shift i (div₁ g)
  pull : F → A
  div_pull : ∀ f, divisor (pull f) = pullDiv (div f)
  invariant : ∀ g a, (∀ i, tr i a = a) → divisor a = pullDiv (push (div₁ g)) →
    ∃ f, pull f = a
  embed : K →* M
  embed_inj : Function.Injective embed
  eval₁ : A →* M
  eval_pull : ∀ f, eval₁ (pull f) = embed (eval f)

variable {S : Source π Q pt div eval q m} {κ : H →+ E₁}

namespace Cover

variable (C : Cover S π₁ ν pt₁ conjugate div₁ κ A M)

def orbit (g : F₁) : A := ∏ i, C.tr i (C.inc g)

theorem fixed (g : F₁) (i : H) : C.tr i (C.orbit g) = C.orbit g := by
  rw [orbit, map_prod]
  simp only [C.compose]
  exact Equiv.prod_comp (Equiv.addLeft i) (fun j => C.tr j (C.inc g))

theorem sum_divisor (g : F₁) :
    C.pullDiv (C.push (div₁ g)) = ∑ i, C.shift i (div₁ g) := by
  have aux (Z : D₁) (h : Z ∈ AddSubgroup.closure
      {Z | ∃ U, π₁ (π₁ (π₁ (π₁ U))) = U ∧ Z = pt₁ U}) :
      C.pullDiv (C.push Z) = ∑ i, C.shift i Z := by
    induction h using AddSubgroup.closure_induction with
    | mem Z h =>
      obtain ⟨U,hU,rfl⟩ := h
      simp only [C.point, C.fiber U hU, C.shiftPoint]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]
    | neg x _ hx => simp only [map_neg, hx, Finset.sum_neg_distrib]
  exact aux _ (C.support g)

theorem divisor_orbit (g : F₁) :
    C.divisor (C.orbit g) = C.pullDiv (C.push (div₁ g)) := by
  classical
  rw [orbit, C.sum_divisor]
  have aux (s : Finset H) :
      C.divisor (∏ i ∈ s, C.tr i (C.inc g)) = ∑ i ∈ s, C.shift i (div₁ g) := by
    induction s using Finset.induction_on with
    | empty =>
      have h := C.mul 1 1
      rw [one_mul] at h
      rw [Finset.prod_empty, Finset.sum_empty]
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, C.mul, C.translate, ih]
  exact aux _

/-- The value of the product over the fiber comes from the smaller
field. The divisor of the descended function is forced by injectivity
of pullback. -/
theorem descended (g : F₁) :
    ∃ f : F, div f = C.push (div₁ g) ∧
      C.embed (eval f) = ∏ i, C.eval₁ (C.tr i (C.inc g)) := by
  obtain ⟨f,hf⟩ := C.invariant g (C.orbit g) (C.fixed g) (C.divisor_orbit g)
  refine ⟨f, C.injective ?_, ?_⟩
  · rw [← C.div_pull, hf, C.divisor_orbit]
  · rw [← C.eval_pull, hf, orbit, map_prod]

def normEval (g : F₁) : K := eval (C.descended g).choose

/-- The usual pointwise norm with one factor for each member of the
translation group, evaluated in the larger field. -/
theorem norm_value (g : F₁) :
    C.embed (C.normEval g) = ∏ i, C.eval₁ (C.tr i (C.inc g)) :=
  (C.descended g).choose_spec.2

theorem equal_norm {g g' : F₁}
    (he : ∀ i, C.eval₁ (C.tr i (C.inc g)) = C.eval₁ (C.tr i (C.inc g'))) :
    C.normEval g = C.normEval g' := by
  apply C.embed_inj
  rw [C.norm_value, C.norm_value]
  exact Finset.prod_congr rfl fun i _ => he i

def norm : Norm S ν pt₁ conjugate div₁ C.normEval where
  push := C.push
  point := C.point
  frob := C.frob
  descend := fun g => ⟨(C.descended g).choose, (C.descended g).choose_spec.1, rfl⟩

/-- All laws needed by the true solution, starting from the geometric
projection of divisors and invariant-function descent. -/
theorem laws (hν : ∀ x, ν (π₁ x) = π (ν x))
    (Q₀ : Rˣ) (hq : Q₀.val = (q:R)) (L : K → R)
    (hL : ∀ x y, L (x*y) = L x + L y)
    (h₁ : IsUnit ((q:R)-1)) (hm : IsUnit (m:R)) (h₂ : IsUnit (2:R)) :
    Nonempty (Laws π π₁ ν Q Q₀ pt pt₁ conjugate div div₁ eval C.normEval L) :=
  Weight.laws S C.norm hν Q₀ hq L hL h₁ hm h₂

end Cover
end BinaryCircle.Weight
