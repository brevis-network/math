import BinaryCircle.WeightEvaluate
import BinaryCircle.Quadratic

/-!
# The function field realization of quadratic descent

Here the geometric function group is the entire unit group of
the Weierstrass function field. The relation with a divisor records
degree zero and equality with the product of its finite point ideals.
The value map at every lift is computed by the residue of a fraction.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine FreeAbelianGroup

variable {k : Type*} [Field k] [DecidableEq k] {W : Affine k}
  {π₁ : W.Point →+ W.Point}

/-- Divisor of a nonzero function, including its order at infinity. -/
def Rep (f : W.FunctionFieldˣ) (Z : FreeAbelianGroup W.Point) : Prop :=
  Represents id Z f ∧ deg₁ W.Point Z = 0

omit [DecidableEq k] in
theorem Rep.mul {f g : W.FunctionFieldˣ} {X Y : FreeAbelianGroup W.Point}
    (hf : Rep f X) (hg : Rep g Y) : Rep (f*g) (X+Y) :=
  ⟨hf.1.mul hg.1, by rw [map_add,hf.2,hg.2,add_zero]⟩

omit [DecidableEq k] in
theorem Rep.inv {f : W.FunctionFieldˣ} {Z : FreeAbelianGroup W.Point}
    (hf : Rep f Z) : Rep f⁻¹ (-Z) :=
  ⟨hf.1.inv, by rw [map_neg,hf.2,neg_zero]⟩

omit [DecidableEq k] in
theorem Rep.one : Rep (1 : W.FunctionFieldˣ) 0 :=
  ⟨Represents.one _,map_zero _⟩

theorem Rep.unique {f : W.FunctionFieldˣ} {X Y : FreeAbelianGroup W.Point}
    (hx : Rep f X) (hy : Rep f Y) : X = Y :=
  Represents.unique Function.injective_id hx.1 hy.1 hx.2 hy.2

variable (σ : k ≃+* k) (hW : W.map σ.toRingHom = W)
  (hπ : ∀ x y (h : W.Nonsingular x y), ∃ h' : W.Nonsingular (σ x) (σ y),
    π₁ (.some x y h) = .some _ _ h')

include hπ in
theorem Rep.rotate {f : W.FunctionFieldˣ} {Z : FreeAbelianGroup W.Point}
    (hf : Rep f Z) : Rep (action σ hW f) (conjugate π₁ Z) :=
  ⟨action_rep σ hW hπ hf.1,by rw [conjugate_degree,hf.2]⟩

/-- Ground-field functions needed in the norm formula. -/
def Ground (π₁ : W.Point →+ W.Point) (act : W.FunctionFieldˣ →* W.FunctionFieldˣ) :=
  {u : W.FunctionFieldˣ × FreeAbelianGroup W.Point //
    Rep u.1 u.2 ∧ act u.1 = u.1 ∧ ∀ x ∈ u.2.support, π₁ (π₁ (π₁ (π₁ x))) = x}

namespace Ground
variable {act : W.FunctionFieldˣ →* W.FunctionFieldˣ} (g : Ground π₁ act)

def fn : W.FunctionFieldˣ := g.val.1
def divisor : FreeAbelianGroup W.Point := g.val.2

theorem represents : Rep g.fn g.divisor := g.property.1
theorem fixed : act g.fn = g.fn := g.property.2.1
theorem support : ∀ x ∈ g.divisor.support, π₁ (π₁ (π₁ (π₁ x))) = x := g.property.2.2
theorem degree_zero : deg₁ W.Point g.divisor = 0 := g.represents.2
theorem class_zero : cls₁ W.Point g.divisor = 0 :=
  (principal_target g.divisor).mp ⟨g.fn,g.represents.1⟩

include hπ in
theorem rational (g : Ground π₁ (action σ hW)) : conjugate π₁ g.divisor = g.divisor := by
  have h := g.represents.rotate σ hW hπ
  rw [g.fixed] at h
  exact h.unique g.represents

end Ground

variable {E D K F F₁ A H : Type*} [AddCommGroup E] [AddCommGroup D]
  [CommGroup K] [CommGroup A] [AddCommGroup H] [Fintype H]
  {π : E →+ E} {ν : W.Point →+ E} {Q : E} {pt : E → D} {div : F → D}
  {eval : F → K} {q m : ℕ} {S : Source π Q pt div eval q m} {κ : H →+ W.Point}
  {div₁ : F₁ → FreeAbelianGroup W.Point}
  (Y : H → W.Point) (hy : ∀ i, π₁ (π₁ (π₁ (π₁ (Y i)))) ≠ Y i)

/-- A version for any chosen implementation of ground-field functions. -/
def geometricOfGround (C : Cover S π₁ ν of (conjugate π₁) div₁ κ A kˣ)
    (ground : ∀ g : Ground π₁ (action σ hW), ∃ t, div₁ t = g.divisor ∧
      ∀ i, C.eval₁ (C.tr i (C.inc t)) = At.value (ev (Y i) (ne_zero_of_away (hy i))) g.fn)
    (hπ : ∀ x y (h : W.Nonsingular x y), ∃ h' : W.Nonsingular (σ x) (σ y),
      π₁ (.some x y h) = .some _ _ h') :
    GeometricFunctions C W.FunctionFieldˣ where
  rep := Rep
  unique := Rep.unique
  mul := Rep.mul
  bar := action σ hW
  rotate := Rep.rotate σ hW hπ
  value f i := At.value (ev (Y i) (ne_zero_of_away (hy i))) f
  value_mul hf hg hs ht i :=
    At.value_mul (hf.1.off_fourth (hy i) hs) (hg.1.off_fourth (hy i) ht)
  ground := fun {f Z} hf hfixed hs => ground ⟨(f,Z),hf,hfixed,hs⟩

/-- For the canonical type Ground the only compatibility to check
identifies evaluation after translation with evaluation at the lift. -/
def geometric (C : Cover S π₁ ν of (conjugate π₁)
    (Ground.divisor (π₁ := π₁) (act := action σ hW)) κ A kˣ)
    (he : ∀ g i, C.eval₁ (C.tr i (C.inc g)) =
      At.value (ev (Y i) (ne_zero_of_away (hy i))) g.fn)
    (hπ : ∀ x y (h : W.Nonsingular x y), ∃ h' : W.Nonsingular (σ x) (σ y),
      π₁ (.some x y h) = .some _ _ h') :
    GeometricFunctions C W.FunctionFieldˣ :=
  geometricOfGround σ hW Y hy C (fun g => ⟨g,rfl,he g⟩) hπ

end BinaryCircle.Weight.Divisors.Weierstrass
