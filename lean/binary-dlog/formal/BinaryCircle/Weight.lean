import BinaryCircle.WeightBasic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# A Frobenius-invariant logarithmic weight on the elliptic curve

We work additively on the divisor group D supported over the fourth
extension. For a divisor Z take the sum of its four Frobenius translates,
subtract the same degree at O and multiply by the group order m over
the ground field. The resulting divisor is rational with trivial class.
Evaluating a representative at the Lang point and dividing the logarithm
by 4m gives the initial weight.

Translation by -Q acts on this initial weight by multiplication by q
plus a constant times the degree. The final correction removes this
term without altering principal evaluations. All arguments allow a
composite coefficient ring.
-/

noncomputable section

namespace BinaryCircle.Weight

variable {E E₁ D D₁ K R F F₁ : Type*} [AddCommGroup E] [AddCommGroup E₁]
    [AddCommGroup D] [AddCommGroup D₁] [CommGroup K] [CommRing R]

/-- The geometric input. The point map is extended by zero off the
fourth extension. The maps on divisors are arithmetic Frobenius and
translation of the support by -Q. The function class F consists of
ground-field functions whose divisors have the specified support.

The last two assertions concern field values at P. Functions with
the same divisor have a ground-field quotient, and the value of
f(W+Q) at P is the q-th power of f(P). -/
structure Source (π : E →+ E) (Q : E) (pt : E → D) (div : F → D) (eval : F → K)
    (q m : ℕ) where
  degree : D →+ ℤ
  cls : D →+ E
  fr : D →+ D
  shift : D →+ D
  degree_zero : degree (pt 0) = 1
  fourth : ∀ x, fr (fr (fr (fr x))) = x
  fr_degree : ∀ x, degree (fr x) = degree x
  fr_class : ∀ x, cls (fr x) = π (cls x)
  fr_point : ∀ U, fr (pt U) = pt (π U)
  shift_degree : ∀ x, degree (shift x) = degree x
  shift_point : ∀ U, shift (pt U) = pt (U-Q)
  commute : ∀ x, shift (fr x) = fr (shift x)
  kill : ∀ U, π U = U → m • U = 0
  principal : ∀ x, fr x = x → degree x = 0 → cls x = 0 → ∃ f, div f = x
  rational : ∀ f, fr (div f) = div f
  deg_principal : ∀ f, degree (div f) = 0
  one : ∃ f, div f = 0 ∧ eval f = 1
  mul : ∀ f g, ∃ h, div h = div f + div g ∧ eval h = eval f * eval g
  constant : ∀ f g, div f = div g → (eval f / eval g)^q = eval f / eval g
  translate : ∀ f, ∃ g, div g = shift (div f) ∧ eval g = (eval f)^q

namespace Source

variable {π : E →+ E} {Q : E} {pt : E → D} {div : F → D} {eval : F → K}
  {q m : ℕ} (S : Source π Q pt div eval q m)

def trace (x : D) : D := x + S.fr x + S.fr (S.fr x) + S.fr (S.fr (S.fr x))

def centered (x : D) : D := S.trace x - S.degree x • (4 • pt 0)

def auxiliary (x : D) : D := m • S.centered x

theorem trace_fr (x : D) : S.trace (S.fr x) = S.trace x := by
  rw [trace, trace, S.fourth]
  abel

theorem fixed (x : D) : S.fr (S.centered x) = S.centered x := by
  have h : S.fr (S.trace x) = S.trace x := by
    simp only [trace, map_add, S.fourth]
    abel
  rw [centered, map_sub, h, map_zsmul, map_nsmul, S.fr_point, map_zero]

theorem degree_centered (x : D) : S.degree (S.centered x) = 0 := by
  simp only [centered, trace, map_sub, map_add, S.fr_degree, map_zsmul, map_nsmul,
    S.degree_zero, nsmul_eq_mul, zsmul_eq_mul, Int.cast_id]
  ring

/-- Rationality of the class suffices to kill it with m. -/
theorem representative (x : D) : ∃ f, div f = S.auxiliary x := by
  apply S.principal
  · rw [auxiliary, map_nsmul, S.fixed]
  · rw [auxiliary, map_nsmul, S.degree_centered, smul_zero]
  · rw [auxiliary, map_nsmul]
    exact S.kill _ (by rw [← S.fr_class, S.fixed])

theorem auxiliary_add (x y : D) : S.auxiliary (x+y) = S.auxiliary x + S.auxiliary y := by
  simp only [auxiliary, centered, trace, map_add, add_smul, smul_sub, smul_add]
  abel

theorem auxiliary_fr (x : D) : S.auxiliary (S.fr x) = S.auxiliary x := by
  rw [auxiliary, centered, S.trace_fr, S.fr_degree]
  rfl

theorem auxiliary_principal (f : F) :
    S.auxiliary (div f) = (m*4) • div f := by
  simp only [auxiliary, centered, trace, S.rational, S.deg_principal, zero_smul,
    sub_zero, mul_smul]
  rw [show (4:ℕ) = 2+2 by decide, add_smul, two_nsmul]
  rw [add_assoc (div f + div f)]

include S in
theorem power (f : F) (n : ℕ) : ∃ g, div g = n • div f ∧ eval g = (eval f)^n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact S.one
  | succ n ih =>
    obtain ⟨g,hg,he⟩ := ih
    obtain ⟨t,ht,ht'⟩ := S.mul g f
    exact ⟨t, by rw [ht, hg, succ_nsmul], by rw [ht', he, pow_succ]⟩

variable {Q₀ : Rˣ} {L : K → R}

theorem log_power (hL : ∀ x y, L (x*y) = L x + L y) (x : K) (n : ℕ) :
    L (x^n) = (n:R) * L x := by
  induction n with
  | zero =>
    have he := hL 1 1
    rw [one_mul] at he
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  | succ n ih => rw [pow_succ, hL, ih, Nat.cast_succ, add_mul, one_mul]

/-- A ground-field unit has zero projected logarithm. -/
theorem log_zero (hL : ∀ x y, L (x*y) = L x + L y) (h₁ : IsUnit ((q:R)-1))
    {x : K} (hx : x^q = x) : L x = 0 := by
  have he := log_power hL x q
  rw [hx] at he
  apply h₁.mul_left_cancel
  rw [sub_mul, one_mul, ← he, sub_self, mul_zero]

include S in
theorem log_eq (hL : ∀ x y, L (x*y) = L x + L y) (h₁ : IsUnit ((q:R)-1))
    {f g : F} (hf : div f = div g) : L (eval f) = L (eval g) := by
  have he := log_zero hL h₁ (S.constant f g hf)
  rw [← div_mul_cancel (eval f) (eval g), hL, he, zero_add]

/-- The initial weight is additive on all divisors. -/
theorem initial (L : K → R) (hL : ∀ x y, L (x*y) = L x + L y)
    (h₁ : IsUnit ((q:R)-1)) (hm : IsUnit ((m*4:ℕ):R)) :
    ∃ W : D →+ R, (∀ x, W (S.fr x) = W x) ∧ ∀ f, W (div f) = L (eval f) := by
  choose rep hrep using S.representative
  let b : D → R := fun x => (hm.unit⁻¹).val * L (eval (rep x))
  have hb (x : D) : ((m*4:ℕ):R) * b x = L (eval (rep x)) :=
    Units.mul_inv_cancel_left hm.unit _
  have ha (x y : D) : b (x+y) = b x + b y := by
    obtain ⟨f,hf,he⟩ := S.mul (rep x) (rep y)
    apply hm.mul_left_cancel
    rw [hb, mul_add, hb, hb, ← hL, ← he]
    exact S.log_eq hL h₁ (by rw [hrep, hf, hrep, hrep, S.auxiliary_add])
  let W : D →+ R :=
    { toFun := b
      map_add' := ha
      map_zero' := by
        have h := ha 0 0
        rw [zero_add] at h
        exact add_left_cancel (h.symm.trans (add_zero _).symm) }
  refine ⟨W, fun x => ?_, fun f => ?_⟩
  · change b (S.fr x) = b x
    apply hm.mul_left_cancel
    rw [hb, hb]
    exact S.log_eq hL h₁ (by rw [hrep, hrep, S.auxiliary_fr])
  · obtain ⟨g,hg,he⟩ := S.power f (m*4)
    change b (div f) = _
    apply hm.mul_left_cancel
    rw [hb, ← log_power hL, ← he]
    exact S.log_eq hL h₁ (by rw [hrep, S.auxiliary_principal, hg])

theorem auxiliary_weight (W : D →+ R) (hfr : ∀ x, W (S.fr x) = W x) (x : D) :
    W (S.auxiliary x) = ((m*4:ℕ):R) * (W x - (S.degree x:R) * W (pt 0)) := by
  simp only [auxiliary, centered, trace, map_nsmul, map_sub, map_add, hfr, map_zsmul,
    nsmul_eq_mul, zsmul_eq_mul, Nat.cast_mul]
  ring

/-- It suffices to correct the translation identity at the origin.
All principal divisors already have the right scaling law. -/
theorem translation (W : D →+ R) (hfr : ∀ x, W (S.fr x) = W x)
    (heval : ∀ f, W (div f) = L (eval f)) (hL : ∀ x y, L (x*y) = L x + L y)
    (hq : Q₀.val = (q:R)) (hm : IsUnit ((m*4:ℕ):R))
    (hO : W (S.shift (pt 0)) = Q₀.val * W (pt 0)) (x : D) :
    W (S.shift x) = Q₀.val * W x := by
  obtain ⟨f,hf⟩ := S.representative x
  obtain ⟨g,hg,he⟩ := S.translate f
  have ht : W (S.shift (S.auxiliary x)) = Q₀.val * W (S.auxiliary x) := by
    rw [← hf, ← hg, heval, heval, he, log_power hL, hq]
  have hs : ∀ y, (W.comp S.shift) (S.fr y) = (W.comp S.shift) y := by
    intro y
    rw [AddMonoidHom.comp_apply, S.commute, hfr, AddMonoidHom.comp_apply]
  have ha := S.auxiliary_weight (W.comp S.shift) hs x
  simp only [AddMonoidHom.comp_apply, hO] at ha
  rw [ha, S.auxiliary_weight W hfr] at ht
  apply hm.mul_left_cancel
  linear_combination ht

/-- A single correction proportional to degree makes the logarithmic
weight equivariant on every divisor. -/
theorem exists_weight (Q₀ : Rˣ) (hq : Q₀.val = (q:R))
    (L : K → R) (hL : ∀ x y, L (x*y) = L x + L y)
    (h₁ : IsUnit ((q:R)-1)) (hm : IsUnit ((m*4:ℕ):R)) :
    ∃ W : D →+ R, (∀ x, W (S.fr x) = W x) ∧
      (∀ x, W (S.shift x) = Q₀.val * W x) ∧
      ∀ f, W (div f) = L (eval f) := by
  obtain ⟨W₀,hf,he⟩ := S.initial L hL h₁ hm
  let a := (h₁.unit⁻¹).val * (W₀ (S.shift (pt 0)) - Q₀.val * W₀ (pt 0))
  have ha : (Q₀.val - 1)*a = W₀ (S.shift (pt 0)) - Q₀.val * W₀ (pt 0) := by
    rw [hq]
    dsimp only [a]
    rw [hq]
    exact Units.mul_inv_cancel_left h₁.unit _
  let W : D →+ R :=
    { toFun := fun x => W₀ x + (S.degree x:R) * a
      map_zero' := by simp
      map_add' := fun x y => by simp only [map_add, Int.cast_add]; ring }
  have hw (x : D) : W x = W₀ x + (S.degree x:R) * a := rfl
  have hfr (x : D) : W (S.fr x) = W x := by rw [hw, S.fr_degree, hf, hw]
  have hev (f : F) : W (div f) = L (eval f) := by
    rw [hw, he, S.deg_principal, Int.cast_zero, zero_mul, add_zero]
  have hO : W (S.shift (pt 0)) = Q₀.val * W (pt 0) := by
    rw [hw, S.shift_degree, hw, S.degree_zero, Int.cast_one, one_mul]
    linear_combination -ha
  exact ⟨W,hfr,S.translation W hfr hev hL hq hm hO,hev⟩

theorem shifted_points {W : D →+ R}
    (hs : ∀ x, W (S.shift x) = Q₀.val * W x) (U : E) (j : ℕ) :
    W (pt (U+j • Q)) = (Q₀⁻¹).val^j * W (pt U) := by
  induction j with
  | zero => rw [zero_smul, add_zero, pow_zero, one_mul]
  | succ j ih =>
    have he := hs (pt (U+j • Q+Q))
    rw [S.shift_point, add_sub_cancel_right, ih] at he
    rw [succ_nsmul, ← add_assoc, pow_succ', mul_assoc, he, Units.inv_mul_cancel_left]

end Source

variable {π : E →+ E} {π₁ : E₁ →+ E₁} {ν : E₁ →+ E} {Q : E}
  {pt : E → D} {pt₁ : E₁ → D₁} {conjugate : D₁ → D₁}
  {div : F → D} {div₁ : F₁ → D₁} {eval : F → K} {normEval : F₁ → K}
  {q m : ℕ}

/-- The group D₁ can contain all geometric divisors. Its map to D is
pushforward followed by restriction to the points rational over the
fourth extension. The functions under consideration already have
their entire support in this set. -/
structure Norm (S : Source π Q pt div eval q m) (ν : E₁ →+ E) (pt₁ : E₁ → D₁)
    (conjugate : D₁ → D₁) (div₁ : F₁ → D₁) (normEval : F₁ → K) where
  push : D₁ →+ D
  point : ∀ U, push (pt₁ U) = pt (ν U)
  frob : ∀ x, push (conjugate x) = S.fr (push x)
  descend : ∀ g, ∃ f, div f = push (div₁ g) ∧ eval f = normEval g

/-- The weights on both curves, including the norm-evaluation formula.
The only input about the isogeny on points is commutation with
Frobenius. The action on divisors and functions is recorded in Norm. -/
theorem laws (S : Source π Q pt div eval q m)
    (N : Norm S ν pt₁ conjugate div₁ normEval)
    (hν : ∀ x, ν (π₁ x) = π (ν x))
    (Q₀ : Rˣ) (hq : Q₀.val = (q:R)) (L : K → R)
    (hL : ∀ x y, L (x*y) = L x + L y)
    (h₁ : IsUnit ((q:R)-1)) (hm : IsUnit (m:R)) (h₂ : IsUnit (2:R)) :
    Nonempty (Laws π π₁ ν Q Q₀ pt pt₁ conjugate div div₁ eval normEval L) := by
  have h₄ : IsUnit ((m*4:ℕ):R) := by
    rw [show (4:ℕ) = 2*2 by decide, Nat.cast_mul, Nat.cast_mul, Nat.cast_two]
    exact hm.mul (h₂.mul h₂)
  obtain ⟨W,hf,hs,hev⟩ := S.exists_weight Q₀ hq L hL h₁ h₄
  have hπ (U : E) : W (pt (π U)) = W (pt U) := by rw [← S.fr_point, hf]
  refine ⟨⟨W, W.comp N.push, fun U => congrArg W (N.point U), hπ, ?_, ?_, ?_, ?_,
    hev, ?_⟩⟩
  · intro U
    simpa only [one_smul, pow_one] using S.shifted_points hs U 1
  · intro U
    rw [AddMonoidHom.comp_apply, N.point, hν, hπ, AddMonoidHom.comp_apply, N.point]
  · intro U V j hj
    rw [AddMonoidHom.comp_apply, N.point, map_add, hj, S.shifted_points hs,
      AddMonoidHom.comp_apply, N.point]
  · intro x
    rw [AddMonoidHom.comp_apply, N.frob, hf, AddMonoidHom.comp_apply]
  · intro g
    obtain ⟨f,hd,he⟩ := N.descend g
    rw [AddMonoidHom.comp_apply, ← hd, hev, he]

end BinaryCircle.Weight
