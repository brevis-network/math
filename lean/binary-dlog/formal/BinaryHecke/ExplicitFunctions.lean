import BinaryHecke.KummerLaw
import BinaryHecke.ExplicitBridge

/-!
# The explicit degree-two functions on an ordinary binary curve

For each j we evaluate the line x+x(Q) after translation by -Pⱼ₊₁,
normalized to be one at the origin. The product at opposite points
follows algebraically from the secant formulas, including the case
of a point of order two. No divisor identity is needed for this step.
-/

noncomputable section

namespace BinaryHecke.Explicit

variable {E K : Type*} [AddCommGroup E] [Field K]

/-- Symmetry of the horizontal products with the common denominator
cleared on each side. -/
def Cross (x : E → K) : Prop :=
  ∀ U V W, U ≠ 0 → V ≠ 0 → W ≠ 0 → x U + x V ≠ 0 → x V + x W ≠ 0 →
    (x (U+V)+x W) * (x (U-V)+x W) * (x U+x V)^2 =
    (x (V+W)+x U) * (x (V-W)+x U) * (x V+x W)^2

end BinaryHecke.Explicit

namespace BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
    {A C : k}

omit [DecidableEq K] in
private theorem secant_product (x y z w a c : K) (P : Kloosterman.eqn a c x y)
    (Q : Kloosterman.eqn a c z w) (hn : x+z ≠ 0) :
    (((y+w)/(x+z))^2 + (y+w)/(x+z) + x + z + a) *
      (((y+(w+z))/(x+z))^2 + (y+(w+z))/(x+z) + x + z + a) =
      ((x*z+c)/(x+z))^2 := by
  unfold Kloosterman.eqn at P Q
  field_simp
  grind

/-- Multiplication of the abscissae of the sum and difference. -/
theorem product_diff (P Q : Point K A C) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hne : x P+x Q ≠ 0) :
    x (P+Q)*x (P-Q) = ((x P*x Q+algebraMap k K C)/(x P+x Q))^2 := by
  have h := (secant _ _ hp (neg_ne_zero.mpr hq) (by rw [x_neg]; exact hne)).2
  rw [x_neg,y_neg] at h
  rw [sub_eq_add_neg, (secant _ _ hp hq hne).2, h]
  exact secant_product _ _ _ _ _ _ (affine P hp) (affine Q hq) hne

omit [DecidableEq K] [CharP K 2] in
private theorem horizontal (a b x y z c : K) (hn : x+y ≠ 0)
    (hs : a+b=x*y/(x+y)^2) (hp : a*b=((x*y+c)/(x+y))^2) :
    (a+z)*(b+z)*(x+y)^2 = (x*y+c)^2 + z*x*y + z^2*(x+y)^2 := by
  rw [show (a+z)*(b+z) = a*b + z*(a+b) + z^2 by ring, hs, hp]
  field_simp

/-- The ordinary curve from Mathlib satisfies the symmetry used below. -/
theorem cross_identity : Explicit.Cross (x : Point K A C → K) := by
  intro U V W hu hv hw huv hvw
  rw [horizontal _ _ _ _ _ _ huv (sum_diff U V hu hv huv) (product_diff U V hu hv huv),
    horizontal _ _ _ _ _ _ hvw (sum_diff V W hv hw hvw) (product_diff V W hv hw hvw)]
  simp only [CharTwo.add_sq]
  ring

end BinaryHecke.Model

namespace BinaryHecke.Explicit

open Bridge

variable {E K : Type*} [AddCommGroup E] [Field K] [CharP K 2]
    {d q k : ℕ} [NeZero d] (D : Elliptic.Data q d E K)

def point (j : ZMod d) : E := D.P + j.val • D.Q

omit [CharP K 2] [NeZero d] in
theorem point_ne (j : ZMod d) : point D j ≠ 0 := D.orbit_nonzero _

omit [CharP K 2] in
theorem point_step (j : ZMod d) : point D (j+1) = point D j + D.Q := by
  let _ : Fact (1 < d) := ⟨lt_trans (by decide) D.large⟩
  have hj : (j+1).val • D.Q = (j.val+1) • D.Q := by
    rw [nsmul_eq_nsmul_iff_modEq, D.order, ZMod.val_add, ZMod.val_one]
    exact Nat.mod_mod _ _
  rw [point, point, hj, succ_nsmul, add_assoc]

omit [NeZero d] in
theorem orbit_value (hbin : q = 2^k) {t : K} (ht : t^q = t) (j : ZMod d) :
    (D.alpha+t)^(q^j.val) = D.x (point D j) + t := by
  have he (i : ℕ) : t^(q^i) = t := by
    induction i with
    | zero => rw [pow_zero, pow_one]
    | succ i ih => rw [pow_succ, pow_mul, ih, ht]
  have hq : q^j.val = 2^(k*j.val) := by rw [hbin, pow_mul]
  rw [hq, add_pow_char_pow, ← hq, he, Elliptic.Data.alpha, D.orbit_power]
  rfl

omit [NeZero d] in
theorem orbit_nonvanishing (hbin : q = 2^k) {t : K} (ht : t^q = t) (j : ZMod d) :
    D.x (point D j) + t ≠ 0 := by
  rw [← orbit_value D hbin ht]
  exact pow_ne_zero _ (D.alpha_shift_ne ht)

omit [NeZero d] in
theorem denominator (hbin : q = 2^k) (j : ZMod d) :
    D.x (point D j) + D.x D.Q ≠ 0 :=
  orbit_nonvanishing D hbin (by rw [← D.coord _ D.Q_ne, D.fixed]) j

/-- Value of the translated line, normalized at the elliptic origin. -/
def line (U : D.twist) (j : ZMod d) : K :=
  (D.x (U.val - point D (j+1)) + D.x D.Q) / (D.x (point D (j+1)) + D.x D.Q)

omit [NeZero d] in
theorem line_zero (hbin : q = 2^k) (j : ZMod d) : line D 0 j = 1 := by
  rw [line, show (0 : D.twist).val = (0:E) by rfl, zero_sub, D.neg _ (point_ne D _),
    div_self (denominator D hbin _)]

theorem line_pair (hbin : q = 2^k) (H : Cross D.x)
    (U : {x : D.twist // x ≠ 0}) (j : ZMod d) :
    line D U.val j * line D (-U.val) j * ((horizontalUnit D U).val^(q^(j+1).val))^2 =
      (horizontalUnit D U).val^(q^j.val) * (horizontalUnit D U).val^(q^(j+2).val) := by
  have hn : U.val.val ≠ 0 := fun he => U.property (Subtype.ext he)
  have hfix := D.fixed_anti hn U.val.property
  let Z := point D (j+1)
  have hden := denominator D hbin (j+1)
  have ht : D.x U.val.val + D.x Z ≠ 0 := by
    rw [add_comm]
    exact orbit_nonvanishing D hbin hfix _
  have hplus : U.val.val + Z ≠ 0 := by
    intro h
    apply ht
    rw [add_eq_zero_iff_eq_neg.mp h, D.neg _ (point_ne D _), CharTwo.add_self_eq_zero]
  have hcross := H U.val.val Z D.Q hn (point_ne D _) D.Q_ne ht hden
  have hneg : (-U.val).val - Z = -(U.val.val+Z) := by
    change -U.val.val - Z = _
    abel
  have hstep : Z+D.Q = point D (j+2) := by
    rw [show j+2 = j+1+1 by ring, point_step]
  have hprev : Z-D.Q = point D j := by rw [show Z = point D (j+1) by rfl, point_step,
    add_sub_cancel_right]
  rw [hstep, hprev] at hcross
  simp only [horizontalUnit, Units.val_mk0, orbit_value D hbin hfix]
  change (D.x (U.val.val-Z)+D.x D.Q)/(D.x Z+D.x D.Q) *
    ((D.x ((-U.val).val-Z)+D.x D.Q)/(D.x Z+D.x D.Q)) *
    (D.x Z + D.x U.val.val)^2 = _
  rw [hneg, D.neg _ hplus, div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_iff (mul_ne_zero hden hden), mul_comm (D.x (U.val.val-Z)+D.x D.Q),
    add_comm (D.x Z) (D.x U.val.val), hcross, sq (D.x Z + D.x D.Q)]
  ring

theorem line_ne (hbin : q = 2^k) (H : Cross D.x) (U : D.twist) (j : ZMod d) :
    line D U j ≠ 0 := by
  by_cases h : U = 0
  · rw [h, line_zero D hbin]
    exact one_ne_zero
  · let x : {x : D.twist // x ≠ 0} := ⟨U,h⟩
    have hp := line_pair D hbin H x j
    have hn := mul_ne_zero (pow_ne_zero (q^j.val) (horizontalUnit D x).ne_zero)
      (pow_ne_zero (q^(j+2).val) (horizontalUnit D x).ne_zero)
    rw [← hp] at hn
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hn)

def translated (hbin : q = 2^k) (H : Cross D.x) (U : D.twist) (j : ZMod d) : Kˣ :=
  Units.mk0 (line D U j) (line_ne D hbin H U j)

theorem translated_ratio (hbin : q = 2^k) (H : Cross D.x) :
    Ratio q (horizontalUnit D) (translated D hbin H) := by
  intro U j
  apply Units.ext
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  exact line_pair D hbin H U j

theorem translated_start (hbin : q = 2^k) (H : Cross D.x) (j : ZMod d) :
    translated D hbin H 0 j = 1 :=
  Units.ext (line_zero D hbin j)

variable {G Ω : Type*} [Group G] [TopologicalSpace G] [CommGroup Ω]
  [MulDistribMulAction G Ω] {r : ℕ} {π : G →* DihedralGroup d} {z : G}
  {u : (ZMod r)ˣ}

/-- Construct the bridge data without a product assumption. The only
input about the values is the action of residue-field Frobenius on
the specified roots. -/
def evidence (hbin : q = 2^k) (H : Cross D.x) (S : Symbols π z (u^2) Ω)
    (deck : G) (frob : D.twist → G) (δ : G → ZMod r)
    (hδ : Points π z frob δ)
    (embed : Kˣ →* Ω) (μ : ZMod r → Kˣ)
    (hexp : ∀ x y, μ (x+y) = μ x * μ y)
    (hμ : ∀ x, S.ζ x = embed (μ x))
    (hspec : ∀ x j, ((frob x)^d) • S.t j =
      embed ((translated D hbin H x j)^((q^d-1)/r)) * S.t j) :
    ExplicitEvidence π z u q (horizontalUnit D) Ω where
  roots := S
  deck := deck
  frob := frob
  δ := δ
  continuous := hδ.continuous
  degree := hδ.degree
  inertia := hδ.inertia
  unit := hδ.unit
  embed := embed
  μ := μ
  exponential := hexp
  compatible := hμ
  value := translated D hbin H
  ratio := translated_ratio D hbin H
  start := translated_start D hbin H
  spec := hspec

end BinaryHecke.Explicit
