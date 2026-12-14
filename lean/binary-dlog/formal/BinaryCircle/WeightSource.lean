import BinaryCircle.WeightEvaluate
import BinaryHecke.Avoid

/-!
# Actual rational functions at a Lang point

Use the subgroup consisting of coefficient-fixed fractions with a
degree-zero divisor supported over the fourth extension. The residue
at P is a unit and is defined over the field of P. In particular
the only remaining input to the source construction is translation
of rational functions by the fixed point Q.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine FreeAbelianGroup

variable {k J : Type*} [Field k] [DecidableEq k] [Field J] {W : Affine k}
  {π : W.Point →+ W.Point} {act : W.FunctionFieldˣ →* W.FunctionFieldˣ}
  {q d : ℕ} {P Q : W.Point}

def rational (π : W.Point →+ W.Point) (act : W.FunctionFieldˣ →* W.FunctionFieldˣ) :
    Subgroup (W.FunctionFieldˣ × Multiplicative (Div π)) where
  carrier := {u | Represents Subtype.val u.2.toAdd u.1 ∧ degree π u.2.toAdd = 0 ∧ act u.1 = u.1}
  one_mem' := ⟨Represents.one _, map_zero _, map_one _⟩
  mul_mem' := fun {u v} hu hv => ⟨hu.1.mul hv.1,
    (map_add _ _ _).trans (by rw [hu.2.1,hv.2.1,add_zero]),
    (map_mul _ _ _).trans (by rw [hu.2.2,hv.2.2]; rfl)⟩
  inv_mem' := fun {u} hu => ⟨hu.1.inv,
    (map_neg _ _).trans (by rw [hu.2.1,neg_zero]),
    (map_inv _ _).trans (by rw [hu.2.2]; rfl)⟩

namespace rational

def fn (f : rational π act) := f.val.1
def divisor (f : rational π act) := f.val.2.toAdd

theorem rep (f : rational π act) : Represents Subtype.val (divisor f) (fn f) := f.property.1
theorem degree_zero (f : rational π act) : degree π (divisor f) = 0 := f.property.2.1
theorem fixed (f : rational π act) : act (fn f) = fn f := f.property.2.2

variable (hP : π (π (π (π P))) ≠ P)

def raw (hP : π (π (π (π P))) ≠ P) : rational π act →* kˣ where
  toFun f := At.value (ev P (ne_zero_of_away hP)) (fn f)
  map_one' := At.value_one _
  map_mul' f g := At.value_mul ((rep f).off_source hP) ((rep g).off_source hP)

theorem at_raw (f : rational π act) : At (ev P (ne_zero_of_away hP)) (fn f) (raw hP f) :=
  At.at_value ((rep f).off_source hP)

variable (σ : k ≃+* k) (hW : W.map σ.toRingHom = W)
  (hσ : ∀ x : k, σ x = x^q)
  (hπ : ∀ x y (h : W.Nonsingular x y), ∃ h' : W.Nonsingular (σ x) (σ y),
    π (.some x y h) = .some _ _ h')

include hπ in
theorem fixed_divisor (f : rational π (action σ hW)) : fr π (divisor f) = divisor f := by
  have h := rotate_rep (action σ hW) (idealAction σ hW)
    (action_generator σ hW) (action_point σ hW hπ) (rep f)
  rw [fixed f] at h
  exact Represents.unique Subtype.val_injective h (rep f)
    ((fr_degree π _).trans (degree_zero f)) (degree_zero f)

include hσ hπ in
theorem principal [IsAlgClosed k] (hq : 1 < q) (Z : Div π) (hr : fr π Z = Z)
    (hd : degree π Z = 0) (hc : cls π Z = 0) :
    ∃ f : rational π (action σ hW), divisor f = Z := by
  obtain ⟨f,hf,he⟩ := principal_frobenius σ hW hσ hπ hq Z hr hc
  exact ⟨⟨(f,Multiplicative.ofAdd Z),hf,hd,he⟩,rfl⟩

include hσ in
theorem raw_constant (f : rational π (action σ hW)) (hf : divisor f = 0) :
    raw hP f ^ q = raw hP f := by
  have hr := rep f
  rw [hf, Represents, map_zero] at hr
  obtain ⟨c,hc⟩ := (principal_one_iff _).mp hr
  have he : raw hP f = c := by
    apply (at_raw hP f).unique
    rw [← hc]
    exact ev_constant _ _
  rw [he]
  apply scalar_injective W
  rw [← action_pow σ hW hσ, hc, fixed f]

include hπ hσ in
theorem step {U : W.Point} {c : kˣ} (hU : U ≠ 0) (hU' : π U ≠ 0)
    (f : rational π (action σ hW)) (he : At (ev U hU) (fn f) c) :
    At (ev (π U) hU') (fn f) (c^q) := by
  have hh := ev_fraction_action σ hW hπ hU hU' he
  rw [fixed f, show Units.map σ.toRingHom c = c^q from Units.ext (hσ c.val)] at hh
  exact hh

variable (hi : Function.Injective π)

include hi in
theorem iter_ne (h : P ≠ 0) (i : ℕ) : (⇑π)^[i] P ≠ 0 := by
  induction i with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun he => ih (hi (he.trans (map_zero π).symm))

include hi hπ hσ in
theorem raw_power (f : rational π (action σ hW)) (i : ℕ) :
    At (ev ((⇑π)^[i] P) (iter_ne hi (ne_zero_of_away hP) i)) (fn f)
      (raw hP f ^ (q^i)) := by
  induction i with
  | zero => simpa using at_raw hP f
  | succ n ih =>
    rw [pow_succ, pow_mul]
    have hn := iter_ne hi (ne_zero_of_away hP) (n+1)
    rw [Function.iterate_succ_apply'] at hn
    simpa only [Function.iterate_succ_apply'] using step σ hW hσ hπ _ hn _ ih

include hi hπ hσ in
theorem raw_fixed (hd : (⇑π)^[d] P = P) (f : rational π (action σ hW)) :
    raw hP f ^ (q^d) = raw hP f := by
  have h := raw_power hP σ hW hσ hπ hi f d
  simp only [hd] at h
  exact h.unique (at_raw hP f)


variable (e : J →+* k)

def emb := Units.map e.toMonoidHom

omit [DecidableEq k] in
theorem emb_injective : Function.Injective (emb e) :=
  fun _ _ h => Units.ext (e.injective (congrArg Units.val h))

variable [Fintype J]

include hi hπ hσ in
theorem input (hd : (⇑π)^[d] P = P) (hJ : Fintype.card J = q^d) :
    ∃ V : rational π (action σ hW) →* Jˣ, ∀ f, emb e (V f) = raw hP f := by
  have he (f : rational π (action σ hW)) : ∃ c, emb e c = raw hP f := by
    obtain ⟨c,hc⟩ := BinaryHecke.Kloosterman.preimage e hJ (show (raw hP f).val^(q^d) =
      (raw hP f).val by rw [← Units.val_pow_eq_pow_val,raw_fixed hP σ hW hσ hπ hi hd])
    have hn : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact (raw hP f).ne_zero hc.symm
    exact ⟨Units.mk0 c hn,Units.ext hc⟩
  choose V hV using he
  refine ⟨⟨⟨V, emb_injective e ?_⟩, fun f g => emb_injective e ?_⟩,hV⟩
  · rw [hV,map_one,map_one]
  · change emb e (V (f*g)) = emb e (V f * V g)
    rw [hV,map_mul,map_mul,hV,hV]

/-- Translation is needed only at the single pair P and πP.
Its statement is independent of the residue logarithm. -/
def Translate (hQ : π Q = Q) (hP : π (π (π (π P))) ≠ P)
    (hP' : π P ≠ 0) (act : W.FunctionFieldˣ →* W.FunctionFieldˣ) : Prop :=
  ∀ f : rational π act, ∃ g : rational π act,
    divisor g = shift hQ (divisor f) ∧
      ∀ c, At (ev (π P) hP') (fn f) c → At (ev P (ne_zero_of_away hP)) (fn g) c

omit [Fintype J] in
include hπ hσ in
theorem functions [IsAlgClosed k] (hq : 1 < q) (hQ : π Q = Q) (hP' : π P ≠ 0)
    (V : rational π (action σ hW) →* Jˣ) (hV : ∀ f, emb e (V f) = raw hP f)
    (ht : Translate hQ hP hP' (action σ hW)) :
    Functions hQ divisor V q where
  principal := principal σ hW hσ hπ hq
  rational := fixed_divisor σ hW hπ
  deg_principal := degree_zero
  mul _ _ := rfl
  constant f hf := emb_injective e (by rw [map_pow,hV,raw_constant hP σ hW hσ f hf])
  pull f := by
    obtain ⟨g,he,hg⟩ := ht f
    refine ⟨g,he,emb_injective e ?_⟩
    rw [map_pow,hV,hV]
    exact (at_raw hP g).unique
      (hg _ (step σ hW hσ hπ _ hP' f (at_raw hP f)))

end rational

end BinaryCircle.Weight.Divisors.Weierstrass
