import BinaryCircle.WeightVertical

/-!
# Norm descent on the concrete Weierstrass model

The auxiliary group consists of the translates indexed by the kernel.
At each index keep the divisor and a single value of a ground-field
function. Translation of a family is just a permutation of its indices.

If an invariant family has the prescribed divisor, choose a base
function for its pushforward. The quotient of the two functions at
index zero is a scalar fixed by coefficient Frobenius. Multiplying
the base function by that scalar gives the required descent.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine FreeAbelianGroup

variable {k : Type*} [Field k] {W : Affine k} {q : ℕ}

def evaluated (act : W.FunctionFieldˣ →* W.FunctionFieldˣ) (U : W.Point) (hU : U ≠ 0) :
    Subgroup (Multiplicative (FreeAbelianGroup W.Point) × kˣ) where
  carrier := {u | ∃ f, Rep f u.1.toAdd ∧ act f = f ∧ At (ev U hU) f u.2}
  one_mem' := ⟨1, Rep.one, map_one _, At.one _⟩
  mul_mem' := by
    rintro a b ⟨f,hf,he,hc⟩ ⟨g,hg,he',hd⟩
    exact ⟨_,hf.mul hg,by rw [map_mul,he,he'],hc.mul hd⟩
  inv_mem' := by
    rintro a ⟨f,hf,he,hc⟩
    exact ⟨_,hf.inv,by rw [map_inv,he],hc.inv⟩

namespace evaluated

variable {act : W.FunctionFieldˣ →* W.FunctionFieldˣ} {U : W.Point} {hU : U ≠ 0}

def divisor (a : evaluated act U hU) := a.val.1.toAdd
def value : evaluated act U hU →* kˣ := (MonoidHom.snd _ _).comp (Subgroup.subtype _)

theorem ext {a b : evaluated act U hU} (hd : divisor a = divisor b) (he : value a = value b) :
    a = b := Subtype.ext (Prod.ext (Multiplicative.toAdd.injective hd) he)

theorem divisor_mul (a b : evaluated act U hU) : divisor (a*b) = divisor a + divisor b := rfl

variable (σ : k ≃+* k) (hW : W.map σ.toRingHom = W) (hσ : ∀ c : k, σ c = c^q)

include hσ in
theorem ratio (a b : evaluated (action σ hW) U hU) (hd : divisor a = divisor b) :
    (value a / value b)^q = value a / value b := by
  classical
  obtain ⟨f,hf,hf',hc⟩ := a.property
  obtain ⟨g,hg,hg',he⟩ := b.property
  change Rep f (divisor a) at hf
  change Rep g (divisor b) at hg
  rw [hd] at hf
  obtain ⟨c,hcg⟩ := hg.1.ratio hf.1
  have hpow : c^q = c := by
    apply scalar_injective W
    apply mul_right_cancel (b := g)
    rw [← action_pow σ hW hσ, hcg, ← hf', ← hcg, map_mul, hg']
  have hv : value a = c * value b := hc.unique (hcg ▸ (ev_constant hU c).mul he)
  rw [hv,mul_div_cancel_right,hpow]

end evaluated

section Family
variable {H A : Type*} [AddCommGroup H] [CommGroup A]

def reindex (i : H) : (H → A) →* (H → A) where
  toFun a j := a (i+j)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem reindex_add (i j : H) (a : H → A) :
    reindex i (reindex j a) = reindex (i+j) a := by
  funext t
  change a (j+(i+t)) = a (i+j+t)
  rw [← add_assoc, add_comm j]

theorem reindex_zero (a : H → A) (i : H) : reindex i a 0 = a i :=
  congrArg a (add_zero i)

theorem fixed_zero (a : H → A) (ha : ∀ i, reindex i a = a) (i : H) : a i = a 0 := by
  rw [← reindex_zero a i, ha]

end Family

variable [DecidableEq k] {π : W.Point →+ W.Point} {P : W.Point}
  (σ : k ≃+* k) (hW : W.map σ.toRingHom = W) (hσ : ∀ c : k, σ c = c^q)

include hσ in
theorem rational.scalar_exists (hP : π (π (π (π P))) ≠ P) (c : kˣ) (hc : c^q = c) :
    ∃ f : rational π (action σ hW), rational.divisor f = 0 ∧ rational.raw hP f = c := by
  have hr := (Represents.one (Subtype.val : Fourth π → W.Point)).scale c
  rw [mul_one] at hr
  let f : rational π (action σ hW) :=
    ⟨(scalar W c,Multiplicative.ofAdd 0),hr,map_zero _,(action_pow σ hW hσ c).trans
      (congrArg (scalar W) hc)⟩
  exact ⟨f,rfl,(rational.at_raw hP f).unique (ev_constant _ c)⟩


namespace Isogeny

variable {W₁ : Affine k} {π₁ : W₁.Point →+ W₁.Point} {ν : W₁.Point →+ W.Point}
  (hW₁ : W₁.map σ.toRingHom = W₁)
  (Y : ν.ker → W₁.Point) (hy : ∀ i, π₁ (π₁ (π₁ (π₁ (Y i)))) ≠ Y i)
  (hP : π (π (π (π P))) ≠ P)

/-- The translation formula is only required for the chosen lift
and each kernel translate of it. -/
def Translates : Prop :=
  ∀ (g : Ground π₁ (action σ hW₁)) (i : ν.ker), ∃ f,
    Rep f (shift₁ ν i g.divisor) ∧ action σ hW₁ f = f ∧
      At (ev (Y 0) (ne_zero_of_away (hy 0))) f
        (At.value (ev (Y i) (ne_zero_of_away (hy i))) g.fn)

def translateFamily (ht : Translates σ hW₁ Y hy) (g : Ground π₁ (action σ hW₁)) :
    ν.ker → evaluated (action σ hW₁) (Y 0) (ne_zero_of_away (hy 0)) :=
  fun i => ⟨(Multiplicative.ofAdd (shift₁ ν i g.divisor),
    At.value (ev (Y i) (ne_zero_of_away (hy i))) g.fn),ht g i⟩

variable [Fintype ν.ker] (hs : Function.Surjective ν)

/-- One needs pullback of a principal divisor and one compatible
residue. Pullbacks need not be supplied as a map on function fields. -/
def Pullback : Prop :=
  ∀ f : rational π (action σ hW), ∃ g,
    Rep g (pullDiv π hs (rational.divisor f)) ∧ action σ hW₁ g = g ∧
      At (ev (Y 0) (ne_zero_of_away (hy 0))) g (rational.raw hP f)

def pullFamily (hp : Pullback σ hW hW₁ Y hy hP hs) (f : rational π (action σ hW)) :
    ν.ker → evaluated (action σ hW₁) (Y 0) (ne_zero_of_away (hy 0)) :=
  fun _ => ⟨(Multiplicative.ofAdd (pullDiv π hs (rational.divisor f)),rational.raw hP f),hp f⟩

variable {J : Type*} [Field J] {Q : W.Point} {hQ : π Q = Q} (e : J →+* k)
  {V : rational π (action σ hW) →* Jˣ} (hv : ∀ f, rational.emb e (V f) = rational.raw hP f)
  (F : Functions hQ rational.divisor V q)
  (hi : Function.Injective π) (hν : ∀ U, ν (π₁ U) = π (ν U))
  (hπ₁ : ∀ x y (h : W₁.Nonsingular x y), ∃ h' : W₁.Nonsingular (σ x) (σ y),
    π₁ (.some x y h) = .some _ _ h')
  (ht : Translates σ hW₁ Y hy) (hp : Pullback σ hW hW₁ Y hy hP hs)

include hσ hi hν F hπ₁ in
theorem descend (g : Ground π₁ (action σ hW₁))
    (a : ν.ker → evaluated (action σ hW₁) (Y 0) (ne_zero_of_away (hy 0)))
    (ha : ∀ i, reindex i a = a)
    (hd : evaluated.divisor (a 0) = pullDiv π hs (push π ν g.divisor)) :
    ∃ f, pullFamily σ hW hW₁ Y hy hP hs hp f = a := by
  obtain ⟨f,hf⟩ := F.push_principal hi hν g.support
    (Ground.rational σ hW₁ hπ₁ g) g.degree_zero g.class_zero
  let b := pullFamily σ hW hW₁ Y hy hP hs hp f 0
  have hb : evaluated.divisor (a 0) = evaluated.divisor b := by
    change _ = pullDiv π hs (rational.divisor f)
    rw [hf,hd]
  obtain ⟨u,hu,hc⟩ := rational.scalar_exists σ hW hσ hP _ (evaluated.ratio σ hW₁ hσ _ _ hb)
  refine ⟨u*f, ?_⟩
  funext i
  rw [fixed_zero a ha i]
  apply evaluated.ext
  · change pullDiv π hs (rational.divisor u + rational.divisor f) = _
    rw [hu,zero_add,hf,hd]
  · change rational.raw hP (u*f) = _
    rw [map_mul,hc]
    exact div_mul_cancel _ _

/-- Construct all the function-field data on the isogeny from the
two pointwise pullback identities. -/
def along (hv : ∀ f, rational.emb e (V f) = rational.raw hP f)
    (F : Functions hQ rational.divisor V q) (hσ : ∀ c : k, σ c = c^q)
    (hi : Function.Injective π) (hν : ∀ U, ν (π₁ U) = π (ν U))
    (hπ₁ : ∀ x y (h : W₁.Nonsingular x y), ∃ h' : W₁.Nonsingular (σ x) (σ y),
      π₁ (.some x y h) = .some _ _ h')
    (ht : Translates σ hW₁ Y hy) (hp : Pullback σ hW hW₁ Y hy hP hs) :
    Along π π₁ ν hs rational.divisor V
      (Ground.divisor (π₁ := π₁) (act := action σ hW₁))
      (ν.ker → evaluated (action σ hW₁) (Y 0) (ne_zero_of_away (hy 0))) kˣ where
  support := Ground.support
  inc := translateFamily σ hW₁ Y hy ht
  tr := reindex
  compose := reindex_add
  divisor a := evaluated.divisor (a 0)
  mul a b := evaluated.divisor_mul (a 0) (b 0)
  translate i g := by rw [reindex_zero]; rfl
  pull := pullFamily σ hW hW₁ Y hy hP hs hp
  div_pull _ := rfl
  invariant := descend σ hW hσ hW₁ Y hy hP hs F hi hν hπ₁ hp
  embed := rational.emb e
  embed_inj := rational.emb_injective e
  eval₁ := evaluated.value.comp (Pi.evalMonoidHom _ 0)
  eval_pull f := (hv f).symm

end Isogeny

end BinaryCircle.Weight.Divisors.Weierstrass
