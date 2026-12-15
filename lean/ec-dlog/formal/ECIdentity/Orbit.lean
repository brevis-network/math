import ECIdentity.Division

/-!
# Support on an orbit after specialization

The specialized orbit need not be injective. The transport lemma
`Propagation.off_kernel` is used twice. First it transports agreement of
affine coordinates. Then, after specializing the two-point x-identity, it
transports nonvanishing of the net values. Both arguments start on the
generators and use one direction of order at least five.

`Generators.support` and `Generators.witness` are the main interfaces.
The universal net and its generic point identities remain inputs. Every
application of the x-identity on the target has nonzero arguments, including
the final step proving vanishing at every element of the kernel.
-/

namespace ECIdentity.Orbit

open Finset

variable {A G S : Type*} [AddCommGroup A] [AddCommGroup G]
    [CommRing S]

/-- Both the point and the net entry at this index are nonzero. -/
def Active (W : A → S) (π : A →+ G) (a : A) : Prop := π a ≠ 0 ∧ W a ≠ 0

/-- The geometric data are needed only on the affine part of the orbit.
The direction and its double are the only prescribed weights. -/
structure Input (W : A → S) (π : A →+ G) (X : G → S) (e : A) : Prop where
  odd : ∀ a, W (-a) = -W a
  separate : ∀ p q : G, p ≠ 0 → q ≠ 0 → X p = X q → p = q ∨ p = -q
  polar : ∀ a b : A, π a ≠ 0 → π b ≠ 0 →
    W (a+b) * W (a-b) = (X (π b) - X (π a)) * W a ^ 2 * W b ^ 2
  short : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → k • π e ≠ 0
  unit : W e ≠ 0
  double : W (2 • e) ≠ 0

variable {W : A → S} {π : A →+ G} {X : G → S} {e a b : A}

namespace Input

theorem first (h : Input W π X e) : Active W π e :=
  ⟨by simpa using h.short 1 (by decide) (by decide), h.unit⟩

theorem second (h : Input W π X e) : Active W π (2 • e) :=
  ⟨by rw [map_nsmul]; exact h.short 2 (by decide) (by decide), h.double⟩

theorem neg (h : Input W π X e) (ha : Active W π a) : Active W π (-a) :=
  ⟨by rw [map_neg]; exact neg_ne_zero.mpr ha.1,
   by rw [h.odd]; exact neg_ne_zero.mpr ha.2⟩

/-- The x-difference is a unit in a field, and nonzero in any domain. -/
theorem mix [IsDomain S] (h : Input W π X e) (ha : Active W π a) (hb : Active W π b)
    (hn : π a ≠ π b) (ho : π a ≠ -π b) :
    Active W π (a+b) ∧ Active W π (a-b) := by
  have hx : X (π b) ≠ X (π a) := by
    intro heq
    exact (h.separate _ _ ha.1 hb.1 heq.symm).elim hn ho
  have hm : W (a+b) * W (a-b) ≠ 0 := by
    rw [h.polar _ _ ha.1 hb.1]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx) (pow_ne_zero _ ha.2))
      (pow_ne_zero _ hb.2)
  exact ⟨⟨by rw [map_add]; exact fun hz => ho (add_eq_zero_iff_eq_neg.mp hz),
             left_ne_zero_of_mul hm⟩,
         ⟨by rw [map_sub]; exact sub_ne_zero.mpr hn, right_ne_zero_of_mul hm⟩⟩

end Input

/-- A property stable under negation and under addition and subtraction of
points with disjoint sign orbits. The same lemma will transport both
coordinate regularity and nonvanishing of net entries. -/
structure Propagation (Good : A → Prop) (π : A →+ G) (e : A) : Prop where
  short : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → k • π e ≠ 0
  first : Good e
  second : Good (2 • e)
  neg : ∀ {a}, Good a → Good (-a)
  mix : ∀ {a b}, Good a → Good b → π a ≠ π b → π a ≠ -π b →
    Good (a+b) ∧ Good (a-b)

namespace Propagation

variable {Good : A → Prop}

private theorem short_ne (h : Propagation Good π e) (i j : ℕ) (hij : i < j) (hj : j ≤ 4) :
    i • π e ≠ j • π e := by
  intro he
  apply h.short (j-i) (by omega) (by omega)
  apply add_right_cancel (b := i • π e)
  rw [zero_add, ← add_nsmul, Nat.sub_add_cancel hij.le, he]

private theorem short_not_opp (h : Propagation Good π e) (i j : ℕ)
    (hlo : 1 ≤ i+j) (hhi : i+j ≤ 4) : i • π e ≠ -(j • π e) := by
  intro he
  apply h.short (i+j) hlo hhi
  rw [add_nsmul]
  exact add_eq_zero_iff_eq_neg.mpr he

private theorem one_two (h : Propagation Good π e) :
    π e ≠ π (2 • e) ∧ π e ≠ -π (2 • e) := by
  rw [map_nsmul]
  exact ⟨by simpa using h.short_ne 1 2 (by decide) (by decide),
    by simpa using h.short_not_opp 1 2 (by decide) (by decide)⟩

/-- At the collision with the first direction, use +2 and then -1. -/
theorem step (h : Propagation Good π e) (ha : Good a) (hne : π (a+e) ≠ 0) :
    Good (a+e) := by
  by_cases he : π a = π e
  · have t := (h.mix ha h.second (by rw [he]; exact h.one_two.1)
        (by rw [he]; exact h.one_two.2)).1
    have ht : π (a + 2 • e) = 3 • π e := by rw [map_add, map_nsmul, he]; abel
    have h₁ : π (a + 2 • e) ≠ π e := by
      rw [ht]
      simpa using (h.short_ne 1 3 (by decide) (by decide)).symm
    have h₂ : π (a + 2 • e) ≠ -π e := by
      rw [ht]
      simpa using h.short_not_opp 3 1 (by decide) (by decide)
    rw [show a+e = a + 2 • e - e by abel]
    exact (h.mix t h.first h₁ h₂).2
  · have hnot : π a ≠ -π e := by
      rw [map_add] at hne
      exact fun eq => hne (add_eq_zero_iff_eq_neg.mpr eq)
    exact (h.mix ha h.first he hnot).1

/-- If the next image is zero, cross it in one step of length two. -/
theorem skip (h : Propagation Good π e) (ha : Good a) (hz : π (a+e) = 0) :
    Good (a + 2 • e) := by
  rw [map_add, add_eq_zero_iff_eq_neg] at hz
  refine (h.mix ha h.second ?_ ?_).1
  · rw [hz, Ne, neg_eq_iff_eq_neg]
    exact h.one_two.2
  · rw [hz, Ne, neg_inj]
    exact h.one_two.1

/-- The induction is on the length of the translation, not on point order. -/
theorem forward (h : Propagation Good π e) (ha : Good a) (i : ℕ)
    (hi : π (a + i • e) ≠ 0) : Good (a + i • e) := by
  induction i using Nat.twoStepInduction with
  | zero => simpa using ha
  | one => simpa using h.step ha (by simpa using hi)
  | more i ih₀ ih₁ =>
    have hstep : a + (i+1) • e = a + i • e + e := by
      rw [add_nsmul, one_nsmul, add_assoc]
    by_cases hm : π (a + (i+1) • e) = 0
    · rw [hstep] at hm
      have hi₀ : π (a + i • e) ≠ 0 := by
        intro hz
        rw [map_add, hz, zero_add] at hm
        have h1 : π e ≠ 0 := by simpa using h.short 1 (by decide) (by decide)
        exact h1 hm
      rw [add_nsmul, ← add_assoc]
      exact h.skip (ih₀ hi₀) hm
    · have hend : a + (i+2) • e = a + (i+1) • e + e := by
        rw [show i+2 = (i+1)+1 by rfl, add_nsmul e (i+1) 1, one_nsmul, add_assoc]
      rw [hend] at hi ⊢
      exact h.step (ih₁ hm) hi

theorem along (h : Propagation Good π e) (ha : Good a) (i : ℤ)
    (hi : π (a + i • e) ≠ 0) : Good (a + i • e) := by
  cases i with
  | ofNat i =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul] at hi ⊢
    exact h.forward ha i hi
  | negSucc i =>
    have he : a + (Int.negSucc i) • e = -(-a + (i+1) • e) := by
      rw [Int.negSucc_eq, ← Nat.cast_add_one, neg_zsmul, natCast_zsmul]
      abel
    rw [he, map_neg, ne_eq, neg_eq_zero] at hi
    rw [he]
    exact h.neg (h.forward (h.neg ha) _ hi)

/-- In four consecutive offsets one can avoid zero and one pair of opposite
images. The proof uses distinctness only on these four offsets. -/
private theorem avoid (h : Propagation Good π e) (a b : A) :
    ∃ i : ℕ, π (b + i • e) ≠ 0 ∧ π a ≠ π (b + i • e) ∧ π a ≠ -π (b + i • e) := by
  classical
  let f : Fin 4 → G := fun i => π (b + (i : ℕ) • e)
  have hinj : Function.Injective f := by
    intro i j hij
    simp only [f, map_add, map_nsmul, add_left_cancel_iff] at hij
    apply Fin.ext
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hl | he | hg
    · exact (h.short_ne _ _ hl (by omega) hij).elim
    · exact he
    · exact (h.short_ne _ _ hg (by omega) hij.symm).elim
  let bad : Finset G := {0, π a, -π a}
  have hcard : bad.card ≤ 3 := by
    apply (card_insert_le _ _).trans
    have ht := card_insert_le (π a) ({-π a} : Finset G)
    rw [card_singleton] at ht
    exact Nat.succ_le_succ ht
  have outside : ∃ i, f i ∉ bad := by
    by_contra! h'
    have hsub : univ.image f ⊆ bad := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact h' i
    have hle := (card_le_card hsub).trans hcard
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hle
    exact (by decide : ¬4 ≤ 3) hle
  obtain ⟨i, hi⟩ := outside
  refine ⟨i, ?_, ?_, ?_⟩
  · intro hz
    exact hi (mem_insert.mpr (Or.inl hz))
  · intro he
    exact hi (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl he.symm))))
  · intro he
    have ht : π (b + (i : ℕ) • e) = -π a := by rw [he, neg_neg]
    exact hi (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_singleton.mpr ht)))))

/-- Some translate of the index in direction e has the required property. -/
def Line (Good : A → Prop) (e a : A) : Prop := ∃ i : ℤ, Good (a + i • e)

theorem line_add (h : Propagation Good π e) (ha : Line Good e a) (hb : Line Good e b) :
    Line Good e (a+b) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨k, hk, hn, ho⟩ := h.avoid (a + i • e) (b + j • e)
  have hs := (h.mix hi (h.forward hj k hk) hn ho).1
  refine ⟨i+j+k, ?_⟩
  rw [show a + b + (i+j+(k:ℤ)) • e = a + i • e + (b + j • e + k • e) by
    rw [add_zsmul, add_zsmul, natCast_zsmul]; abel]
  exact hs

/-- A generating set suffices to propagate the property to every index
with nonzero image. -/
theorem off_kernel (h : Propagation Good π e)
    (hspan : AddSubgroup.closure {v | Good v} = ⊤) (v : A) (hv : π v ≠ 0) :
    Good v := by
  have hmem : v ∈ AddSubgroup.closure {z | Good z} := by rw [hspan]; exact trivial
  have covered : Line Good e v := by
    refine AddSubgroup.closure_induction (p := fun z _ => Line Good e z) ?_ ?_ ?_ ?_ hmem
    · intro z hz
      exact ⟨0, by rw [zero_zsmul, add_zero]; exact hz⟩
    · exact ⟨1, by rw [one_zsmul, zero_add]; exact h.first⟩
    · intro _ _ _ _ ha hb
      exact h.line_add ha hb
    · intro z _ hz
      obtain ⟨i, hi⟩ := hz
      refine ⟨-i, ?_⟩
      rw [neg_zsmul, ← neg_add]
      exact h.neg hi
  obtain ⟨i, hi⟩ := covered
  have t : v + i • e + (-i) • e = v := by rw [neg_zsmul, add_neg_cancel_right]
  have hl := h.along hi (-i) (by rw [t]; exact hv)
  rw [t] at hl
  exact hl

end Propagation

namespace Input

variable [IsDomain S]

theorem propagation (h : Input W π X e) : Propagation (Active W π) π e where
  short := h.short
  first := h.first
  second := h.second
  neg ha := h.neg ha
  mix ha hb := h.mix ha hb

theorem off_kernel (h : Input W π X e)
    (hspan : AddSubgroup.closure {v | Active W π v} = ⊤) (v : A) (hv : π v ≠ 0) :
    W v ≠ 0 := (h.propagation.off_kernel hspan v hv).2

/-- Never polarize at an index with zero image. For such v we apply the
identity to v+e and e, whose images are both the nonzero point π(e). -/
theorem locus (h : Input W π X e)
    (hspan : AddSubgroup.closure {v | Active W π v} = ⊤) (v : A) :
    W v = 0 ↔ π v = 0 := by
  constructor
  · exact fun hz => by_contra fun hv => h.off_kernel hspan v hv hz
  · intro hz
    have hv : π (v+e) = π e := by rw [map_add, hz, zero_add]
    have h2 : π (v+e+e) ≠ 0 := by
      rw [map_add, hv, ← two_nsmul]
      exact h.short 2 (by decide) (by decide)
    have hp := h.polar (v+e) e (hv.symm ▸ h.first.1) h.first.1
    rw [hv, sub_self, zero_mul, zero_mul, add_sub_cancel_right] at hp
    exact (mul_eq_zero.mp hp).resolve_left (h.off_kernel hspan _ h2)

end Input

section Affine

open WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K] {D : WeierstrassCurve K}

/-- The value at infinity is arbitrary. Every use in polarization is
guarded by a nonzero-point hypothesis. -/
def pointX : D.toAffine.Point → K
  | .zero => 0
  | .some x _ _ => x

omit [DecidableEq K] in
theorem pointX_separates (p q : D.toAffine.Point) (hp : p ≠ 0) (hq : q ≠ 0)
    (heq : pointX p = pointX q) : p = q ∨ p = -q := by
  cases p with
  | zero => exact (hp rfl).elim
  | some x y ha =>
    cases q with
    | zero => exact (hq rfl).elim
    | some s t hb => exact (Point.X_eq_iff (h₁ := ha) (h₂ := hb)).mp heq

variable {R F : Type*} [CommRing R] [CommRing F]
    {E : WeierstrassCurve R} {U : A → R} {x u : R} {ι : R →+* F}

/-- An affine point pair is a sufficient domain for the geometric relation.
In particular the criterion at the kernel is not part of this hypothesis. -/
def AffinePolar (U : A → R) (σ : R →+* K) (ρ : A →+ D.toAffine.Point) : Prop :=
  ∀ a b : A, ρ a ≠ 0 → ρ b ≠ 0 →
    σ (U (a+b)) * σ (U (a-b)) =
      (pointX (ρ b) - pointX (ρ a)) * σ (U a) ^ 2 * σ (U b) ^ 2

/-- Obtain the specialized zero locus from affine polarization, normalized
generators and the direction order. No lift through a zero denominator
is assumed. -/
theorem specialized_locus (g : Division.Generic E U e x ι)
    (hu : U (e+e) * u = 1) (σ : R →+* K) (ρ : A →+ D.toAffine.Point)
    (hord : 5 ≤ addOrderOf (ρ e)) (hpolar : AffinePolar U σ ρ)
    {T : Set A} (hgen : AddSubgroup.closure T = ⊤)
    (hnorm : ∀ t ∈ T, ρ t ≠ 0 ∧ U t = 1) (v : A) :
    σ (U v) = 0 ↔ ρ v = 0 := by
  have h : Input (σ ∘ U) ρ pointX e := by
    refine ⟨?_, pointX_separates, hpolar, ?_, ?_, ?_⟩
    · intro a
      simp only [Function.comp_apply, g.law.odd, map_neg]
    · intro k hk hk'
      exact nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
    · rw [Function.comp_apply, g.law.one, map_one]
      exact one_ne_zero
    · rw [Function.comp_apply, two_nsmul]
      have hh := congrArg σ hu
      rw [map_mul, map_one] at hh
      exact left_ne_zero_of_mul (hh.symm ▸ one_ne_zero)
  have hspan : AddSubgroup.closure {a | Active (σ ∘ U) ρ a} = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply AddSubgroup.closure_mono
    intro t ht
    obtain ⟨hρ, hU⟩ := hnorm t ht
    exact ⟨hρ, by rw [Function.comp_apply, hU, map_one]; exact one_ne_zero⟩
  exact h.locus hspan v

/-- The support identity specialized to an actual group of affine points.
It incurs no assumption that a zero of the specialized net is a relation
or conversely. -/
theorem specialized_support [IsDomain R] (g : Division.Generic E U e x ι)
    (hu : U (e+e) * u = 1) (σ : R →+* K) (ρ : A →+ D.toAffine.Point)
    (hord : 5 ≤ addOrderOf (ρ e)) (hpolar : AffinePolar U σ ρ)
    {T : Set A} (hgen : AddSubgroup.closure T = ⊤)
    (hnorm : ∀ t ∈ T, ρ t ≠ 0 ∧ U t = 1)
    (a : ℕ → ℕ) (n : ℕ) (ha : a 0 = 0)
    (hmono : ∀ i < n, a i ≤ a (i+1)) (hend : Odd (a n)) (hp : (a n : K) ≠ 0)
    (hkill : ∀ v, a n • ρ v = 0) (hodd : ∀ i < n, Odd (a (i+1) - a i))
    (v : A) :
    Telescope.weighted (σ ∘ U) e v a
      (fun k => Division.regular (E.map σ) (σ ∘ U) e (σ x) k v) n ≠ 0 ↔
      ρ v = 0 :=
  g.odd_support hu σ ρ a n ha hmono hend hp
    (specialized_locus g hu σ ρ hord hpolar hgen hnorm) hkill hodd v

/-- Compatibility at points that stay affine. A generic abscissa must have
a representative whose denominator survives the specialization. No such
requirement is made at a point specializing to infinity. -/
def RegularAbscissa (τ : R →+* F) (σ : R →+* K)
    (X : A → F) (ρ : A →+ D.toAffine.Point) : Prop :=
  ∀ v, ρ v ≠ 0 → ∃ a b : R,
    τ a = X v * τ b ∧ σ b ≠ 0 ∧ σ a = pointX (ρ v) * σ b

/-- Clear only the two local abscissa denominators. In particular no
assumption about specialized net values is needed for this step. -/
theorem polar_of_regular {L : Type*} [Field L] [DecidableEq L] {τ : R →+* L}
    {P : A →+ (E.map τ).toAffine.Point} {X Y : A → L}
    (generic : Division.Orbit E U e x τ P X Y)
    {σ : R →+* K} {ρ : A →+ D.toAffine.Point}
    (hreg : RegularAbscissa τ σ X ρ) : AffinePolar U σ ρ := by
  intro v w hv hw
  obtain ⟨a, b, hτv, hb, hσv⟩ := hreg v hv
  obtain ⟨c, d, hτw, hd, hσw⟩ := hreg w hw
  have hv' : v ≠ 0 := fun heq => hv (heq ▸ map_zero ρ)
  have hw' : w ≠ 0 := fun heq => hw (heq ▸ map_zero ρ)
  have cleared : U (v+w) * U (v-w) * (b*d) =
      (c*b - a*d) * U v ^ 2 * U w ^ 2 := by
    apply generic.injective
    simp only [map_mul, map_pow, map_sub, hτv, hτw, generic.polar _ _ hv' hw']
    ring
  have reduced := congrArg σ cleared
  simp only [map_mul, map_sub, map_pow, hσv, hσw] at reduced
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  rw [reduced]
  ring

/-! ## Transport regular coordinate representatives from a generating set -/

section Reduction
omit [DecidableEq K]

variable {L : Type*} [Field L] {τ : R →+* L} {σ : R →+* K}

/-- The generic value z and the specialized value t are represented by
the same fraction, with surviving denominator. -/
def Reduces (τ : R →+* L) (σ : R →+* K) (z : L) (t : K) : Prop :=
  ∃ a b : R, τ a = z * τ b ∧ σ b ≠ 0 ∧ σ a = t * σ b

namespace Reduces

variable {a c : L} {b d : K}

theorem of_ring (τ : R →+* L) (σ : R →+* K) (r : R) :
    Reduces τ σ (τ r) (σ r) := by
  refine ⟨r, 1, ?_, ?_, ?_⟩ <;> simp

theorem nat (τ : R →+* L) (σ : R →+* K) (i : ℕ) :
    Reduces τ σ (i : L) (i : K) := by
  simpa using of_ring τ σ (i : R)

theorem ne_zero (ha : Reduces τ σ a b) (hi : Function.Injective τ) (hb : b ≠ 0) :
    a ≠ 0 := by
  obtain ⟨r, s, hr, hs, ht⟩ := ha
  intro hz
  rw [hz, zero_mul, map_eq_zero_iff τ hi] at hr
  rw [hr, map_zero] at ht
  exact mul_ne_zero hb hs ht.symm

theorem neg (ha : Reduces τ σ a b) : Reduces τ σ (-a) (-b) := by
  obtain ⟨r, s, hr, hs, ht⟩ := ha
  exact ⟨-r, s, by rw [map_neg, hr, neg_mul], hs, by rw [map_neg, ht, neg_mul]⟩

theorem add (ha : Reduces τ σ a b) (hc : Reduces τ σ c d) :
    Reduces τ σ (a+c) (b+d) := by
  obtain ⟨r, s, hr, hs, ht⟩ := ha
  obtain ⟨u, v, hu, hv, hw⟩ := hc
  refine ⟨r*v+u*s, s*v, ?_, by rw [map_mul]; exact mul_ne_zero hs hv, ?_⟩
  · simp only [map_add, map_mul, hr, hu]; ring
  · simp only [map_add, map_mul, ht, hw]; ring

theorem sub (ha : Reduces τ σ a b) (hc : Reduces τ σ c d) :
    Reduces τ σ (a-c) (b-d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact ha.add hc.neg

theorem mul (ha : Reduces τ σ a b) (hc : Reduces τ σ c d) :
    Reduces τ σ (a*c) (b*d) := by
  obtain ⟨r, s, hr, hs, ht⟩ := ha
  obtain ⟨u, v, hu, hv, hw⟩ := hc
  refine ⟨r*u, s*v, ?_, by rw [map_mul]; exact mul_ne_zero hs hv, ?_⟩
  · simp only [map_mul, hr, hu]; ring
  · simp only [map_mul, ht, hw]; ring

theorem square (ha : Reduces τ σ a b) : Reduces τ σ (a^2) (b^2) := by
  rw [sq, sq]
  exact ha.mul ha

theorem inv (ha : Reduces τ σ a b) (hi : Function.Injective τ) (hb : b ≠ 0) :
    Reduces τ σ a⁻¹ b⁻¹ := by
  have hx := ha.ne_zero hi hb
  obtain ⟨r, s, hr, hs, ht⟩ := ha
  refine ⟨s, r, ?_, by rw [ht]; exact mul_ne_zero hb hs, ?_⟩
  · rw [hr, inv_mul_cancel_left₀ hx]
  · rw [ht, inv_mul_cancel_left₀ hb]

theorem div (ha : Reduces τ σ a b) (hc : Reduces τ σ c d)
    (hi : Function.Injective τ) (hd : d ≠ 0) : Reduces τ σ (a/c) (b/d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ha.mul (hc.inv hi hd)

theorem negY_map (E : WeierstrassCurve R) (ha : Reduces τ σ a b) (hc : Reduces τ σ c d) :
    Reduces τ σ ((E.map τ).toAffine.negY a c) ((E.map σ).toAffine.negY b d) :=
  (hc.neg.sub ((of_ring τ σ E.a₁).mul ha)).sub (of_ring τ σ E.a₃)

theorem addX_map (E : WeierstrassCurve R) {m : L} {n : K}
    (ha : Reduces τ σ a b) (hc : Reduces τ σ c d) (hm : Reduces τ σ m n) :
    Reduces τ σ ((E.map τ).toAffine.addX a c m) ((E.map σ).toAffine.addX b d n) :=
  (((hm.square.add ((of_ring τ σ E.a₁).mul hm)).sub (of_ring τ σ E.a₂)).sub ha).sub hc

theorem addY_map (E : WeierstrassCurve R) {y m : L} {z n : K}
    (ha : Reduces τ σ a b) (hc : Reduces τ σ c d)
    (hy : Reduces τ σ y z) (hm : Reduces τ σ m n) :
    Reduces τ σ ((E.map τ).toAffine.addY a c y m) ((E.map σ).toAffine.addY b d z n) :=
  negY_map E (addX_map E ha hc hm) ((hm.mul ((addX_map E ha hc hm).sub ha)).add hy)

theorem tangent_map (E : WeierstrassCurve R) (ha : Reduces τ σ a b)
    (hc : Reduces τ σ c d) (hi : Function.Injective τ)
    (hd : d - (E.map σ).toAffine.negY b d ≠ 0) :
    Reduces τ σ
      ((3*a^2 + 2*(E.map τ).a₂*a + (E.map τ).a₄ - (E.map τ).a₁*c) /
        (c - (E.map τ).toAffine.negY a c))
      ((3*b^2 + 2*(E.map σ).a₂*b + (E.map σ).a₄ - (E.map σ).a₁*d) /
        (d - (E.map σ).toAffine.negY b d)) := by
  have hm := (((((nat τ σ 3).mul ha.square).add
    (((nat τ σ 2).mul (of_ring τ σ E.a₂)).mul ha)).add
    (of_ring τ σ E.a₄)).sub ((of_ring τ σ E.a₁).mul hc)).div
      (hc.sub (negY_map E ha hc)) hi hd
  norm_num only [Nat.cast_ofNat] at hm
  exact hm

end Reduces

end Reduction

def pointY : D.toAffine.Point → K
  | .zero => 0
  | .some _ y _ => y

omit [DecidableEq K] in
private theorem neg_coords (p : D.toAffine.Point) (hp : p ≠ 0) :
    pointX (-p) = pointX p ∧
    pointY (-p) = D.toAffine.negY (pointX p) (pointY p) := by
  cases p with
  | zero => exact (hp rfl).elim
  | some _ _ _ => exact ⟨rfl, rfl⟩

private theorem secant_coords (p q : D.toAffine.Point) (hp : p ≠ 0) (hq : q ≠ 0)
    (hne : pointX p ≠ pointX q) :
    let m := (pointY p-pointY q)/(pointX p-pointX q)
    pointX (p+q) = D.toAffine.addX (pointX p) (pointX q) m ∧
    pointY (p+q) = D.toAffine.addY (pointX p) (pointX q) (pointY p) m := by
  cases p with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases q with
    | zero => exact (hq rfl).elim
    | some a b k =>
      change x ≠ a at hne
      rw [Point.add_of_X_ne hne]
      simp only [pointX, pointY, slope_of_X_ne hne, and_self]

private theorem tangent_coords (p : D.toAffine.Point) (hp : p ≠ 0) (hd : p+p ≠ 0) :
    let x := pointX p
    let y := pointY p
    let z := y - D.toAffine.negY x y
    let m := (3*x^2 + 2*D.a₂*x + D.a₄ - D.a₁*y) / z
    z ≠ 0 ∧ pointX (p+p) = D.toAffine.addX x x m ∧
      pointY (p+p) = D.toAffine.addY x x y m := by
  cases p with
  | zero => exact (hp rfl).elim
  | some x y h =>
    have hy : y ≠ D.toAffine.negY x y := fun he => hd (Point.add_self_of_Y_eq he)
    rw [Point.add_self_of_Y_ne hy]
    refine ⟨sub_ne_zero.mpr hy, ?_⟩
    simp only [pointX, pointY, slope_of_Y_ne rfl hy, and_self]

section PointComparison

variable {L : Type*} [Field L] [DecidableEq L] {τ : R →+* L} {σ : R →+* K}
    {P : A →+ (E.map τ).toAffine.Point} {ρ : A →+ (E.map σ).toAffine.Point}

/-- Compatibility of both entries in the affine chart. -/
def Compatible (E : WeierstrassCurve R) (τ : R →+* L) (σ : R →+* K)
    (P : A →+ (E.map τ).toAffine.Point) (ρ : A →+ (E.map σ).toAffine.Point) (v : A) : Prop :=
  ρ v ≠ 0 ∧ Reduces τ σ (pointX (P v)) (pointX (ρ v)) ∧
    Reduces τ σ (pointY (P v)) (pointY (ρ v))

namespace Compatible

private theorem generic_ne (hp : Function.Injective P) (hv : ρ a ≠ 0) : P a ≠ 0 := by
  intro h0
  exact hv ((injective_iff_map_eq_zero P).mp hp _ h0 ▸ map_zero ρ)

theorem neg (ha : Compatible E τ σ P ρ a) (hp : Function.Injective P) :
    Compatible E τ σ P ρ (-a) := by
  obtain ⟨ha0, hx, hy⟩ := ha
  obtain ⟨xp, yp⟩ := neg_coords _ (generic_ne hp ha0)
  obtain ⟨xr, yr⟩ := neg_coords _ ha0
  unfold Compatible
  rw [map_neg, map_neg, xp, yp, xr, yr]
  exact ⟨neg_ne_zero.mpr ha0, hx, Reduces.negY_map E hx hy⟩

/-- A secant with nonzero target denominator also has a nonzero generic
denominator. Division is by the x-difference in the two fields. -/
theorem add (ha : Compatible E τ σ P ρ a) (hb : Compatible E τ σ P ρ b)
    (hi : Function.Injective τ) (hp : Function.Injective P)
    (hn : ρ a ≠ ρ b) (ho : ρ a ≠ -ρ b) :
    Compatible E τ σ P ρ (a+b) := by
  obtain ⟨ha0, xa, ya⟩ := ha
  obtain ⟨hb0, xb, yb⟩ := hb
  have hne : pointX (ρ a) ≠ pointX (ρ b) :=
    fun eq => (pointX_separates _ _ ha0 hb0 eq).elim hn ho
  have hne' : pointX (P a) ≠ pointX (P b) :=
    sub_ne_zero.mp ((xa.sub xb).ne_zero hi (sub_ne_zero.mpr hne))
  obtain ⟨xp, yp⟩ := secant_coords _ _ (generic_ne hp ha0) (generic_ne hp hb0) hne'
  obtain ⟨xr, yr⟩ := secant_coords _ _ ha0 hb0 hne
  have hm := (ya.sub yb).div (xa.sub xb) hi (sub_ne_zero.mpr hne)
  unfold Compatible
  rw [map_add, map_add, xp, yp, xr, yr]
  exact ⟨fun hz => ho (add_eq_zero_iff_eq_neg.mp hz),
    Reduces.addX_map E xa xb hm, Reduces.addY_map E xa xb ya hm⟩

theorem double (ha : Compatible E τ σ P ρ a)
    (hi : Function.Injective τ) (hp : Function.Injective P)
    (hd : ρ (2 • a) ≠ 0) : Compatible E τ σ P ρ (2 • a) := by
  obtain ⟨ha0, xa, ya⟩ := ha
  rw [two_nsmul] at hd ⊢
  have hpd := generic_ne hp hd
  rw [map_add] at hpd hd
  obtain ⟨_, xp, yp⟩ := tangent_coords _ (generic_ne hp ha0) hpd
  obtain ⟨hz, xr, yr⟩ := tangent_coords _ ha0 hd
  have hm := Reduces.tangent_map E xa ya hi hz
  unfold Compatible
  rw [map_add, map_add, xp, yp, xr, yr]
  exact ⟨hd, Reduces.addX_map E xa xa hm, Reduces.addY_map E xa xa ya hm⟩

theorem propagation (h₁ : Compatible E τ σ P ρ e)
    (hi : Function.Injective τ) (hp : Function.Injective P)
    (hord : 5 ≤ addOrderOf (ρ e)) :
    Propagation (Compatible E τ σ P ρ) ρ e := by
  have hs : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → k • ρ e ≠ 0 :=
    fun _ _ _ => nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  refine ⟨hs, h₁, h₁.double hi hp (by rw [map_nsmul]; exact hs _ (by decide) (by decide)),
    fun ha => ha.neg hp, ?_⟩
  intro a b ha hb hn ho
  refine ⟨ha.add hb hi hp hn ho, ?_⟩
  rw [sub_eq_add_neg]
  exact ha.add (hb.neg hp) hi hp (by rw [map_neg]; exact ho)
    (by rw [map_neg, neg_neg]; exact hn)

end Compatible

end PointComparison

/-- Both orbits can be actual Mathlib point homomorphisms. The generic one
has no relations in its affine locus. The specialized one may have arbitrary
relations. This constructor supplies all quotient and zero-locus fields of
`Witness.Data`. -/
noncomputable def witness_of_orbits [IsDomain R] [IsAddTorsionFree A]
    {L : Type*} [Field L] [DecidableEq L] {τ : R →+* L}
    {P : A →+ (E.map τ).toAffine.Point} {X Y : A → L}
    (generic : Division.Orbit E U e x τ P X Y) (hu : U (e+e) * u = 1)
    (σ : R →+* K) (ρ : A →+ (E.map σ).toAffine.Point)
    (hord : 5 ≤ addOrderOf (ρ e)) (hreg : RegularAbscissa τ σ X ρ)
    {T : Set A} (hgen : AddSubgroup.closure T = ⊤)
    (hnorm : ∀ t ∈ T, ρ t ≠ 0 ∧ U t = 1)
    (a : ℕ → ℕ) (n : ℕ) (ha : a 0 = 0)
    (hmono : ∀ i < n, a i ≤ a (i+1)) (hend : Odd (a n)) (hp : (a n : K) ≠ 0)
    (hkill : ∀ v, a n • ρ v = 0) :
    Witness.Data A R K (E.map σ).toAffine.Point :=
  generic.toGeneric.witness hu σ ρ a n ha hmono hend hp
    (specialized_locus generic.toGeneric hu σ ρ hord (polar_of_regular generic hreg) hgen hnorm) hkill

section Generators

variable {L : Type*} [Field L] [DecidableEq L] {τ : R →+* L} {σ : R →+* K}
    {P : A →+ (E.map τ).toAffine.Point} {ρ : A →+ (E.map σ).toAffine.Point}
    {X Y : A → L} {T : Set A}

/-- Input needed on a generating set only. Both points come from the same
pair of coordinates in the common ring. In applications T is a basis. -/
structure Generators (E : WeierstrassCurve R) (U : A → R) (e : A)
    (τ : R →+* L) (σ : R →+* K) (P : A →+ (E.map τ).toAffine.Point)
    (ρ : A →+ (E.map σ).toAffine.Point) (T : Set A) : Prop where
  includes : e ∈ T
  span : AddSubgroup.closure T = ⊤
  normalized : ∀ t ∈ T, U t = 1
  matching : ∀ t ∈ T, ∃ r s : R,
    ∃ hp : (E.map τ).toAffine.Nonsingular (τ r) (τ s),
    ∃ hρ : (E.map σ).toAffine.Nonsingular (σ r) (σ s),
      P t = Point.some (τ r) (τ s) hp ∧ ρ t = Point.some (σ r) (σ s) hρ

namespace Generators

theorem compatible (g : Generators E U e τ σ P ρ T) (t : A) (ht : t ∈ T) :
    Compatible E τ σ P ρ t := by
  obtain ⟨r, s, hp, hρ, h₁, h₂⟩ := g.matching t ht
  unfold Compatible
  rw [h₁, h₂]
  exact ⟨Point.some_ne_zero hρ, Reduces.of_ring τ σ r, Reduces.of_ring τ σ s⟩

theorem regular (g : Generators E U e τ σ P ρ T)
    (generic : Division.Orbit E U e x τ P X Y) (hord : 5 ≤ addOrderOf (ρ e)) :
    RegularAbscissa τ σ X ρ := by
  have prop := (g.compatible e g.includes).propagation generic.injective
    generic.index_injective hord
  have hspan : AddSubgroup.closure {w | Compatible E τ σ P ρ w} = ⊤ := by
    apply top_unique
    rw [← g.span]
    exact AddSubgroup.closure_mono (fun t ht => g.compatible t ht)
  intro v hv
  have hx := (prop.off_kernel hspan v hv).2.1
  obtain ⟨_, hP⟩ := generic.affine v (fun hz => hv (hz ▸ map_zero ρ))
  rw [hP] at hx
  exact hx

variable [IsAddTorsionFree A]

/-- Once the generating points match, compatibility and the zero set
on the rest of the orbit follow. -/
theorem locus (g : Generators E U e τ σ P ρ T)
    (generic : Division.Orbit E U e x τ P X Y)
    (hu : U (e+e) * u = 1) (hord : 5 ≤ addOrderOf (ρ e)) (v : A) :
    σ (U v) = 0 ↔ ρ v = 0 :=
  specialized_locus generic.toGeneric hu σ ρ hord
    (polar_of_regular generic (g.regular generic hord)) g.span
    (fun t ht => ⟨(g.compatible t ht).1, g.normalized t ht⟩) v

/-- A witness constructed with compatibility checks on the generators alone. -/
noncomputable def witness [IsDomain R] (g : Generators E U e τ σ P ρ T)
    (generic : Division.Orbit E U e x τ P X Y)
    (hu : U (e+e) * u = 1) (hord : 5 ≤ addOrderOf (ρ e))
    (a : ℕ → ℕ) (n : ℕ) (ha : a 0 = 0)
    (hmono : ∀ i < n, a i ≤ a (i+1)) (hend : Odd (a n)) (hp : (a n : K) ≠ 0)
    (hkill : ∀ v, a n • ρ v = 0) :
    Witness.Data A R K (E.map σ).toAffine.Point :=
  witness_of_orbits generic hu σ ρ hord (g.regular generic hord) g.span
    (fun t ht => ⟨(g.compatible t ht).1, g.normalized t ht⟩) a n ha hmono hend hp hkill

theorem support [IsDomain R] (g : Generators E U e τ σ P ρ T)
    (generic : Division.Orbit E U e x τ P X Y)
    (hu : U (e+e) * u = 1) (hord : 5 ≤ addOrderOf (ρ e))
    (a : ℕ → ℕ) (n : ℕ) (ha : a 0 = 0)
    (hmono : ∀ i < n, a i ≤ a (i+1)) (hend : Odd (a n)) (hp : (a n : K) ≠ 0)
    (hkill : ∀ v, a n • ρ v = 0) (hodd : ∀ i < n, Odd (a (i+1) - a i))
    (v : A) :
    Telescope.weighted (σ ∘ U) e v a
      (fun k => Division.regular (E.map σ) (σ ∘ U) e (σ x) k v) n ≠ 0 ↔
      ρ v = 0 :=
  generic.toGeneric.odd_support hu σ ρ a n ha hmono hend hp
    (g.locus generic hu hord) hkill hodd v

end Generators

end Generators

end Affine

#print axioms Input.mix
#print axioms Propagation.step
#print axioms Propagation.skip
#print axioms Propagation.forward
#print axioms Propagation.along
#print axioms Propagation.line_add
#print axioms Propagation.off_kernel
#print axioms Input.off_kernel
#print axioms Input.locus
#print axioms pointX_separates
#print axioms specialized_locus
#print axioms specialized_support
#print axioms polar_of_regular
#print axioms witness_of_orbits
#print axioms Reduces.div
#print axioms Compatible.add
#print axioms Compatible.double
#print axioms Compatible.propagation
#print axioms Generators.regular
#print axioms Generators.locus
#print axioms Generators.witness
#print axioms Generators.support

end ECIdentity.Orbit
