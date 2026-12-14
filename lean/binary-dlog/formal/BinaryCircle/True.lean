import BinaryCircle.WeightBasic
import BinaryHecke.Bridge
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# A circle solution from divisor weights

The trace map has the sign convention tr(U)=U−π₁(U), and χ(U)
is the inverse power of u. The scalar defined on a trace fiber
is independent of the chosen lift. The two circle sums become
evaluations of divisors. Their pole terms have equal weight, and
adjoining the coefficient conjugate doubles each remaining weight.
-/

noncomputable section

namespace BinaryCircle.Weight

variable {T Γ X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
    {D : Data T Γ X I R} {q : ℕ} {u : Rˣ}

section Lift

/-- The two transformation rules needed on the quadratic point group. -/
structure Compatible (D : Data T Γ X I R) (w : Γ → R) : Prop where
  onto : Function.Surjective D.tr
  frob : ∀ x, w (-D.σ x) = w x
  translate : ∀ x v, D.tr v = 0 → w (x+v) = (D.χ v).val * w x

variable {w : Γ → R}

theorem tr_frob (D : Data T Γ X I R) (x : Γ) : D.tr (-D.σ x) = -D.tr x := by
  apply D.inj
  rw [D.tr_spec,map_neg,map_neg,D.invol,D.tr_spec]
  abel

theorem chi_frob (h : D.Valid q u) (x : Γ) : D.χ (-D.σ x) = D.χ x := by
  apply mul_right_cancel (b := D.χ (D.σ x))
  rw [← h.add,← h.add,neg_add_cancel,← D.tr_spec,h.trivial,← D.ι.map_zero,h.trivial]

/-- The scalar attached to a point above a trace value. -/
def lifted (D : Data T Γ X I R) (w : Γ → R) (u : Rˣ) (x : Γ) : R :=
  u.val * ((D.χ x)⁻¹).val * w x

/-- A change of lift contributes inverse factors from χ and w. -/
theorem independent (h : D.Valid q u) (hw : Compatible D w) {x y : Γ}
    (he : D.tr x = D.tr y) : lifted D w u x = lifted D w u y := by
  have ht : D.tr (y-x) = 0 := by rw [map_sub,he,sub_self]
  have hy : x + (y-x) = y := by abel
  conv_rhs => rw [← hy]
  rw [lifted,lifted,h.add,hw.translate _ _ ht,mul_inv_rev,Units.val_mul]
  calc
    _ = u.val * ((D.χ x)⁻¹).val * w x * (((D.χ (y-x))⁻¹).val * (D.χ (y-x)).val) := by
      rw [Units.inv_mul,mul_one]
    _ = _ := by ring

/-- Choose any lift of minus the requested argument. -/
def scalar (hw : Compatible D w) (u : Rˣ) (a : T) : R :=
  lifted D w u (hw.onto (-a)).choose

theorem scalar_eq (h : D.Valid q u) (hw : Compatible D w) {x : Γ} {a : T}
    (he : D.tr x = -a) :
    scalar hw u a = u.val * ((D.χ x)⁻¹).val * w x :=
  independent h hw ((hw.onto (-a)).choose_spec.trans he.symm)

theorem scalar_even (h : D.Valid q u) (hw : Compatible D w) (a : T) :
    scalar hw u (-a) = scalar hw u a := by
  obtain ⟨x,hx⟩ := hw.onto (-a)
  have he : D.tr (-D.σ x) = -(-a) := (tr_frob D x).trans (congrArg Neg.neg hx)
  rw [scalar_eq h hw he,scalar_eq h hw hx,chi_frob h,hw.frob]

theorem theta_eq (h : D.Valid q u) (hw : Compatible D w) (j : Bool)
    {ω : Γ} (hω : D.tr ω = D.b j) (t : Γ) :
    D.theta (scalar hw u) j t = (u.val * (D.χ ω).val) * w (t-ω) := by
  have ht : D.tr (t-ω) = -(D.b j-D.tr t) := by rw [map_sub,hω]; abel
  have he : D.χ t = D.χ (t-ω)*D.χ ω := by rw [← h.add,sub_add_cancel]
  rw [Data.theta,scalar_eq h hw ht,he,Units.val_mul]
  calc
    _ = ((D.χ (t-ω)).val * ((D.χ (t-ω))⁻¹).val) *
          ((u.val * (D.χ ω).val) * w (t-ω)) := by ring
    _ = _ := by rw [Units.mul_inv,one_mul]

end Lift

variable {E E₁ Z Z₁ K F F₁ : Type*} [AddCommGroup E] [AddCommGroup E₁]
  [AddCommGroup Z] [AddCommGroup Z₁]
  {π : E →+ E} {π₁ : E₁ →+ E₁} {ν : E₁ →+ E} {Q : E} {κ : Rˣ}
  {pt : E → Z} {pt₁ : E₁ → Z₁} {conjugate : Z₁ → Z₁}
  {div : F → Z} {div₁ : F₁ → Z₁} {eval : F → K} {normEval : F₁ → K} {L : K → R}

/-- The quadratic group inside the geometric group. The trace is
U−π₁U, so its kernel consists of rational translations. -/
structure Descent (D : Data T Γ X I R) (π₁ : E₁ →+ E₁) (ν : E₁ →+ E)
    (Q : E) (κ : Rˣ) where
  emb : Γ →+ E₁
  frob : ∀ t, π₁ (emb t) = emb (-D.σ t)
  onto : Function.Surjective D.tr
  marked : ν (emb D.A) = Q
  shift : ∀ V, D.tr V = 0 → ∃ j : ℕ, ν (emb V) = j • Q ∧ (D.χ V).val = (κ⁻¹).val^j

variable (B : Laws π π₁ ν Q κ pt pt₁ conjugate div div₁ eval normEval L)
  (H : Descent D π₁ ν Q κ)

def induced (x : Γ) : R := B.W₁ (pt₁ (H.emb x))

theorem compatible : Compatible D (induced B H) := by
  refine ⟨H.onto,?_,?_⟩
  · intro t
    rw [induced,← H.frob,B.hfrob₁,induced]
  · intro t V hv
    obtain ⟨j,hν,hχ⟩ := H.shift V hv
    rw [induced,map_add,B.hshift₁ _ _ j hν,hχ,induced]

/-- Translation by the negative marked point multiplies the weight
by the cardinality q itself. -/
theorem neg_marked (hκ : κ.val = (q:R)) (x : E₁) :
    B.W₁ (pt₁ (x-H.emb D.A)) = (q:R)*B.W₁ (pt₁ x) := by
  have he := B.hshift₁ (x-H.emb D.A) (H.emb D.A) 1 (by rw [H.marked,one_smul])
  rw [sub_add_cancel,pow_one] at he
  rw [he,← hκ,← mul_assoc,Units.mul_inv,one_mul]

/-- A double point is represented by two copies of the same label. -/
def twoPoints (pt₁ : E₁ → Z₁) (v : E₁ × E₁) : Z₁ := pt₁ v.1 + pt₁ v.2

/-- The two geometric points of each fiber of the degree-two maps.
For the fibers indexed by quadratic points the two labels are
prescribed by the involution. -/
structure Fibers (D : Data T Γ X I R) (emb : Γ →+ E₁) (pt₁ : E₁ → Z₁) where
  center : Bool → Γ
  trace : ∀ j, D.tr (center j) = D.b j
  infinity : X
  points : Bool → X → E₁ × E₁
  labels : ∀ j t, twoPoints pt₁ (points j (D.label j t)) =
    pt₁ (emb (t-center j)) + pt₁ (emb (D.partner j t-center j))

namespace Fibers

variable {emb : Γ →+ E₁} (P : Fibers D emb pt₁)

def fiber (j : Bool) (x : X) := twoPoints pt₁ (P.points j x)

def poles (j : Bool) := P.fiber j P.infinity

def shiftedPoles (j : Bool) :=
  let v := P.points j P.infinity
  pt₁ (v.1-emb D.A) + pt₁ (v.2-emb D.A)

def pairDiv (j : Bool) (a : T) (i : I) :=
  pt₁ (emb ((D.pair a i).1 - P.center j)) + pt₁ (emb ((D.pair a i).2 - P.center j))

def sectionDiv (j : Bool) (a : T) (i k : I) :=
  P.pairDiv j (D.b j - a) i + P.pairDiv j (D.b j + a) k

def circleDiv [Fintype X] (j : Bool) (a : T) (i k : I) :=
  ∑ x : X, D.mult j a i k x • P.fiber j x

/-- Divisor before adjoining the coefficient conjugate, for the
Frobenius graph restriction of the plane equation. -/
def graph [Fintype X] (q : ℕ) (j : Bool) (a : T) (i k : I) :=
  P.circleDiv j a i k - (q+1) • P.poles j

/-- Divisor of the same plane equation on the embedded curve. -/
def plane (j : Bool) (a : T) (i k : I) :=
  P.sectionDiv j a i k - P.poles j - P.shiftedPoles j

end Fibers

/-- Two divisors become principal over the base after adjoining
coefficient conjugates. The corresponding norm evaluations agree. -/
def Compared (conjugate : Z₁ → Z₁) (div₁ : F₁ → Z₁) (normEval : F₁ → K) (A B : Z₁) : Prop :=
  ∃ f g, div₁ f = A + conjugate A ∧ div₁ g = B + conjugate B ∧ normEval f = normEval g

/-- It suffices to compare values before conjugation on the individual
lifts, as well as the analogous values for the conjugate equations.
The geometric values may live in a larger multiplicative group. -/
theorem Compared.of_values {Y K' F₂ : Type*} [Fintype Y] [CommMonoid K']
    (ι : K → K') (hi : Function.Injective ι)
    (norm : F₂ → F₁) (div₂ : F₂ → Z₁) (value barValue : F₂ → Y → K')
    (hd : ∀ f, div₁ (norm f) = div₂ f + conjugate (div₂ f))
    (he : ∀ f, ι (normEval (norm f)) = ∏ y, value f y * barValue f y)
    {A B : Z₁} (f g : F₂) (hf : div₂ f = A) (hg : div₂ g = B)
    (hv : ∀ y, value f y = value g y) (hb : ∀ y, barValue f y = barValue g y) :
    Compared conjugate div₁ normEval A B := by
  refine ⟨norm f,norm g,by rw [hd,hf],by rw [hd,hg],hi ?_⟩
  rw [he,he]
  exact Finset.prod_congr rfl fun y _ => by rw [hv,hb]

theorem compared_weight (h₂ : IsUnit (2:R)) {A A' : Z₁}
    (hc : Compared conjugate div₁ normEval A A') : B.W₁ A = B.W₁ A' := by
  obtain ⟨f,g,hf,hg,he⟩ := hc
  have hw : B.W₁ (div₁ f) = B.W₁ (div₁ g) := by rw [B.hnorm,B.hnorm,he]
  rw [hf,hg,map_add,map_add,B.hconj,B.hconj,← two_mul,← two_mul] at hw
  exact h₂.mul_left_cancel hw


variable (P : Fibers D H.emb pt₁)

/-- A fiber at infinity contributes two points with multiplicity,
just like any other fiber. -/
theorem shifted_poles (hκ : κ.val = (q:R)) (j : Bool) :
    B.W₁ (P.shiftedPoles j) = (q:R) * B.W₁ (P.poles j) := by
  simp only [Fibers.shiftedPoles,Fibers.poles,Fibers.fiber,twoPoints,map_add,
    neg_marked B H hκ,mul_add]

/-- The auxiliary variables are the weighted pullbacks of the points
of the projective line, with one scalar for the whole pencil. -/
def auxiliary (u : Rˣ) (j : Bool) (x : X) : R :=
  (u.val * (D.χ (P.center j)).val) * B.W₁ (P.fiber j x)

theorem fiber_row (h : D.Valid q u) (j : Bool) (t : Γ) :
    auxiliary B H P u j (D.label j t) =
      D.theta (scalar (compatible B H) u) j t +
      D.theta (scalar (compatible B H) u) j (D.partner j t) := by
  rw [auxiliary,Fibers.fiber,P.labels,map_add,mul_add,
    theta_eq h _ _ (P.trace j),theta_eq h _ _ (P.trace j)]
  rfl

theorem pair_value (h : D.Valid q u) (j : Bool) (a : T) (i : I) :
    D.total (scalar (compatible B H) u) j a i =
      (u.val * (D.χ (P.center j)).val) * B.W₁ (P.pairDiv j a i) := by
  rw [Data.total,theta_eq h _ _ (P.trace j),theta_eq h _ _ (P.trace j),
    Fibers.pairDiv,map_add,mul_add]
  rfl

section Rows

variable [Fintype X]

/-- The difference of the pole divisors has zero weight. This also
covers coincidences of section zeros with poles. -/
theorem circle_weight (hκ : κ.val = (q:R)) (h₂ : IsUnit (2:R))
    {j : Bool} {a : T} {i k : I}
    (hc : Compared conjugate div₁ normEval (P.graph q j a i k) (P.plane j a i k)) :
    B.W₁ (P.circleDiv j a i k) = B.W₁ (P.sectionDiv j a i k) := by
  have he := compared_weight B h₂ hc
  rw [Fibers.graph,Fibers.plane,map_sub,map_nsmul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    map_sub,map_sub,shifted_poles B H P hκ,sub_sub] at he
  have hp : B.W₁ (P.poles j) + (q:R)*B.W₁ (P.poles j) =
      ((q:R)+1)*B.W₁ (P.poles j) := by ring
  rw [hp,sub_left_inj] at he
  exact he

theorem circle_row (h : D.Valid q u) (hκ : κ.val = (q:R)) (h₂ : IsUnit (2:R))
    {j : Bool} {a : T} {i k : I}
    (hc : Compared conjugate div₁ normEval (P.graph q j a i k) (P.plane j a i k)) :
    (∑ x, (D.mult j a i k x : R) * auxiliary B H P u j x) =
      D.total (scalar (compatible B H) u) j (D.b j - a) i +
      D.total (scalar (compatible B H) u) j (D.b j + a) k := by
  rw [pair_value B H P h,pair_value B H P h,← mul_add,← map_add,
    ← Fibers.sectionDiv,← circle_weight B H P hκ h₂ hc,
    Fibers.circleDiv,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [auxiliary,map_nsmul,nsmul_eq_mul,mul_left_comm]

/-- The true scalar and point weights solve every row of the matrix. -/
theorem solves (h : D.Valid q u) (hκ : κ.val = (q:R)) (h₂ : IsUnit (2:R))
    (hc : ∀ j a i k, Compared conjugate div₁ normEval (P.graph q j a i k) (P.plane j a i k)) :
    D.Solves (scalar (compatible B H) u) (auxiliary B H P u) :=
  ⟨scalar_even h _,fiber_row B H P h,fun j a i k => circle_row B H P h hκ h₂ (hc j a i k)⟩

end Rows


section Horizontal

variable {A : Type*} [AddCommGroup A] (source : A →+ E) (ψ : A →+ T)

/-- On the anti-rational source the character of the lift is one. -/
theorem on_source (h : D.Valid q u)
    (hl : ∀ x, ∃ t, ν (H.emb t) = source x ∧ D.tr t = -ψ x ∧ D.χ t = 1) (x : A) :
    scalar (compatible B H) u (ψ x) = u.val * B.W (pt (source x)) := by
  obtain ⟨t,hν,ht,hχ⟩ := hl x
  rw [scalar_eq h _ ht,hχ,inv_one,Units.val_one,mul_one,induced,B.hpush,hν]

/-- A horizontal line has two zeros counted with multiplicities, even
at a point of order two. -/
theorem line_value (hπ : ∀ x, π (source x) = -source x) {x : A} {f : F}
    (hf : div f = pt (source x) + pt (-source x) - 2 • pt 0) :
    L (eval f) = 2 * (B.W (pt (source x)) - B.W (pt 0)) := by
  rw [← B.hev,hf,map_sub,map_add,← hπ,B.hfrob,map_nsmul,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem true_value (h : D.Valid q u) (hπ : ∀ x, π (source x) = -source x)
    (hl : ∀ x, ∃ t, ν (H.emb t) = source x ∧ D.tr t = -ψ x ∧ D.χ t = 1)
    {x : A} {f : F} (hf : div f = pt (source x) + pt (-source x) - 2 • pt 0) :
    2 * (u⁻¹).val * (scalar (compatible B H) u (ψ x) - scalar (compatible B H) u 0) =
      L (eval f) := by
  have h0 := on_source B H source ψ h hl 0
  rw [map_zero,map_zero] at h0
  rw [on_source B H source ψ h hl,h0,line_value B source hπ hf]
  calc
    _ = ((u⁻¹).val*u.val) * (2 * (B.W (pt (source x)) - B.W (pt 0))) := by ring
    _ = _ := by rw [Units.inv_mul,one_mul]

/-- Read the logarithm in the symmetric convention of the bridge.
The common scale is the same unit u at every nonzero point. -/
theorem relative (h : D.Valid q u) (hπ : ∀ x, π (source x) = -source x)
    (hl : ∀ x, ∃ t, ν (H.emb t) = source x ∧ D.tr t = -ψ x ∧ D.χ t = 1)
    (target : A → R) (hx : ∀ x, x ≠ 0 → ∃ f,
      div f = pt (source x) + pt (-source x) - 2 • pt 0 ∧ L (eval f) = target x) :
    BinaryHecke.Bridge.Relative ψ (scalar (compatible B H) u) target := by
  refine ⟨u.val,u.isUnit,?_⟩
  intro x hn
  obtain ⟨f,hf,he⟩ := hx x hn
  have h0 := on_source B H source ψ h hl 0
  rw [map_zero,map_zero] at h0
  simp only [BinaryHecke.Residues.pairValue,Function.comp_apply,map_neg,map_zero]
  rw [scalar_even h,on_source B H source ψ h hl,h0,← he,line_value B source hπ hf]
  ring

include B in
theorem exists_solution [Fintype X] (h : D.Valid q u) (hκ : κ.val = (q:R))
    (h₂ : IsUnit (2:R))
    (hc : ∀ j a i k, Compared conjugate div₁ normEval (P.graph q j a i k) (P.plane j a i k))
    (hπ : ∀ x, π (source x) = -source x)
    (hl : ∀ x, ∃ t, ν (H.emb t) = source x ∧ D.tr t = -ψ x ∧ D.χ t = 1)
    (target : A → R) (hx : ∀ x, x ≠ 0 → ∃ f,
      div f = pt (source x) + pt (-source x) - 2 • pt 0 ∧ L (eval f) = target x) :
    ∃ d p, D.Solves d p ∧ BinaryHecke.Bridge.Relative ψ d target :=
  ⟨_,_,solves B H P h hκ h₂ hc,relative B H source ψ h hπ hl target hx⟩

end Horizontal

/-- The finite twist is embedded into the full geometric point group.
Its coordinate field need not contain the fourth extension supporting
the divisors used in the weight construction. -/
theorem of_embedded [Fintype X] {n m : ℕ} {J E' : Type*} [Field J] [AddCommGroup E']
    {C : Data T Γ X I (ZMod m)} {v k : (ZMod m)ˣ}
    (E₀ : BinaryHecke.Elliptic.Data q n E' J)
    (W : BinaryKummer.Projection J (q^n-1) m)
    {ev : F → Jˣ} {normEv : F₁ → Jˣ}
    (B₀ : Laws π π₁ ν Q k pt pt₁ conjugate div div₁ ev normEv
      (fun y => W.log y.val))
    (H₀ : Descent C π₁ ν Q k) (P₀ : Fibers C H₀.emb pt₁)
    (source : E₀.twist →+ E) (ψ : E₀.twist →+ T)
    (h : C.Valid q v) (hκ : k.val = (q:ZMod m))
    (h₂ : IsUnit (2:ZMod m))
    (hc : ∀ j a i l, Compared conjugate div₁ normEv (P₀.graph q j a i l) (P₀.plane j a i l))
    (hπ : ∀ x, π (source x) = -source x)
    (hl : ∀ x, ∃ t, ν (H₀.emb t) = source x ∧ C.tr t = -ψ x ∧ C.χ t = 1)
    (hx : ∀ x : E₀.twist, x ≠ 0 → ∃ f,
      div f = pt (source x) + pt (-source x) - 2 • pt 0 ∧
        (ev f).val = E₀.alpha + E₀.x x.val) :
    ∃ d p, C.Solves d p ∧ BinaryHecke.Bridge.Relative ψ d (BinaryHecke.Bridge.target E₀ W) := by
  refine exists_solution B₀ H₀ P₀ source ψ h hκ h₂ hc hπ hl (BinaryHecke.Bridge.target E₀ W) ?_
  intro x hn
  obtain ⟨f,hf,he⟩ := hx x hn
  exact ⟨f,hf,congrArg W.log he⟩

/-- Specialization to the given elliptic coordinate and any projected
logarithm on the ambient field. The divisor and evaluation hypotheses
on each horizontal line are independent of the projection. -/
theorem of_projection [Fintype X] {n m : ℕ} {J : Type*} [Field J]
    {C : Data T Γ X I (ZMod m)} {v k : (ZMod m)ˣ}
    (E₀ : BinaryHecke.Elliptic.Data q n E J)
    (W : BinaryKummer.Projection J (q^n-1) m)
    {ev : F → Jˣ} {normEv : F₁ → Jˣ}
    (B₀ : Laws E₀.π π₁ ν E₀.Q k pt pt₁ conjugate div div₁ ev normEv
      (fun y => W.log y.val))
    (H₀ : Descent C π₁ ν E₀.Q k) (P₀ : Fibers C H₀.emb pt₁)
    (ψ : E₀.twist →+ T) (h : C.Valid q v) (hκ : k.val = (q:ZMod m))
    (h₂ : IsUnit (2:ZMod m))
    (hc : ∀ j a i l, Compared conjugate div₁ normEv (P₀.graph q j a i l) (P₀.plane j a i l))
    (hl : ∀ x : E₀.twist, ∃ t, ν (H₀.emb t) = x.val ∧ C.tr t = -ψ x ∧ C.χ t = 1)
    (hx : ∀ x : E₀.twist, x ≠ 0 → ∃ f,
      div f = pt x.val + pt (-x.val) - 2 • pt 0 ∧ (ev f).val = E₀.alpha + E₀.x x.val) :
    ∃ d p, C.Solves d p ∧ BinaryHecke.Bridge.Relative ψ d (BinaryHecke.Bridge.target E₀ W) := by
  exact of_embedded E₀ W B₀ H₀ P₀ E₀.twist.subtype ψ h hκ h₂ hc
    (fun x => (E₀.mem_twist x.val).mp x.property) hl hx

end BinaryCircle.Weight
