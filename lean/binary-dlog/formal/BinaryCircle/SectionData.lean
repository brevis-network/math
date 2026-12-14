import BinaryCircle.TrueCover
import BinaryCircle.PlaneNormalize

/-!
# Geometric section data for the circle equations

An involution gives the unordered pair in each fiber, including
ramification points with multiplicity two. For a lift Y, the identity
π₁(Y)=Y+R forces agreement of the two bilinear evaluations. This is
applied to the form and to its coefficient conjugate separately.
-/

noncomputable section

namespace BinaryCircle.Weight

variable {T Γ X I R E₁ L : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [AddCommGroup E₁] [Field L] {q : ℕ} {D : Data T Γ X I R}
  {emb : Γ →+ E₁} {π₁ : E₁ →+ E₁}

/-- In the translated variable the involution has sum R*−c_b. -/
def branch (D : Data T Γ X I R) (emb : Γ →+ E₁) (ω : Γ) (j : Bool) :=
  emb (D.ι (D.b j) + D.A - 2 • ω)

/-- The two projections on the geometric quotient. Only labeled
points require a preimage. The full fibers are read from the
involution and the degree-two multiplicity convention. -/
structure DoubleCover (D : Data T Γ X I R) (emb : Γ →+ E₁) (π₁ : E₁ →+ E₁)
    (L : Type*) [Field L] (q : ℕ) where
  center : Bool → Γ
  trace : ∀ j, D.tr (center j) = D.b j
  label : X → Option L
  infinity : X
  infinity_eq : label infinity = none
  proj : Bool → E₁ → Option L
  onto : ∀ j x, ∃ U, proj j U = label x
  fiber_iff : ∀ j U V, proj j U = proj j V ↔
    V = U ∨ V = branch D emb (center j) j - U
  at_label : ∀ j t, proj j (emb (t-center j)) = label (D.label j t)
  frob : ∀ j U, proj j (π₁ U) = Plane.frob q (proj j U)

namespace DoubleCover

variable (P : DoubleCover D emb π₁ L q)

def point (j : Bool) (x : X) := (P.onto j x).choose

theorem point_value (j : Bool) (x : X) : P.proj j (P.point j x) = P.label x :=
  (P.onto j x).choose_spec

def points (j : Bool) (x : X) : E₁ × E₁ :=
  (P.point j x, branch D emb (P.center j) j - P.point j x)

theorem points_value (j : Bool) (x : X) :
    P.proj j (P.points j x).1 = P.label x ∧ P.proj j (P.points j x).2 = P.label x :=
  ⟨P.point_value j x,
    ((P.fiber_iff j (P.point j x) _).mpr (Or.inr rfl)).symm.trans (P.point_value j x)⟩

theorem partner (j : Bool) (t : Γ) :
    emb (D.partner j t - P.center j) =
      branch D emb (P.center j) j - emb (t - P.center j) := by
  rw [branch,← map_sub,Data.partner,two_nsmul]
  congr 1
  abel

/-- Any choice of one preimage produces the same two-point divisor. -/
theorem two_points {Z₁ : Type*} [AddCommGroup Z₁] (pt₁ : E₁ → Z₁)
    (j : Bool) (x : X) {U : E₁} (hu : P.proj j U = P.label x) :
    twoPoints pt₁ (P.points j x) = pt₁ U + pt₁ (branch D emb (P.center j) j - U) := by
  have he := (P.fiber_iff j U _).mp (hu.trans (P.point_value j x).symm)
  simp only [points,twoPoints]
  rcases he with he|he
  · rw [he]
  · rw [he,sub_sub_cancel,add_comm]

def fibers {Z₁ : Type*} [AddCommGroup Z₁] (pt₁ : E₁ → Z₁) : Fibers D emb pt₁ where
  center := P.center
  trace := P.trace
  infinity := P.infinity
  points := P.points
  labels j t := by rw [P.two_points pt₁ j _ (P.at_label j t),P.partner]

theorem branch_fixed {u : Rˣ} (h : D.Valid q u)
    (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t)) (j : Bool) :
    π₁ (branch D emb (P.center j) j) = branch D emb (P.center j) j := by
  have he : D.ι (D.b j) = P.center j + D.σ (P.center j) := by
    rw [← P.trace,D.tr_spec]
  rw [branch,he,hfr,map_sub,map_add,map_add,h.anti,map_nsmul,D.invol]
  congr 1
  simp only [two_nsmul]
  abel

/-- The two preimages of a quadratic projective point belong to the
fourth extension. This includes a coincident pair. -/
theorem fourth_of_fiber (j : Bool) (x : X) (U : E₁)
    (hf : π₁ (branch D emb (P.center j) j) = branch D emb (P.center j) j)
    (hx : Plane.frob q (Plane.frob q (P.label x)) = P.label x)
    (hu : P.proj j U = P.label x) :
    π₁ (π₁ (π₁ (π₁ U))) = U := by
  have he : P.proj j U = P.proj j (π₁ (π₁ U)) := by rw [P.frob,P.frob,hu,hx]
  rcases (P.fiber_iff j _ _).mp he with h|h
  · rw [h,h]
  · rw [h,map_sub,hf,map_sub,hf,h,sub_sub_cancel]

end DoubleCover

/-- Coefficient conjugation leaves the two arguments in the same
order. The star involution used for plane normalization also swaps them. -/
def rawBar (q : ℕ) (B : Plane.Raw L) : Plane.Raw L := ⟨B.e^q,B.t^q,B.u^q,B.f^q⟩

theorem rawBar_eval [CharP L 2] (hp : ∃ n : ℕ, q = 2^n) (B : Plane.Raw L)
    (x y : Option L) :
    (rawBar q B).eval (Plane.frob q x) (Plane.frob q y) = (B.eval x y)^q := by
  cases x <;> cases y <;>
    simp only [Plane.frob,Option.map_none,Option.map_some,rawBar,Plane.Raw.eval,
      Plane.add_pow hp,mul_pow]

variable {E Z Z₁ K M F F₁ F₂ A H : Type*}
  [AddCommGroup E] [AddCommGroup Z] [AddCommGroup Z₁]
  [CommGroup K] [CommGroup M] [CommGroup A] [AddCommGroup H] [Fintype H]
  {π : E →+ E} {ν : E₁ →+ E} {Q : E}
  {pt : E → Z} {pt₁ : E₁ → Z₁} {conjugate : Z₁ → Z₁}
  {div : F → Z} {div₁ : F₁ → Z₁} {eval : F → K} {m : ℕ}
  {κ : H →+ E₁} {S : Source π Q pt div eval q m}
  {C : Cover S π₁ ν pt₁ conjugate div₁ κ A M}
  [Fintype X]

/-- A bilinear section and its two restrictions. The two divisor
identities precede coefficient conjugation. Their values are specified
by substitution into the same form, without assuming they agree. -/
def SectionData (V : QuadraticFunctions C F₂) (P : DoubleCover D emb π₁ L q)
    (Y : H → E₁) (inc : M → L) (j : Bool) (a : T) (i k : I) : Prop :=
  ∃ (B : Plane.Raw L) (f g : F₂),
    V.divisor f = (P.fibers pt₁).graph q j a i k ∧
    V.divisor g = (P.fibers pt₁).plane j a i k ∧
    (∀ y, inc (V.value f y) = B.eval (P.proj j (Y y)) (Plane.frob q (P.proj j (Y y))) ∧
      inc (V.value (V.bar f) y) =
        (rawBar q B).eval (P.proj j (Y y)) (Plane.frob q (P.proj j (Y y)))) ∧
    (∀ y, inc (V.value g y) = B.eval (P.proj j (Y y)) (P.proj j (Y y + emb D.A)) ∧
      inc (V.value (V.bar g) y) =
        (rawBar q B).eval (P.proj j (Y y)) (P.proj j (Y y + emb D.A)))

theorem section_of_data (V : QuadraticFunctions C F₂) (P : DoubleCover D emb π₁ L q)
    (Y : H → E₁) (inc : M → L) (hi : Function.Injective inc)
    (hy : ∀ y, π₁ (Y y) = Y y + emb D.A)
    (j : Bool) (a : T) (i k : I) (h : SectionData V P Y inc j a i k) :
    V.Section ((P.fibers pt₁).graph q j a i k) ((P.fibers pt₁).plane j a i k) := by
  obtain ⟨B,f,g,hf,hg,hgraph,hplane⟩ := h
  exact V.section_of_graph f g hf hg Y (emb D.A) hy (P.proj j) (Plane.frob q)
    (fun _ => P.frob _ _) inc hi B.eval (rawBar q B).eval hgraph hplane

end BinaryCircle.Weight
