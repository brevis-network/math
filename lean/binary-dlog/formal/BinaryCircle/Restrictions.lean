import BinaryCircle.Quadratic
import BinaryCircle.CoverNonzero

/-!
# Bilinear forms in the geometric function field

Substitution in a fixed form on the two graphs yields units. Their
divisors are supplied as the two geometric section identities. The
coefficient conjugate, the quadratic descent condition and the four
evaluations needed by the comparison are consequences of the field
operations and regular evaluation of the two rational coordinates.
-/

noncomputable section

namespace BinaryCircle.Weight

open FreeAbelianGroup

variable {L J : Type*} [Field L] [Field J] {q : ℕ} {B : Plane.Raw L}

/-- Affine substitution as an element of the geometric function field. -/
def form (ι : L →+* J) (B : Plane.Raw L) (x y : J) : J :=
  ι B.e*x*y + ι B.t*x + ι B.u*y + ι B.f

theorem fixed_compatible (hf : B.star q = B) : B.Compatible q := by
  refine ⟨1,one_ne_zero,?_⟩
  rw [hf]
  ext <;> simp [Plane.Raw.scale]

theorem fixed_bar_twice (hf : B.star q = B) : rawBar q (rawBar q B) = B := by
  change (B.star q).star q = B
  rw [hf,hf]

variable {E E₁ Z K M F F₁ A H : Type*}
  [AddCommGroup E] [AddCommGroup E₁] [AddCommGroup Z]
  [CommGroup K] [CommGroup M] [CommGroup A] [AddCommGroup H] [Fintype H]
  {π : E →+ E} {π₁ : E₁ →+ E₁} {ν : E₁ →+ E} {Q : E}
  {pt : E → Z} {div : F → Z} {div₁ : F₁ → FreeAbelianGroup E₁}
  {eval : F → K} {m : ℕ}
  {κ : H →+ E₁} {S : Source π Q pt div eval q m}
  {C : Cover S π₁ ν of (Divisors.conjugate π₁) div₁ κ A M}

/-- Regularity and evaluation are a relation, so no values are assigned
to poles. An affine point can be read in the multiplicative group as
soon as its value is nonzero. -/
structure Evaluation (G : GeometricFunctions C Jˣ) (inc : M → L) where
  coeff : L →+* J
  act : J →+* J
  action : ∀ z : Jˣ, (G.bar z).val = act z.val
  constant : ∀ x, act (coeff x) = coeff (x^q)
  atPoint : H → J → L → Prop
  scalar : ∀ i x, atPoint i (coeff x) x
  mul : ∀ {i f g x y}, atPoint i f x → atPoint i g y → atPoint i (f*g) (x*y)
  add : ∀ {i f g x y}, atPoint i f x → atPoint i g y → atPoint i (f+g) (x+y)
  zero : ∀ {i x}, atPoint i 0 x → x = 0
  value : ∀ {i} (z : Jˣ) {x}, atPoint i z.val x → x ≠ 0 → inc (G.value z i) = x

variable {G : GeometricFunctions C Jˣ} {inc : M → L}

namespace Evaluation

variable (V : Evaluation G inc)

theorem power {i : H} {f : J} {x : L} (h : V.atPoint i f x) (n : ℕ) :
    V.atPoint i (f^n) (x^n) := by
  induction n with
  | zero => simpa only [pow_zero,map_one] using V.scalar i 1
  | succ n ih => rw [pow_succ,pow_succ]; exact V.mul ih h

theorem form_eval {i : H} {f g : J} {x y : L} (hf : V.atPoint i f x)
    (hg : V.atPoint i g y) (B : Plane.Raw L) :
    V.atPoint i (form V.coeff B f g) (B.eval (some x) (some y)) :=
  V.add (V.add (V.add (V.mul (V.mul (V.scalar i B.e) hf) hg)
    (V.mul (V.scalar i B.t) hf)) (V.mul (V.scalar i B.u) hg)) (V.scalar i B.f)

theorem act_form {f g : J} (hf : V.act f = f) (hg : V.act g = g) (B : Plane.Raw L) :
    V.act (form V.coeff B f g) = form V.coeff (rawBar q B) f g := by
  simp only [form,map_add,map_mul,V.constant,hf,hg,rawBar]

/-- The two coordinate functions have these finite values along the
entire lift orbit. -/
def Reads (f g : J) (X Y : H → Option L) : Prop :=
  ∀ i, ∃ x y : L, X i = some x ∧ Y i = some y ∧ V.atPoint i f x ∧ V.atPoint i g y

theorem read_form {f g : J} {X Y : H → Option L}
    (hr : V.Reads f g X Y) (B : Plane.Raw L) (i : H) :
    V.atPoint i (form V.coeff B f g) (B.eval (X i) (Y i)) := by
  obtain ⟨x,y,hx,hy,hf,hg⟩ := hr i
  rw [hx,hy]
  exact V.form_eval hf hg B

theorem restriction {f g : J} {X Y : H → Option L} {W : FreeAbelianGroup E₁}
    (hf : V.act f = f) (hg : V.act g = g) (hr : V.Reads f g X Y)
    (hs : B.star q = B) (hw : W ∈ fourthDiv π₁ of)
    (hd : ∀ z : Jˣ, z.val = form V.coeff B f g → G.rep z W)
    (hn : ∀ i, B.eval (X i) (Y i) ≠ 0 ∧ (rawBar q B).eval (X i) (Y i) ≠ 0) :
    ∃ z, G.quadratic.divisor z = W ∧ ∀ i,
      inc (G.quadratic.value z i) = B.eval (X i) (Y i) ∧
      inc (G.quadratic.value (G.quadratic.bar z) i) = (rawBar q B).eval (X i) (Y i) := by
  have hu : form V.coeff B f g ≠ 0 := by
    intro h
    have he := V.read_form hr B 0
    rw [h] at he
    exact (hn 0).1 (V.zero he)
  let z := Units.mk0 _ hu
  have hb : (G.bar z).val = form V.coeff (rawBar q B) f g := by
    rw [V.action]
    exact V.act_form hf hg B
  have hz : G.bar (G.bar z) = z := by
    apply Units.ext
    rw [V.action,hb,V.act_form hf hg,fixed_bar_twice hs]
    rfl
  let a : G.Quad := ⟨z,W,hd z rfl,hz,hw⟩
  refine ⟨a,rfl,fun i => ⟨V.value z (V.read_form hr B i) (hn i).1,?_⟩⟩
  apply V.value (G.bar z) _ (hn i).2
  rw [hb]
  exact V.read_form hr _ i

end Evaluation

variable {T Γ X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  {D : Data T Γ X I R} {u : Rˣ} {emb : Γ →+ E₁}
  {V : Evaluation G inc} {P : DoubleCover D emb π₁ L q} {Y : H → E₁}

/-- Rational coordinate functions on the curve, with their values at
the lifts wherever the respective projection is finite. -/
structure Coordinates (V : Evaluation G inc) (P : DoubleCover D emb π₁ L q) (Y : H → E₁) where
  x : Bool → J
  y : Bool → J
  x_fixed : ∀ j, V.act (x j) = x j
  y_fixed : ∀ j, V.act (y j) = y j
  x_read : ∀ j i a, P.proj j (Y i) = some a → V.atPoint i (x j) a
  y_read : ∀ j i b, P.proj j (Y i+emb D.A) = some b → V.atPoint i (y j) b

namespace Coordinates

variable (A₀ : Coordinates V P Y)

theorem reads (h : D.Valid q u) (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t))
    (hy : ∀ i, π₁ (π₁ (π₁ (π₁ (Y i)))) ≠ Y i) (j : Bool) :
    V.Reads (A₀.x j) (A₀.y j) (fun i => P.proj j (Y i)) (fun i => P.proj j (Y i+emb D.A)) := by
  intro i
  obtain ⟨x,y,he⟩ := P.affine_coordinates h hfr j (Y i) (hy i)
  rw [DoubleCover.coordinates,Prod.mk.injEq] at he
  exact ⟨x,y,he.1,he.2,A₀.x_read j i x he.1,A₀.y_read j i y he.2⟩

theorem graph_reads (h : D.Valid q u) (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t))
    (hy : ∀ i, π₁ (π₁ (π₁ (π₁ (Y i)))) ≠ Y i) (j : Bool) :
    V.Reads (A₀.x j) (A₀.x j ^ q) (fun i => P.proj j (Y i))
      (fun i => Plane.frob q (P.proj j (Y i))) := by
  intro i
  obtain ⟨x,_,hx,_,hf,_⟩ := A₀.reads h hfr hy j i
  refine ⟨x,x^q,hx,?_,hf,V.power hf q⟩
  exact congrArg (Plane.frob q) hx

/-- Only the two divisor calculations in the function field remain as
inputs. The affine and multiplicative evaluations follow from the
regularity data, including for the coefficient conjugates. -/
theorem section_data [CharP L 2] [Fintype X]
    (h : D.Valid q u) (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t))
    (hy : ∀ i, π₁ (π₁ (π₁ (π₁ (Y i)))) ≠ Y i) (hs : ∀ i, π₁ (Y i) = Y i + emb D.A)
    (hp : ∃ n : ℕ, q = 2^n)
    (hx : ∀ x, Plane.frob q (Plane.frob q (P.label x)) = P.label x)
    (j : Bool) (a : T) (i k : I) (hB : B.star q = B) (hn : B.Nonzero)
    (hgraph : ∀ z : Jˣ, z.val = form V.coeff B (A₀.x j) (A₀.x j ^ q) →
      G.rep z ((P.fibers of).graph q j a i k))
    (hplane : ∀ z : Jˣ, z.val = form V.coeff B (A₀.x j) (A₀.y j) →
      G.rep z ((P.fibers of).plane j a i k)) :
    SectionData G.quadratic P Y inc j a i k := by
  have nz (w : H) :=
    P.restrictions_ne h hfr j (Y w) (hy w) (hs w) hp (fixed_compatible hB) hn
  obtain ⟨f,hf,hf'⟩ := V.restriction (A₀.x_fixed j) (by rw [map_pow,A₀.x_fixed j])
    (A₀.graph_reads h hfr hy j) hB (P.graph_fourth h hfr of hx j a i k) hgraph
    (fun w => ⟨(nz w).1,(nz w).2.1⟩)
  obtain ⟨g,hg,hg'⟩ := V.restriction (A₀.x_fixed j) (A₀.y_fixed j) (A₀.reads h hfr hy j)
    hB (P.plane_fourth h hfr of j a i k) hplane (fun w => (nz w).2.2)
  exact ⟨B,f,g,hf,hg,hf',hg'⟩

end Coordinates

end BinaryCircle.Weight
