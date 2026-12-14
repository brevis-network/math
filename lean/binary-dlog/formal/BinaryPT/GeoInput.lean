import BinaryPT.Field
import BinaryPT.PointCode
import BinaryCircle.FiniteRows

/-!
# Computational interfaces for the finite circle geometry

The input supplies the field operations and two small lists.  The geometric
group is never used as an oracle.  On the output side only finite point
lists and uniformly computable maps on points are exposed.
-/

namespace BinaryPT

open BinaryCircle BinaryHecke BinaryHecke.Model BinaryHermite

variable {I I' : Type} {X : I → Tree} {Y : I' → Tree} {σ : I' → I}

section Choices

variable {T Γ : I → Type}
  [∀ i, AddCommGroup (T i)] [∀ i, AddCommGroup (Γ i)]
  [∀ i, DecidableEq (T i)] [∀ i, DecidableEq (Γ i)]
  [∀ i, Pack (T i)] [∀ i, Pack (Γ i)]

/-- Finite lists and queries used in the two translated pencils. -/
structure PChoices (X : I → Tree) (B : ∀ i, PointChoices (T i) (Γ i))
    (q : I → ℕ) : Prop where
  zero : P X (fun i => (0 : T i))
  add : PF₂ X (fun i (u v : T i) => u + v)
  sub : PF₂ X (fun i (u v : T i) => u - v)
  neg : PF X (fun i (u : T i) => -u)
  marked : P X (fun i => (B i).marked)
  images : P X (fun i => (B i).images)
  scalar : P X (fun i => (B i).scalar)
  quadratic : P X (fun i => (B i).quadratic)
  incl : PF X (fun i => ⇑(B i).geometry.ι)
  sigma : PF X (fun i => ⇑(B i).geometry.σ)
  tr : PF X (fun i => ⇑(B i).geometry.tr)
  representative : PF X (fun i => (B i).representative)
  center : PF X (fun i => (B i).center)
  half : PF X (fun i => (B i).half)
  divisor : PF₂ X (fun i => (B i).divisor (q i))
  partner : PF₂ X (fun i j z => (B i).geometry.ι ((B i).representative j) + (B i).marked - z)

theorem PChoices.pull {B : ∀ i, PointChoices (T i) (Γ i)} {q : I → ℕ}
    (h : PChoices X B q) (s : Sub X Y σ) :
    PChoices Y (fun i => B (σ i)) (fun i => q (σ i)) where
  zero := h.zero.pull s
  add := fun {_ _ _} t {_ _} hx hy => h.add (s.trans t) hx hy
  sub := fun {_ _ _} t {_ _} hx hy => h.sub (s.trans t) hx hy
  neg := fun {_ _ _} t {_} hx => h.neg (s.trans t) hx
  marked := h.marked.pull s
  images := h.images.pull s
  scalar := h.scalar.pull s
  quadratic := h.quadratic.pull s
  incl := fun {_ _ _} t {_} hx => h.incl (s.trans t) hx
  sigma := fun {_ _ _} t {_} hx => h.sigma (s.trans t) hx
  tr := fun {_ _ _} t {_} hx => h.tr (s.trans t) hx
  representative := fun {_ _ _} t {_} hx => h.representative (s.trans t) hx
  center := fun {_ _ _} t {_} hx => h.center (s.trans t) hx
  half := fun {_ _ _} t {_} hx => h.half (s.trans t) hx
  divisor := fun {_ _ _} t {_ _} hx hy => h.divisor (s.trans t) hx hy
  partner := fun {_ _ _} t {_ _} hx hy => h.partner (s.trans t) hx hy

end Choices

variable {k K J : I → Type}
  [∀ i, Field (k i)] [∀ i, Field (K i)] [∀ i, Field (J i)]
  [∀ i, Algebra (k i) (K i)] [∀ i, Algebra (k i) (J i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (J i)]
  [∀ i, CharP (k i) 2] [∀ i, CharP (J i) 2]
  [∀ i, Fintype (k i)] [∀ i, Fintype (J i)]
  [∀ i, Pack (k i)] [∀ i, Pack (K i)] [∀ i, Pack (J i)]
  {A C C₁ : ∀ i, k i} {q d : I → ℕ}

/-- Computational data available after selecting the curve and the Lang point.
The compatibility of its coordinates and Frobenius is a semantic identity. -/
structure PGeoInput (X : I → Tree)
    (base : ∀ i, k i ≃ Fin (q i)) (enc : ∀ i, J i ≃ Fin ((q i)^2))
    (ι : ∀ i, J i →+* K i)
    (D : ∀ i, Elliptic.Data (q i) (d i) (Point (K i) (A i) (C i)) (K i)) : Prop where
  smallField : PField X k
  quadraticField : PField X J
  ambientField : PField X K
  baseAmbient : PF X (fun i => ⇑(algebraMap (k i) (K i)))
  baseQuadratic : PF X (fun i => ⇑(algebraMap (k i) (J i)))
  quadraticAmbient : PF X (fun i => ⇑(ι i))
  baseList : P X (fun i => BinaryLog.Search.elements (base i))
  quadraticList : P X (fun i => BinaryLog.Search.elements (enc i))
  size : P X q
  degree : P X d
  smallSize : Small X q
  smallDegree : Small X d
  coeffA : P X A
  coeffC : P X C
  kernel : P X (fun i => (D i).Q)
  lang : P X (fun i => (D i).P)
  coord : ∀ i, (D i).x = Model.x
  frob : ∀ i, (D i).π = Model.π (K i) (A i) (C i)

/-- The finite labels with a computable quotient coefficient. The last query
is an ordinary integer in the range of the coset search. -/
structure PGeometry (X : I → Tree)
    (base : ∀ i, k i ≃ Fin (q i)) (enc : ∀ i, J i ≃ Fin ((q i)^2))
    (ι : ∀ i, J i →+* K i)
    (D : ∀ i, Elliptic.Data (q i) (d i) (Point (K i) (A i) (C i)) (K i))
    (hc : ∀ i, C i ≠ 0) (hc₁ : ∀ i, C₁ i ≠ 0)
    (hk : ∀ i, Fintype.card (k i) = q i)
    (hJ : ∀ i, Fintype.card (J i) = (q i)^2) : Prop where
  input : PGeoInput X base enc ι D
  coeff : P X C₁
  choices : PChoices X (fun i => NuImages.choices (base i) (enc i) (ι i)
    (D i) (hc i) (hc₁ i) (hk i) (hJ i)) q
  map : PF X (fun i => NuImages.map (enc i) (ι i) (D i) (hc₁ i) (hk i))
  projective : P X (fun i => NuLabels.projective (enc i))
  indices : P X (fun i => List.finRange (q i + 1))
  classIndex : PF X (fun i z =>
    let B := NuImages.choices (base i) (enc i) (ι i) (D i) (hc i) (hc₁ i) (hk i) (hJ i)
    NuCompute.classIndex (d i) B.images B.marked (z - B.geometry.σ z))

variable {base : ∀ i, k i ≃ Fin (q i)} {enc : ∀ i, J i ≃ Fin ((q i)^2)}
  {ι : ∀ i, J i →+* K i}
  {D : ∀ i, Elliptic.Data (q i) (d i) (Point (K i) (A i) (C i)) (K i)}
  {hc : ∀ i, C i ≠ 0} {hc₁ : ∀ i, C₁ i ≠ 0}
  {hk : ∀ i, Fintype.card (k i) = q i} {hJ : ∀ i, Fintype.card (J i) = (q i)^2}

omit [∀ i, DecidableEq (J i)] [∀ i, CharP (k i) 2] [∀ i, CharP (J i) 2]
  [∀ i, Fintype (J i)] in
theorem PGeoInput.pull (h : PGeoInput X base enc ι D) (s : Sub X Y σ) :
    PGeoInput Y (fun i => base (σ i)) (fun i => enc (σ i))
      (fun i => ι (σ i)) (fun i => D (σ i)) where
  smallField := h.smallField.pull s
  quadraticField := h.quadraticField.pull s
  ambientField := h.ambientField.pull s
  baseAmbient := fun {_ _ _} t {_} hx => h.baseAmbient (s.trans t) hx
  baseQuadratic := fun {_ _ _} t {_} hx => h.baseQuadratic (s.trans t) hx
  quadraticAmbient := fun {_ _ _} t {_} hx => h.quadraticAmbient (s.trans t) hx
  baseList := h.baseList.pull s
  quadraticList := h.quadraticList.pull s
  size := h.size.pull s
  degree := h.degree.pull s
  smallSize := h.smallSize.pull s
  smallDegree := h.smallDegree.pull s
  coeffA := h.coeffA.pull s
  coeffC := h.coeffC.pull s
  kernel := h.kernel.pull s
  lang := h.lang.pull s
  coord i := h.coord (σ i)
  frob i := h.frob (σ i)

theorem PGeometry.pull (h : PGeometry X base enc ι D hc hc₁ hk hJ) (s : Sub X Y σ) :
    PGeometry Y (fun i => base (σ i)) (fun i => enc (σ i))
      (fun i => ι (σ i)) (fun i => D (σ i)) (fun i => hc (σ i))
      (fun i => hc₁ (σ i)) (fun i => hk (σ i)) (fun i => hJ (σ i)) where
  input := h.input.pull s
  coeff := h.coeff.pull s
  choices := h.choices.pull s
  map := fun {_ _ _} t {_} hx => h.map (s.trans t) hx
  projective := h.projective.pull s
  indices := h.indices.pull s
  classIndex := fun {_ _ _} t {_} hx => h.classIndex (s.trans t) hx

end BinaryPT
