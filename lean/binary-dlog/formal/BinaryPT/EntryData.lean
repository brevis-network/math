import BinaryPT.Container
import BinaryCircle.Table
import BinarySecant.Active
import BinarySecant.Projected

/-!
# Query interface for the one-chart matrix

Each geometric query takes only the arguments of one entry. The scalar,
quadratic, projective and divisor lists supply the order used by the
cached solver. No representation of the geometry itself is required.
-/

namespace BinaryPT

open BinaryCircle BinaryHecke BinarySecant

variable {I : Type} {K E T Γ U F : I → Type} {n q d : I → ℕ}
  [∀ i, Field (K i)] [∀ i, AddCommGroup (E i)]
  [∀ i, AddCommGroup (T i)] [∀ i, AddCommGroup (Γ i)]
  [∀ i, Pack (E i)] [∀ i, Pack (T i)] [∀ i, Pack (Γ i)]
  [∀ i, Pack (U i)] [∀ i, Pack (F i)]
  {D : ∀ i, Elliptic.Data (q i) (d i) (E i) (K i)}

/-- Computational content of the plan on the selected chart. -/
structure PPlan (X : I → Tree)
    (B : ∀ i, Plan (n i) (D i) (T i) (Γ i) (U i) (F i)) : Prop where
  map : PF X (fun i => (B i).map)
  scalar : P X (fun i => (B i).scalar)
  quadratic : P X (fun i => (B i).quadratic)
  projective : P X (fun i => (B i).projective)
  pair : P X (fun i => (B i).pair)
  zero : P X (fun i => (0 : T i))
  add : PF₂ X (fun i (x y : T i) => x + y)
  neg : PF X (fun i (x : T i) => -x)
  b : P X (fun i => (B i).data.b true)
  tr : PF X (fun i => ⇑(B i).data.tr)
  character : PF X (fun i z => ((B i).data.χ z).val)
  partner : PF X (fun i => (B i).data.partner true)
  divisor : PF₂ X (fun i => (B i).data.pair)
  label : PF X (fun i => (B i).data.label true)
  mult : PF X (fun i (r : T i × F i × F i × U i) =>
    (B i).data.mult true r.1 r.2.1 r.2.2.1 r.2.2.2)

namespace PPlan

variable {X : I → Tree} {B : ∀ i, Plan (n i) (D i) (T i) (Γ i) (U i) (F i)}

theorem pull (h : PPlan X B) {J : Type} {Y : J → Tree} {σ : J → I} (hs : Sub X Y σ) :
    PPlan Y (fun j => B (σ j)) where
  map := fun {_ _ _} ht {_} hx => h.map (hs.trans ht) hx
  scalar := h.scalar.pull hs
  quadratic := h.quadratic.pull hs
  projective := h.projective.pull hs
  pair := h.pair.pull hs
  zero := h.zero.pull hs
  add := fun {_ _ _} ht {_ _} hx hy => h.add (hs.trans ht) hx hy
  neg := fun {_ _ _} ht {_} hx => h.neg (hs.trans ht) hx
  b := h.b.pull hs
  tr := fun {_ _ _} ht {_} hx => h.tr (hs.trans ht) hx
  character := fun {_ _ _} ht {_} hx => h.character (hs.trans ht) hx
  partner := fun {_ _ _} ht {_} hx => h.partner (hs.trans ht) hx
  divisor := fun {_ _ _} ht {_ _} hx hy => h.divisor (hs.trans ht) hx hy
  label := fun {_ _ _} ht {_} hx => h.label (hs.trans ht) hx
  mult := fun {_ _ _} ht {_} hx => h.mult (hs.trans ht) hx

theorem double (h : PPlan X B) {x : ∀ i, T i} (hx : P X x) :
    P X (fun i => (2 : ℕ) • x i) :=
  (h.add (.self X) hx hx).congr fun _ => (two_nsmul _).symm

theorem index (h : PPlan X B) :
    PF X (fun i => BinarySecant.index (T := T i)) := by
  intro J Y σ hs x hx
  exact (h.pull hs).double hx.subtypeVal

end PPlan

end BinaryPT
