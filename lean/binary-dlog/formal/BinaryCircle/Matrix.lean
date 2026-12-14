import BinaryCircle.Basic
import BinaryHecke.OddCertified

/-!
# Homogeneous matrix for the circle equations

The first block of variables has two copies of the projective line.
The second has the scalar table indexed by T. The row types distinguish
symmetry, fibers and ordered pairs of degree-two divisors. Repeated
points are counted each time they occur.
-/

namespace BinaryCircle

open BinaryHecke

variable {T Γ X I R : Type*}

/-- One set of point variables for each representative, and one
scalar variable for each element of the twist group. -/
abbrev Cols (T X : Type*) := (Bool × X) ⊕ T

/-- Ordered divisor choices include the diagonal. -/
abbrev Rows (T Γ I : Type*) := T ⊕ (Bool × Γ) ⊕ (Bool × T × I × I)

namespace Matrix

section Indices

/-- The list for the two copies of a common index set. -/
def copies (xs : List X) : List (Bool × X) := [false,true].product xs

/-- The actual column order used in elimination. -/
def columns (ts : List T) (xs : List X) : List (Cols T X) :=
  OddSolve.columns (copies xs) ts

/-- All rows, in three consecutive blocks. -/
def rows (ts : List T) (gs : List Γ) (is : List I) : List (Rows T Γ I) :=
  ts.map Sum.inl ++
  (copies gs).map (fun t => Sum.inr (Sum.inl t)) ++
  (copies (ts.product (is.product is))).map (fun t => Sum.inr (Sum.inr t))

theorem copies_cover {xs : List X} (hx : ∀ x, x ∈ xs) : ∀ i, i ∈ copies xs := by
  rintro ⟨b,x⟩
  exact List.mem_product.mpr ⟨by cases b <;> simp, hx x⟩

theorem columns_cover {ts : List T} {xs : List X} (ht : ∀ t, t ∈ ts) (hx : ∀ x, x ∈ xs) :
    ∀ i, i ∈ columns ts xs :=
  OddSolve.columns_cover (copies_cover hx) ht

theorem rows_cover {ts : List T} {gs : List Γ} {is : List I}
    (ht : ∀ t, t ∈ ts) (hg : ∀ g, g ∈ gs) (hi : ∀ i, i ∈ is) :
    ∀ r, r ∈ rows ts gs is := by
  have hp : ∀ p, p ∈ ts.product (is.product is) :=
    fun p => List.mem_product.mpr ⟨ht p.1, List.mem_product.mpr ⟨hi p.2.1, hi p.2.2⟩⟩
  rintro (a|u|v)
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨a, ht a, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨u, copies_cover hg u, rfl⟩))
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨v, copies_cover hp v, rfl⟩)

@[simp] theorem copies_length (xs : List X) : (copies xs).length = 2*xs.length :=
  List.length_product [false,true] xs

@[simp] theorem columns_length (ts : List T) (xs : List X) :
    (columns ts xs).length = 2*xs.length + ts.length := by
  simp [columns, OddSolve.columns]

@[simp] theorem rows_length (ts : List T) (gs : List Γ) (is : List I) :
    (rows ts gs is).length = 2*gs.length + 2*ts.length*is.length^2 + ts.length := by
  simp only [rows, List.length_append, List.length_map, copies_length]
  rw [show (ts.product (is.product is)).length = ts.length * (is.product is).length from
    List.length_product _ _, show (is.product is).length = is.length * is.length from
    List.length_product _ _]
  ring

/-- Exact matrix dimensions for arbitrary finite label types. -/
theorem dimensions [Fintype T] [Fintype Γ] [Fintype X] [Fintype I] :
    Fintype.card (Cols T X) = 2*Fintype.card X + Fintype.card T ∧
    Fintype.card (Rows T Γ I) = 2*Fintype.card Γ +
      2*Fintype.card T*(Fintype.card I)^2 + Fintype.card T := by
  simp only [Cols, Rows, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  exact ⟨True.intro, by ring⟩

theorem dimensions_q [Fintype T] [Fintype Γ] [Fintype X] [Fintype I] (q : ℕ)
    (hx : Fintype.card X = q^2+1) (hi : Fintype.card I = q+1) :
    Fintype.card (Cols T X) = 2*(q^2+1) + Fintype.card T ∧
    Fintype.card (Rows T Γ I) = 2*Fintype.card Γ +
      2*Fintype.card T*(q+1)^2 + Fintype.card T := by
  rw [← hx, ← hi]
  exact dimensions

end Indices

/-- Put the function coordinates and the scalar block in the order
expected by the projected solver. -/
def vector (d : T → R) (p : Bool → X → R) : Cols T X → R :=
  Sum.elim (fun z => p z.1 z.2) d

variable [CommRing R]

/-- A row supported on one of the two copies of the projective line.
Only the multiplicity at the queried column is inspected. -/
def pointRow (j : Bool) (f : X → R) : Cols T X → R :=
  Sum.elim (fun z => if j = z.1 then f z.2 else 0) (fun _ => 0)

theorem pointRow_dot [Fintype T] [Fintype X] (j : Bool) (f : X → R) (v : Cols T X → R) :
    pointRow j f ⬝ᵥ v = ∑ x, f x * v (.inl (j,x)) := by
  cases j <;> simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    pointRow]

end Matrix

namespace Data

variable [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [DecidableEq T] [DecidableEq X] (D : Data T Γ X I R)

/-- The entry of θ belonging to the point t. -/
def thetaRow (j : Bool) (t : Γ) : Cols T X → R :=
  Pi.single (.inr (D.b j - D.tr t)) (D.χ t).val

/-- Both entries of a degree-two divisor, including any repeated point. -/
def totalRow (j : Bool) (a : T) (i : I) : Cols T X → R :=
  D.thetaRow j (D.pair a i).1 + D.thetaRow j (D.pair a i).2

/-- The complete homogeneous matrix. Auxiliary point columns precede
the scalar columns. All multiplicities are evaluated in the coefficient
ring and all right-hand sides have been moved to the left. -/
def matrix : _root_.Matrix (Rows T Γ I) (Cols T X) R := _root_.Matrix.of fun r =>
  match r with
  | .inl a => Pi.single (.inr (-a)) 1 - Pi.single (.inr a) 1
  | .inr (.inl (j,t)) =>
      Pi.single (.inl (j,D.label j t)) 1 -
        (D.thetaRow j t + D.thetaRow j (D.partner j t))
  | .inr (.inr (j,a,i,k)) =>
      Matrix.pointRow j (fun x => (D.mult j a i k x : R)) -
        (D.totalRow j (D.b j - a) i + D.totalRow j (D.b j + a) k)

variable [Fintype T] [Fintype X]

theorem thetaRow_dot (j : Bool) (t : Γ) (v : Cols T X → R) :
    D.thetaRow j t ⬝ᵥ v = D.theta (v ∘ Sum.inr) j t := by
  rw [thetaRow, single_dotProduct]
  rfl

theorem totalRow_dot (j : Bool) (a : T) (i : I) (v : Cols T X → R) :
    D.totalRow j a i ⬝ᵥ v = D.total (v ∘ Sum.inr) j a i := by
  rw [totalRow, add_dotProduct, thetaRow_dot, thetaRow_dot, total]

theorem symmetry_iff (v : Cols T X → R) (a : T) :
    D.matrix (.inl a) ⬝ᵥ v = 0 ↔ v (.inr (-a)) = v (.inr a) := by
  change (Pi.single (.inr (-a)) 1 - Pi.single (.inr a) 1) ⬝ᵥ v = 0 ↔ _
  rw [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, sub_eq_zero]

theorem fiber_iff (v : Cols T X → R) (j : Bool) (t : Γ) :
    D.matrix (.inr (.inl (j,t))) ⬝ᵥ v = 0 ↔
      v (.inl (j,D.label j t)) =
        D.theta (v ∘ Sum.inr) j t + D.theta (v ∘ Sum.inr) j (D.partner j t) := by
  change (Pi.single (.inl (j,D.label j t)) 1 -
    (D.thetaRow j t + D.thetaRow j (D.partner j t))) ⬝ᵥ v = 0 ↔ _
  rw [sub_dotProduct, single_dotProduct, one_mul, add_dotProduct, thetaRow_dot,
    thetaRow_dot, sub_eq_zero]

theorem circle_iff (v : Cols T X → R) (j : Bool) (a : T) (i k : I) :
    D.matrix (.inr (.inr (j,a,i,k))) ⬝ᵥ v = 0 ↔
      (∑ x, (D.mult j a i k x : R) * v (.inl (j,x))) =
        D.total (v ∘ Sum.inr) j (D.b j - a) i + D.total (v ∘ Sum.inr) j (D.b j + a) k := by
  change (Matrix.pointRow j (fun x => (D.mult j a i k x : R)) -
    (D.totalRow j (D.b j - a) i + D.totalRow j (D.b j + a) k)) ⬝ᵥ v = 0 ↔ _
  rw [sub_dotProduct, Matrix.pointRow_dot, add_dotProduct, totalRow_dot,
    totalRow_dot, sub_eq_zero]

/-- No equations other than symmetry, fibers and circles are imposed. -/
theorem matrix_iff (v : Cols T X → R) :
    (∀ j, D.matrix j ⬝ᵥ v = 0) ↔
      D.Solves (v ∘ Sum.inr) (fun i x => v (.inl (i,x))) := by
  constructor
  · intro h
    exact ⟨fun a => (D.symmetry_iff v a).mp (h _),
      fun j t => (D.fiber_iff v j t).mp (h _),
      fun j a i k => (D.circle_iff v j a i k).mp (h _)⟩
  · intro h
    rintro (a|⟨j,t⟩|⟨j,a,i,k⟩)
    · exact (D.symmetry_iff v a).mpr (h.even a)
    · exact (D.fiber_iff v j t).mpr (h.fiber j t)
    · exact (D.circle_iff v j a i k).mpr (h.circle j a i k)

theorem vector_iff (d : T → R) (p : Bool → X → R) :
    (∀ j, D.matrix j ⬝ᵥ Matrix.vector d p = 0) ↔ D.Solves d p :=
  D.matrix_iff _

end Data

namespace Data

open BinaryKummer.Presentation

variable {L : ℕ} [AddCommGroup T] [AddCommGroup Γ]
  [DecidableEq T] [DecidableEq X] [Fintype T] [Fintype X]
  (D : Data T Γ X I (ZMod L))

/-- Translate comparison on the scalar projection into the solver's
matrix hypothesis. -/
theorem compatible
    (hcross : ∀ d p d' p', D.Solves d p → D.Solves d' p' → OddPairing.Cross d d') :
    OddCertified.Compatible D.matrix :=
  fun x y hx hy => hcross _ _ _ _ ((D.matrix_iff x).mp hx) ((D.matrix_iff y).mp hy)

variable (ts : List T) (gs : List Γ) (xs : List X) (is : List I)

/-- Compute the full vector and a Bézout row on its scalar block. -/
def run : (Cols T X → ZMod L) × (T → ZMod L) :=
  OddSolve.solve D.matrix (Matrix.rows ts gs is) (Matrix.copies xs) ts

/-- The public table returned by the linear computation. -/
def solve : T → ZMod L := (D.run ts gs xs is).1 ∘ Sum.inr

variable [NeZero L] (ht : ∀ t, t ∈ ts) (hg : ∀ g, g ∈ gs)
  (hx : ∀ x, x ∈ xs) (hi : ∀ i, i ∈ is)
  (d : T → ZMod L) (p : Bool → X → ZMod L)
  (hsol : D.Solves d p) (hprim : Primitive d)
  (hcross : ∀ d p d' p', D.Solves d p → D.Solves d' p' → OddPairing.Cross d d')

include ht hg hx hi hsol hprim

/-- Any primitive reference solution guarantees acceptance without
requiring uniqueness of the auxiliary variables. -/
theorem accepts :
    OddSolve.accepts D.matrix (Matrix.rows ts gs is) (D.run ts gs xs is) = true :=
  OddCertified.accepts D.matrix _ (Matrix.copies xs) ts
    (Matrix.rows_cover ht hg hi) (Matrix.copies_cover hx) ht (Matrix.vector d p)
    ((D.vector_iff d p).mpr hsol) hprim

theorem certificate :
    (D.run ts gs xs is).2 ⬝ᵥ D.solve ts gs xs is = 1 :=
  ((OddSolve.accepts_iff D.matrix _ (Matrix.rows_cover ht hg hi) _).mp
    (D.accepts ts gs xs is ht hg hx hi d p hsol hprim)).2

include hcross

/-- The actual output solves all three families, and its scalar
projection is a unit multiple of the reference solution. -/
theorem run_correct :
    D.Solves (D.solve ts gs xs is) (fun j x => (D.run ts gs xs is).1 (.inl (j,x))) ∧
      ∃ a : ZMod L, IsUnit a ∧ ∀ t, D.solve ts gs xs is t = a * d t := by
  obtain ⟨hy, hu⟩ := OddCertified.solve_correct D.matrix (Matrix.rows ts gs is)
    (Matrix.copies xs) ts (Matrix.rows_cover ht hg hi) (Matrix.copies_cover hx) ht
    (Matrix.vector d p) ((D.vector_iff d p).mpr hsol) hprim (D.compatible hcross)
  exact ⟨(D.matrix_iff _).mp hy, hu⟩

theorem solve_correct :
    ∃ a : ZMod L, IsUnit a ∧ ∀ t, D.solve ts gs xs is t = a * d t :=
  (D.run_correct ts gs xs is ht hg hx hi d p hsol hprim hcross).2

/-- In particular the same unit multiplies every difference from
the origin, including after any fixed normalization. -/
theorem differences {Z : Type*} (φ : Z → T) (c : ZMod L) :
    ∃ a : ZMod L, IsUnit a ∧ ∀ z,
      c * (D.solve ts gs xs is (φ z) - D.solve ts gs xs is 0) = a * (c * (d (φ z) - d 0)) := by
  obtain ⟨a, ha, he⟩ := D.solve_correct ts gs xs is ht hg hx hi d p hsol hprim hcross
  exact ⟨a, ha, fun z => by rw [he, he, ← mul_sub, mul_left_comm]⟩

end Data

end BinaryCircle
