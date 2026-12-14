import BinaryCircle.Cached
import BinarySecant.Basic

/-!
# The single-chart system with a chosen scalar projection

The auxiliary block contains one projective chart and all scalar
variables. The last block repeats just the entries selected by
`index`. Equality rows tie these copies to the auxiliary block.
The solver seeks a primitive column only on the last block. It does
not require comparison at the origin or outside the chosen indices.
-/

namespace BinarySecant.Projected

open BinaryHecke BinaryKummer.Presentation

variable {T Γ X I J R : Type*}

abbrev BaseRows (T Γ I : Type*) := T ⊕ Γ ⊕ T × I × I
abbrev Rows (T Γ I J : Type*) := BaseRows T Γ I ⊕ J
abbrev Cols (T X J : Type*) := (X ⊕ T) ⊕ J

/-- Auxiliary columns consist of one chart and the full scalar table. -/
def auxiliary (ts : List T) (xs : List X) : List (X ⊕ T) :=
  xs.map Sum.inl ++ ts.map Sum.inr

def baseRows (ts : List T) (gs : List Γ) (is : List I) : List (BaseRows T Γ I) :=
  ts.map Sum.inl ++ gs.map (fun t => Sum.inr (.inl t)) ++
  (ts.product (is.product is)).map (fun a => Sum.inr (.inr a))

def rows (ts : List T) (gs : List Γ) (is : List I) (js : List J) :
    List (Rows T Γ I J) :=
  (baseRows ts gs is).map Sum.inl ++ js.map Sum.inr

theorem auxiliary_cover {ts : List T} {xs : List X}
    (ht : ∀ t, t ∈ ts) (hx : ∀ x, x ∈ xs) : ∀ j, j ∈ auxiliary ts xs :=
  OddSolve.columns_cover hx ht

theorem baseRows_cover {ts : List T} {gs : List Γ} {is : List I}
    (ht : ∀ t, t ∈ ts) (hg : ∀ g, g ∈ gs) (hi : ∀ i, i ∈ is) :
    ∀ r, r ∈ baseRows ts gs is := by
  rintro (t|g|⟨a,i,k⟩)
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht t, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨g, hg g, rfl⟩))
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨(a,i,k),
      List.mem_product.mpr ⟨ht a, List.mem_product.mpr ⟨hi i, hi k⟩⟩,rfl⟩)

theorem rows_cover {ts : List T} {gs : List Γ} {is : List I} {js : List J}
    (ht : ∀ t, t ∈ ts) (hg : ∀ g, g ∈ gs) (hi : ∀ i, i ∈ is) (hj : ∀ j, j ∈ js) :
    ∀ r, r ∈ rows ts gs is js :=
  OddSolve.columns_cover (baseRows_cover ht hg hi) hj

@[simp] theorem auxiliary_length (ts : List T) (xs : List X) :
    (auxiliary ts xs).length = xs.length + ts.length := by simp [auxiliary]

@[simp] theorem rows_length (ts : List T) (gs : List Γ) (is : List I) (js : List J) :
    (rows ts gs is js).length =
      ts.length + gs.length + ts.length*is.length^2 + js.length := by
  simp only [rows, baseRows, List.length_append, List.length_map]
  rw [show (ts.product (is.product is)).length = ts.length * (is.product is).length from
    List.length_product _ _, show (is.product is).length = is.length * is.length from
    List.length_product _ _, sq]

theorem dimensions [Fintype T] [Fintype Γ] [Fintype X] [Fintype I] [Fintype J] :
    Fintype.card (Cols T X J) = Fintype.card X + Fintype.card T + Fintype.card J ∧
    Fintype.card (Rows T Γ I J) = Fintype.card T + Fintype.card Γ +
      Fintype.card T * (Fintype.card I)^2 + Fintype.card J := by
  simp [Cols, Rows, BaseRows, Fintype.card_sum, Fintype.card_prod, sq, Nat.add_assoc]

/-- The selected rows are symmetry, fibers of the true chart and
plane equations on the same chart. -/
def originalRow : BaseRows T Γ I → BinaryCircle.Rows T Γ I
  | .inl a => .inl a
  | .inr (.inl t) => .inr (.inl (true,t))
  | .inr (.inr (a,i,k)) => .inr (.inr (true,a,i,k))

def originalCol : X ⊕ T → BinaryCircle.Cols T X
  | .inl x => .inl (true,x)
  | .inr t => .inr t

def vector (index : J → T) (v : T → R) (p : X → R) : Cols T X J → R :=
  Sum.elim (Sum.elim p v) (v ∘ index)

def scalar (z : Cols T X J → R) (t : T) : R := z (.inl (.inr t))

def chart (z : Cols T X J → R) (x : X) : R := z (.inl (.inl x))

section Algebra

variable [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [DecidableEq T] [DecidableEq X] [DecidableEq J]
  (D : BinaryCircle.Data T Γ X I R) (index : J → T)

/-- Every coordinate comparison is an explicit two-entry equation.
The map index need not be injective. -/
def matrix : Matrix (Rows T Γ I J) (Cols T X J) R := Matrix.of fun r =>
  match r with
  | .inl a => Sum.elim (D.matrix (originalRow a) ∘ originalCol) (fun _ => 0)
  | .inr j => Pi.single (.inr j) 1 - Pi.single (.inl (.inr (index j))) 1

/-- In calculating a row of the chosen chart the other chart can be
padded by zeros. No equation is enforced there. -/
def padded (z : Cols T X J → R) : BinaryCircle.Cols T X → R
  | .inl (true,x) => chart z x
  | .inl (false,_) => 0
  | .inr t => scalar z t

variable [Fintype T] [Fintype X] [Fintype J]

theorem base_dot (z : Cols T X J → R) (a : BaseRows T Γ I) :
    matrix D index (.inl a) ⬝ᵥ z = D.matrix (originalRow a) ⬝ᵥ padded z := by
  simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    matrix, originalCol, padded, chart, scalar]

theorem copy_iff (z : Cols T X J → R) (j : J) :
    matrix D index (.inr j) ⬝ᵥ z = 0 ↔ z (.inr j) = scalar z (index j) := by
  change (Pi.single (.inr j) 1 - Pi.single (.inl (.inr (index j))) 1) ⬝ᵥ z = 0 ↔ _
  rw [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, sub_eq_zero]
  rfl

theorem base_iff (z : Cols T X J → R) :
    (∀ a, matrix D index (.inl a) ⬝ᵥ z = 0) ↔ Single D (scalar z) (chart z) := by
  simp only [base_dot]
  constructor
  · intro h
    refine ⟨fun a => ?_, fun t => ?_, fun a i k => ?_⟩
    · exact (D.symmetry_iff (padded z) a).mp (h (.inl a))
    · exact (D.fiber_iff (padded z) true t).mp (h (.inr (.inl t)))
    · exact (D.circle_iff (padded z) true a i k).mp (h (.inr (.inr (a,i,k))))
  · intro h
    rintro (a|t|⟨a,i,k⟩)
    · exact (D.symmetry_iff (padded z) a).mpr (h.even a)
    · exact (D.fiber_iff (padded z) true t).mpr (h.fiber t)
    · exact (D.circle_iff (padded z) true a i k).mpr (h.circle a i k)

/-- An exact kernel description, including the equality of the output
block with the requested projection. -/
theorem matrix_iff (z : Cols T X J → R) :
    (∀ r, matrix D index r ⬝ᵥ z = 0) ↔
      Single D (scalar z) (chart z) ∧ z ∘ Sum.inr = scalar z ∘ index := by
  constructor
  · intro h
    exact ⟨(base_iff D index z).mp (fun a => h (.inl a)),
      funext (fun j => (copy_iff D index z j).mp (h (.inr j)))⟩
  · rintro ⟨h,he⟩ (a|j)
    · exact (base_iff D index z).mpr h a
    · exact (copy_iff D index z j).mpr (congrFun he j)

theorem vector_iff (v : T → R) (p : X → R) :
    (∀ r, matrix D index r ⬝ᵥ vector index v p = 0) ↔ Single D v p := by
  rw [matrix_iff]
  exact ⟨And.left, fun h => ⟨h, rfl⟩⟩

end Algebra

section Solve

variable {L : ℕ} [AddCommGroup T] [AddCommGroup Γ]
  [DecidableEq T] [DecidableEq X] [DecidableEq J]
  (D : BinaryCircle.Data T Γ X I (ZMod L)) (index : J → T)
  (ts : List T) (gs : List Γ) (xs : List X) (is : List I) (js : List J)

/-- The cached algorithm only reads the selected output coordinates. -/
def solve : J → ZMod L :=
  BinaryCircle.Stream.Cached.solve (matrix D index) (rows ts gs is js) (auxiliary ts xs) js

variable [Fintype T] [Fintype X] [Fintype J]

theorem compatible (hcross : ∀ v p w r, Single D v p → Single D w r →
    OddPairing.Cross (v ∘ index) (w ∘ index)) :
    OddCertified.Compatible (matrix D index) := by
  intro x y hx hy
  obtain ⟨hx, hex⟩ := (matrix_iff D index x).mp hx
  obtain ⟨hy, hey⟩ := (matrix_iff D index y).mp hy
  rw [hex, hey]
  exact hcross _ _ _ _ hx hy

variable [NeZero L] (ht : ∀ t, t ∈ ts) (hg : ∀ g, g ∈ gs) (hx : ∀ x, x ∈ xs)
  (hi : ∀ i, i ∈ is) (hj : ∀ j, j ∈ js) (v : T → ZMod L) (p : X → ZMod L)
  (href : Single D v p) (hprim : Primitive (v ∘ index))

include ht hg hx hi hj href hprim

/-- The projection comes from a solution on one chart, before imposing
any comparison theorem. -/
theorem solve_spec :
    Primitive (solve D index ts gs xs is js) ∧
      ∃ w r, Single D w r ∧ solve D index ts gs xs is js = w ∘ index := by
  rw [solve, BinaryCircle.Stream.Cached.solve_eq (matrix D index)
    (rows ts gs is js) (auxiliary_cover ht hx) hj]
  obtain ⟨_, hsol, hp⟩ := BinaryCircle.Stream.selected_spec
    (matrix D index) (rows ts gs is js) (auxiliary ts xs) js
    (rows_cover ht hg hi hj) (auxiliary_cover ht hx) hj
    (vector index v p) ((vector_iff D index v p).mpr href) hprim
  obtain ⟨hw,he⟩ := (matrix_iff D index _).mp hsol
  exact ⟨hp, _, _, hw, he⟩

/-- All selected values share a single invertible scale modulo the
entire modulus. No condition is used on the off-projection minors. -/
theorem solve_correct (hcross : ∀ v p w r, Single D v p → Single D w r →
    OddPairing.Cross (v ∘ index) (w ∘ index)) :
    ∃ u : ZMod L, IsUnit u ∧ ∀ i, solve D index ts gs xs is js i = u * v (index i) := by
  rw [solve, BinaryCircle.Stream.Cached.solve_eq (matrix D index)
    (rows ts gs is js) (auxiliary_cover ht hx) hj]
  exact BinaryCircle.Stream.solve_correct (matrix D index) (rows ts gs is js)
    (auxiliary ts xs) js (rows_cover ht hg hi hj) (auxiliary_cover ht hx) hj
    (vector index v p) ((vector_iff D index v p).mpr href) hprim (compatible D index hcross)

end Solve

end BinarySecant.Projected
