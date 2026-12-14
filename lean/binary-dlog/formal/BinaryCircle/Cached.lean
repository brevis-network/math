import BinaryCircle.Stream

/-!
# One materialized row at a time

The coefficient function of a row can involve geometric data. Store it
once in the order of the current columns, then use synchronized scans of
that row with each column. This implementation returns the identical
ordered column list and the identical scalar vector as the row solver.
The rows themselves need not be retained between updates.
-/

namespace BinaryCircle.Stream.Cached

open BinaryLog.Linear

variable {m : ℕ} {I J F : Type*}

/-- Inspect aligned entries and multiply only for nonzero coefficients. -/
def dot (row v : Column m I) : ZMod m :=
  (List.zipWith (fun a b => if a.2 = 0 then 0 else a.2*b.2) row.entries v.entries).sum

/-- Perform one determinant-one column operation with a stored row. -/
def pair (row u v : Column m I) : Column m I × Column m I :=
  let M := mix (dot row u).val (dot row v).val
  (combine M.a M.b u v, combine M.c M.d u v)

def sweep (row u : Column m I) : List (Column m I) → Column m I × List (Column m I)
  | [] => (u, [])
  | v::vs =>
    let p := pair row u v
    let t := sweep row p.1 vs
    (t.1, p.2 :: t.2)

def clear (row : Column m I) : List (Column m I) → List (Column m I)
  | [] => []
  | u::vs =>
    let t := sweep row u vs
    combine (stride (dot row t.1)) 0 t.1 t.1 :: t.2

def active (row : Column m I) (vs : List (Column m I)) : Bool :=
  vs.any fun v => decide (dot row v ≠ 0)

/-- Materialize exactly the incoming row. -/
def update (cols : List I) (r : Vec m I) (vs : List (Column m I)) : List (Column m I) :=
  let row := save cols r
  if active row vs then clear row vs else vs

def process (R : J → Vec m I) (cols : List I) (vs : List (Column m I)) (rows : List J) :
    List (Column m I) :=
  rows.foldl (fun us j => update cols (R j) us) vs

variable {cols : List I} (r : Vec m I) {u v : Column m I} {vs : List (Column m I)}

theorem dot_eq (hv : Stored cols v) : dot (save cols r) v = Stream.hit r v := by
  obtain ⟨x,rfl⟩ := hv
  induction cols with
  | nil => rfl
  | cons i is ih =>
    simp only [dot, save, hit, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih]

theorem pair_eq (hu : Stored cols u) (hv : Stored cols v) :
    pair (save cols r) u v = Stream.pivot r u v := by
  rw [pair, dot_eq r hu, dot_eq r hv]
  rfl

theorem sweep_eq (hu : Stored cols u) (hv : StoredList cols vs) :
    sweep (save cols r) u vs = Stream.sweep r u vs := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨hv,hvs⟩ := stored_cons.mp hv
    have hp : Stored cols (Stream.pivot r u v).1 := hu.combine hv _ _
    simp only [sweep, Stream.sweep, pair_eq r hu hv, ih hp hvs]

theorem active_eq (hv : StoredList cols vs) :
    active (save cols r) vs = Stream.active r vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨hv,hvs⟩ := stored_cons.mp hv
    unfold active Stream.active at ih ⊢
    rw [List.any_cons, List.any_cons, dot_eq r hv, ih hvs]

variable [NeZero m] [DecidableEq I] [Fintype I]

theorem clear_eq (hc : Layout cols) (hv : StoredList cols vs) :
    clear (save cols r) vs = Stream.clear r vs := by
  cases vs with
  | nil => rfl
  | cons u vs =>
    obtain ⟨hu,hvs⟩ := stored_cons.mp hv
    have hp := (sweep_spec hc r hu hvs).1
    simp only [clear, sweep_eq r hu hvs, Stream.clear, Stream.scale, dot_eq r hp]

theorem update_eq (hc : Layout cols) (hv : StoredList cols vs) :
    update cols r vs = Stream.update r vs := by
  simp only [update, active_eq r hv, clear_eq r hc hv, Stream.update]

/-- Equality is proved before projection, for each prefix and even
for a matrix whose projected solution space is not cyclic. -/
theorem process_eq (R : J → Vec m I) (hc : Layout cols) (hv : StoredList cols vs)
    (rows : List J) : process R cols vs rows = Stream.process R vs rows := by
  induction rows generalizing vs with
  | nil => rfl
  | cons j js ih =>
    change process R cols (update cols (R j) vs) js =
      Stream.process R (Stream.update (R j) vs) js
    rw [update_eq _ hc hv]
    exact ih (update_spec hc _ hv).1

omit [NeZero m] [DecidableEq I] [Fintype I] in
/-- The sum of incoming row lengths counts the coefficient requests
in all materializations, including repeated row labels. -/
theorem entries (R : J → Vec m I) (cols : List I) (rows : List J) :
    (rows.map fun j => (save cols (R j)).entries.length).sum = rows.length*cols.length := by
  induction rows with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
    simp [save]

variable [DecidableEq F]

def solve (R : J → Vec m (F ⊕ I)) (rows : List J) (fs : List F) (ops : List I) : Vec m I :=
  let cs := keys fs ops
  let vs := process R cs (standard m cs) rows
  (pick cs (vs.product ops)).2.read ∘ Sum.inr

theorem solve_eq [Fintype F] (R : J → Vec m (F ⊕ I)) (rows : List J)
    {fs : List F} {ops : List I} (hf : ∀ f, f ∈ fs) (hi : ∀ i, i ∈ ops) :
    solve R rows fs ops = Stream.solve R rows fs ops := by
  simp only [solve, process_eq R (keys_layout hf hi) (stored_standard _)]
  rfl

end BinaryCircle.Stream.Cached

namespace BinaryCircle.Data

variable {T Γ X I : Type*} {L : ℕ} [AddCommGroup T] [AddCommGroup Γ]
  [DecidableEq T] [DecidableEq X] (D : Data T Γ X I (ZMod L))
  (ts : List T) (gs : List Γ) (xs : List X) (is : List I)

/-- Each row is computed in column order once, then discarded. -/
def cachedSolve : T → ZMod L :=
  Stream.Cached.solve D.matrix (Matrix.rows ts gs is) (Matrix.copies xs) ts

variable [Fintype T] [Fintype X] [NeZero L]

theorem cachedSolve_eq (ht : ∀ t, t ∈ ts) (hx : ∀ x, x ∈ xs) :
    D.cachedSolve ts gs xs is = D.fastSolve ts gs xs is :=
  Stream.Cached.solve_eq D.matrix _ (Matrix.copies_cover hx) ht

theorem cachedSolve_correct (ht : ∀ t, t ∈ ts) (hg : ∀ g, g ∈ gs)
    (hx : ∀ x, x ∈ xs) (hi : ∀ i, i ∈ is)
    (d : T → ZMod L) (p : Bool → X → ZMod L)
    (hsol : D.Solves d p) (hprim : BinaryKummer.Presentation.Primitive d)
    (hcross : ∀ d p d' p', D.Solves d p → D.Solves d' p' → BinaryHecke.OddPairing.Cross d d') :
    ∃ a : ZMod L, IsUnit a ∧ ∀ t, D.cachedSolve ts gs xs is t = a * d t := by
  rw [D.cachedSolve_eq ts gs xs is ht hx]
  exact D.fastSolve_correct ts gs xs is ht hg hx hi d p hsol hprim hcross

end BinaryCircle.Data
