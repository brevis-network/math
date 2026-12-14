import BinarySecant.ProjectedCost

/-!
# Reading a scalar from the selected column

A scalar query traverses the stored association list up to its first
match. The selected column retains the original key order even without
coverage, a primitive solution, or a nontrivial modulus. Only the
cardinality bound needs the finite-type assumptions.
-/

namespace BinaryCircle.Stream.Cached

open BinaryLog.Linear

variable {m : ℕ} {I J F : Type*} {cols : List I} {u : Column m I}
  {vs : List (Column m I)}

theorem sweep_stored (row : Column m I) (hu : Stored cols u) (hv : StoredList cols vs) :
    Stored cols (sweep row u vs).1 ∧ StoredList cols (sweep row u vs).2 := by
  induction vs generalizing u with
  | nil => exact ⟨hu,hv⟩
  | cons v vs ih =>
    obtain ⟨hv,hvs⟩ := stored_cons.mp hv
    have ha : Stored cols (pair row u v).1 := hu.combine hv _ _
    have hb : Stored cols (pair row u v).2 := hu.combine hv _ _
    obtain ⟨hp,hps⟩ := ih ha hvs
    exact ⟨hp,stored_cons.mpr ⟨hb,hps⟩⟩

theorem update_stored (r : Vec m I) (hv : StoredList cols vs) :
    StoredList cols (update cols r vs) := by
  simp only [update]
  split
  · cases vs with
    | nil => exact hv
    | cons u vs =>
      obtain ⟨hu,hvs⟩ := stored_cons.mp hv
      obtain ⟨hp,hps⟩ := sweep_stored (save cols r) hu hvs
      exact stored_cons.mpr ⟨hp.combine hp _ _,hps⟩
  · exact hv

theorem process_stored (R : J → Vec m I) (hv : StoredList cols vs) (rows : List J) :
    StoredList cols (process R cols vs rows) := by
  induction rows generalizing vs with
  | nil => exact hv
  | cons j js ih => exact ih (update_stored (R j) hv)

variable [DecidableEq F] [DecidableEq I]

theorem pick_stored {cs : List (F ⊕ I)} (xs : List (Column m (F ⊕ I) × I))
    (hs : ∀ x ∈ xs, Stored cs x.1) : Stored cs (pick cs xs).2 := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons x xs ih =>
    rcases x with ⟨v,i⟩
    have hv := hs (v,i) (List.mem_cons_self ..)
    exact patch_stored _ (ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))) hv

/-- The selected column before turning it into the output function. -/
def selectedColumn (R : J → Vec m (F ⊕ I)) (rows : List J) (fs : List F) (ops : List I) :
    Column m (F ⊕ I) :=
  let cs := keys fs ops
  let basis := process R cs (standard m cs) rows
  (pick cs (basis.product ops)).2

theorem selected_stored (R : J → Vec m (F ⊕ I)) (rows : List J) (fs : List F) (ops : List I) :
    Stored (keys fs ops) (selectedColumn R rows fs ops) := by
  apply pick_stored
  rintro ⟨v,i⟩ h
  exact process_stored R (stored_standard _) rows v (List.mem_product.mp h).1

theorem selected_length (R : J → Vec m (F ⊕ I)) (rows : List J) (fs : List F) (ops : List I) :
    (selectedColumn R rows fs ops).entries.length = (keys fs ops).length := by
  obtain ⟨v,h⟩ := selected_stored R rows fs ops
  rw [h,save,List.length_map]

end BinaryCircle.Stream.Cached

namespace BinarySecant.Projected

open BinaryLog.Linear BinaryCircle.Stream

section Scan

variable {α β : Type*} [DecidableEq α]

/-- The value and number of key comparisons in the first-match lookup. -/
def lookupTrace (k : α) : List (α × β) → Option β × ℕ
  | [] => (none,0)
  | (j,b)::xs =>
    if k == j then (some b,1)
    else let t := lookupTrace k xs; (t.1,t.2+1)

theorem lookupTrace_eq (k : α) (xs : List (α × β)) :
    (lookupTrace k xs).1 = xs.lookup k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨j,b⟩
    cases h : k == j <;> simp [lookupTrace, List.lookup_cons,h,ih]

theorem lookupTrace_le (k : α) (xs : List (α × β)) :
    (lookupTrace k xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rcases x with ⟨j,b⟩
    rw [lookupTrace,List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ ih

theorem lookupTrace_read {L : ℕ} (k : α) (v : Column L α) :
    v.read k = (lookupTrace k v.entries).1.getD 0 := by
  rw [lookupTrace_eq]
  rfl

end Scan

variable {T Γ X I J : Type*} {L : ℕ} [AddCommGroup T] [AddCommGroup Γ]
  [DecidableEq T] [DecidableEq X] [DecidableEq J]
  (D : BinaryCircle.Data T Γ X I (ZMod L)) (index : J → T)
  (ts : List T) (gs : List Γ) (xs : List X) (is : List I) (js : List J)

def column : Column L (Cols T X J) :=
  Cached.selectedColumn (matrix D index) (rows ts gs is js) (auxiliary ts xs) js

def lookupCost (i : J) : ℕ :=
  (lookupTrace (.inr i) (column D index ts gs xs is js).entries).2

theorem solve_lookup (i : J) :
    solve D index ts gs xs is js i =
      (lookupTrace (.inr i) (column D index ts gs xs is js).entries).1.getD 0 := by
  exact lookupTrace_read (.inr i) (column D index ts gs xs is js)

theorem column_length :
    (column D index ts gs xs is js).entries.length = (keys (auxiliary ts xs) js).length :=
  Cached.selected_length (matrix D index) _ _ _

theorem lookupCost_le (i : J) :
    lookupCost D index ts gs xs is js i ≤ xs.length + ts.length + js.length := by
  refine (lookupTrace_le (.inr i) (column D index ts gs xs is js).entries).trans ?_
  rw [column_length,keys]
  refine (List.dedup_sublist _).length_le.trans ?_
  simp [BinaryHecke.OddSolve.columns]

theorem lookupCost_bound [Fintype T] [Fintype X] [Fintype J]
    (ht : ∀ t, t ∈ ts) (hx : ∀ x, x ∈ xs) (hj : ∀ j, j ∈ js) {q : ℕ}
    (hq : 8 ≤ q) (hts : ts.length ≤ 2*q) (hjs : js.length ≤ 2*q)
    (hX : Fintype.card X ≤ q^2+1) (i : J) :
    lookupCost D index ts gs xs is js i ≤ 2*q^2 := by
  refine (lookupTrace_le (.inr i) (column D index ts gs xs is js).entries).trans ?_
  rw [column_length,keys_length _ _ (auxiliary_cover ht hx) hj,Fintype.card_sum]
  exact cols_bound ts js ht hj hq hts hjs hX

end BinarySecant.Projected
