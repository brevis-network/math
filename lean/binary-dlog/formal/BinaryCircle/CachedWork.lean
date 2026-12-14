import BinaryCircle.Cached
import BinaryCircle.Work

/-!
# Charging the stored-row elimination directly

The instrumentation follows the cached tests, pair updates and final
scaling, with column-entry reads, modular products and Euclidean calls
as in `Stream.Work`. A dot-product charge uses the actual zip and its
zero branches. The materialization of an incoming row is separate and
its coefficient requests are counted by `Cached.entries`.
-/

namespace BinaryCircle.Stream.Cached

open BinaryLog.Linear

variable {m : ℕ} {I J F : Type*}

/-- Count a column entry for each aligned pair read, and a modular
product only on the branch with nonzero stored row coefficient. -/
def dotWork (row v : Column m I) : Work :=
  let zs := List.zipWith (fun a _ => if a.2 = 0 then 0 else 1) row.entries v.entries
  ⟨zs.length, zs.sum, 0⟩

/-- One linear combination reads and multiplies both input entries. -/
def combineWork (u v : Column m I) : Work :=
  let c := (u.entries.zip v.entries).length
  ⟨2*c, 2*c, 0⟩

/-- A pair uses two dots, two linear combinations and at most three
Euclidean calls for a gcd and two Bézout coefficients. -/
def pairWork (row u v : Column m I) : Work :=
  ((dotWork row u).add (dotWork row v)).add
    (((combineWork u v).add (combineWork u v)).add ⟨0,0,3⟩)

def sweepWork (row u : Column m I) : List (Column m I) → Work
  | [] => ⟨0,0,0⟩
  | v::vs => (pairWork row u v).add (sweepWork row (pair row u v).1 vs)

def clearWork (row : Column m I) : List (Column m I) → Work
  | [] => ⟨0,0,0⟩
  | u::vs =>
    let v := (sweep row u vs).1
    (sweepWork row u vs).add (((dotWork row v).add (combineWork v v)).add ⟨0,0,1⟩)

/-- The activation test stops at the first nonzero result. -/
def activeWork (row : Column m I) : List (Column m I) → Work
  | [] => ⟨0,0,0⟩
  | v::vs => if dot row v = 0 then (dotWork row v).add (activeWork row vs) else dotWork row v

def stepWork (row : Column m I) (vs : List (Column m I)) : Work :=
  if active row vs then (activeWork row vs).add (clearWork row vs) else activeWork row vs

def rowWork (R : J → Vec m I) (cols : List I) (vs : List (Column m I)) : List J → Work
  | [] => ⟨0,0,0⟩
  | j::js => (stepWork (save cols (R j)) vs).add (rowWork R cols (update cols (R j) vs) js)

section Stored

variable {cols : List I} (r : Vec m I) {u v : Column m I} {vs : List (Column m I)}

theorem combineWork_eq (hu : Stored cols u) (hv : Stored cols v) :
    combineWork u v = ⟨2*cols.length, 2*cols.length, 0⟩ := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  simp [combineWork,save]

theorem dotWork_zip (hv : Stored cols v) :
    dotWork (save cols r) v = ⟨cols.length,hitMultiplications r v,0⟩ := by
  obtain ⟨x,rfl⟩ := hv
  unfold dotWork hitMultiplications save
  have hz : List.zipWith (fun a _ => if a.2 = 0 then 0 else 1)
      (cols.map fun i => (i,r i)) (cols.map fun i => (i,x i)) =
      (cols.map fun i => (i,x i)).map (fun p => if r p.1 = 0 then 0 else 1) := by
    induction cols with
    | nil => rfl
    | cons i is ih =>
      rw [List.map_cons,List.map_cons,List.zipWith_cons_cons,List.map_cons,ih]
  simp only [hz,List.length_map]

variable [DecidableEq I] [Fintype I] (hc : Layout cols)

include hc

theorem dotWork_eq (hv : Stored cols v) :
    dotWork (save cols r) v = ⟨cols.length,(Matrix.locations r).card,0⟩ := by
  rw [dotWork_zip r hv, hit_count hc r hv]

theorem pairWork_eq (hu : Stored cols u) (hv : Stored cols v) :
    pairWork (save cols r) u v =
      ⟨6*cols.length, 2*(Matrix.locations r).card + 4*cols.length, 3⟩ := by
  simp only [pairWork,dotWork_eq r hc hu,dotWork_eq r hc hv,combineWork_eq hu hv,Work.add]
  congr 1 <;> ring

theorem sweepWork_eq (hu : Stored cols u) (hv : StoredList cols vs) :
    sweepWork (save cols r) u vs =
      ⟨6*vs.length*cols.length,
        2*vs.length*(Matrix.locations r).card + 4*vs.length*cols.length, 3*vs.length⟩ := by
  induction vs generalizing u with
  | nil => simp [sweepWork]
  | cons v vs ih =>
    obtain ⟨hv,hvs⟩ := stored_cons.mp hv
    have hp : Stored cols (pair (save cols r) u v).1 := hu.combine hv _ _
    rw [sweepWork,pairWork_eq r hc hu hv,ih hp hvs,List.length_cons]
    unfold Work.add
    congr 1 <;> ring

theorem activeWork_eq (hv : StoredList cols vs) :
    activeWork (save cols r) vs =
      ⟨probes r vs * cols.length, probes r vs * (Matrix.locations r).card, 0⟩ := by
  induction vs with
  | nil => simp [activeWork,probes]
  | cons v vs ih =>
    obtain ⟨hv,hvs⟩ := stored_cons.mp hv
    rw [activeWork,dot_eq r hv,dotWork_eq r hc hv,ih hvs,probes]
    split <;> simp [Work.add,add_mul,add_comm]

variable [NeZero m]

theorem clearWork_eq (hu : Stored cols u) (hv : StoredList cols vs) :
    clearWork (save cols r) (u::vs) =
      ⟨3*(2*vs.length+1)*cols.length,
        (2*vs.length+1)*(Matrix.locations r).card + 2*(2*vs.length+1)*cols.length,
        3*vs.length+1⟩ := by
  have hs : Stored cols (sweep (save cols r) u vs).1 := by
    rw [sweep_eq r hu hv]
    exact (sweep_spec hc r hu hv).1
  simp only [clearWork,sweepWork_eq r hc hu hv,dotWork_eq r hc hs,combineWork_eq hs hs,Work.add]
  congr 1 <;> ring

theorem stepWork_eq (hv : StoredList cols vs) (hl : vs.length = cols.length) :
    stepWork (save cols r) vs = Stream.stepWork r vs := by
  rw [stepWork,active_eq r hv,activeWork_eq r hc hv]
  by_cases ha : Stream.active r vs = true
  · cases vs with
    | nil => simp [Stream.active] at ha
    | cons u vs =>
      obtain ⟨hu,hvs⟩ := stored_cons.mp hv
      simp only [Stream.stepWork,ha,if_true,clearWork_eq r hc hu hvs,Work.add]
      rw [← hl,List.length_cons,Nat.add_sub_cancel]
      congr 1 <;> ring
  · simp only [Stream.stepWork,if_neg ha,hl]

theorem rowWork_eq (R : J → Vec m I) (hv : StoredList cols vs)
    (hl : vs.length = cols.length) (rows : List J) :
    rowWork R cols vs rows = Stream.rowWork R vs rows := by
  induction rows generalizing vs with
  | nil => rfl
  | cons j js ih =>
    rw [rowWork, Stream.rowWork,stepWork_eq _ hc hv hl,update_eq _ hc hv]
    exact congrArg _ (ih (update_spec hc _ hv).1 ((Stream.update_length _ _).trans hl))

end Stored

section Combined

variable [DecidableEq F] [DecidableEq I]

/-- Count the two phases of the cached solver on their actual ordered
states. The final projection uses the same coprime cuts in both solvers. -/
def work (R : J → Vec m (F ⊕ I)) (rows : List J) (fs : List F) (ops : List I) : Work :=
  let cs := keys fs ops
  let vs := standard m cs
  (rowWork R cs vs rows).add (selectionWork cs ((process R cs vs rows).product ops))

theorem work_eq [NeZero m] [Fintype F] [Fintype I]
    (R : J → Vec m (F ⊕ I)) (rows : List J) {fs : List F} {ops : List I}
    (hf : ∀ f, f ∈ fs) (hi : ∀ i, i ∈ ops) :
    work R rows fs ops = Stream.work R rows fs ops := by
  have hc := keys_layout hf hi
  have hl : (standard m (keys fs ops)).length = (keys fs ops).length := by
    rw [standard,List.length_map]
  simp only [work,rowWork_eq hc R (stored_standard _) hl,process_eq R hc (stored_standard _)]
  rfl

end Combined

end BinaryCircle.Stream.Cached
