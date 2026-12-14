import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Eliminating a row over a composite modulus

A list of columns represents its span. The gcd of the modulus and all
row evaluations has a Bézout lift into this span. Subtracting multiples
of the lift clears the row. Its annihilator contributes one extra
column, even if no evaluated entry was a unit.
-/

namespace BinaryLog.Linear

abbrev Vec (m : ℕ) (I : Type*) := I → ZMod m

/-- A materialized column. Saving each new column prevents recursive
re-evaluation of all preceding linear combinations. -/
structure Column (m : ℕ) (I : Type*) where
  entries : List (I × ZMod m)

variable {m : ℕ} {I : Type*}

def save (cols : List I) (x : Vec m I) : Column m I :=
  ⟨cols.map fun i => (i,x i)⟩

variable [DecidableEq I]

def Column.read (v : Column m I) : Vec m I := fun i => (v.entries.lookup i).getD 0

theorem read_save {cols : List I} (hc : ∀ i, i ∈ cols) (x : Vec m I) :
    (save cols x).read = x := by
  funext i
  have hi := hc i
  clear hc
  unfold Column.read save
  induction cols with
  | nil => simp at hi
  | cons j js ih =>
    by_cases he : i = j
    · subst j
      simp
    · have hjs := (List.mem_cons.mp hi).resolve_left he
      simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr he] using ih hjs

/-- Linear combinations of the materialized columns. -/
def space (vs : List (Column m I)) : Submodule (ZMod m) (Vec m I) :=
  Submodule.span (ZMod m) {x | ∃ v ∈ vs, v.read = x}

theorem read_mem {vs : List (Column m I)} {v : Column m I} (hv : v ∈ vs) :
    v.read ∈ space vs := Submodule.subset_span ⟨v,hv,rfl⟩

theorem space_induct {vs : List (Column m I)} {x : Vec m I} {P : Vec m I → Prop}
    (hx : x ∈ space vs) (mem : ∀ v ∈ vs, P v.read) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (a : ZMod m) x, P x → P (a • x)) : P x := by
  refine Submodule.span_induction (p := fun y _ => P y) ?_ zero
    (fun x y _ _ => add x y) (fun a x _ => smul a x) hx
  rintro _ ⟨v,hv,rfl⟩
  exact mem v hv

theorem space_cons (v : Column m I) (vs : List (Column m I)) : space vs ≤ space (v::vs) := by
  apply Submodule.span_mono
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,List.mem_cons_of_mem _ hw,rfl⟩

variable [Fintype I]

/-- Compute the gcd and its lift by extended gcd, starting with `m`. -/
def pivot (cols : List I) (r : Vec m I) : List (Column m I) → ℕ × Column m I
  | [] => (m,save cols 0)
  | v :: vs =>
    let t := pivot cols r vs
    let a := (r ⬝ᵥ v.read).val
    (t.1.gcd a,save cols (((t.1.gcdA a : ℤ) : ZMod m) • t.2.read +
      ((t.1.gcdB a : ℤ) : ZMod m) • v.read))

/-- Specification of the pivot together with the divisibilities needed
to clear every column. -/
structure PivotSpec (r : Vec m I) (vs : List (Column m I)) (d : ℕ) (u : Vec m I) : Prop where
  mem : u ∈ space vs
  value : r ⬝ᵥ u = (d : ZMod m)
  dvd : d ∣ m
  divides : ∀ v ∈ vs, d ∣ (r ⬝ᵥ v.read).val

private theorem bezout_cast [NeZero m] (d : ℕ) (z : ZMod m) :
    ((d.gcdA z.val : ℤ) : ZMod m) * d + ((d.gcdB z.val : ℤ) : ZMod m) * z =
      (d.gcd z.val : ℕ) := by
  have hh := congrArg (fun a : ℤ => (a : ZMod m)) (Nat.gcd_eq_gcd_ab d z.val)
  simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_zmod_val,
    mul_comm (d : ZMod m), mul_comm z] using hh.symm

theorem pivot_spec [NeZero m] {cols : List I} (hc : ∀ i, i ∈ cols)
    (r : Vec m I) (vs : List (Column m I)) :
    PivotSpec r vs (pivot cols r vs).1 (pivot cols r vs).2.read := by
  induction vs with
  | nil =>
    simp only [pivot,read_save hc]
    exact ⟨(space []).zero_mem, by rw [dotProduct_zero,ZMod.natCast_self],dvd_refl _,by simp⟩
  | cons v vs ih =>
    simp only [pivot,read_save hc]
    refine ⟨?_,?_,(Nat.gcd_dvd_left _ _).trans ih.dvd,?_⟩
    · exact (space (v::vs)).add_mem
        ((space (v::vs)).smul_mem _ (space_cons v vs ih.mem))
        ((space (v::vs)).smul_mem _ (read_mem (List.mem_cons_self ..)))
    · rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,ih.value]
      exact bezout_cast _ _
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Nat.gcd_dvd_right _ _
      · exact (Nat.gcd_dvd_left _ _).trans (ih.divides _ hw)

/-- Replace each column by its row-cleared version and include the
annihilator multiple of the pivot. -/
def clearRow (cols : List I) (r : Vec m I) (vs : List (Column m I))
    (d : ℕ) (u : Vec m I) : List (Column m I) :=
  save cols (((m/d : ℕ) : ZMod m) • u) ::
    vs.map fun v => save cols (v.read - ((((r ⬝ᵥ v.read).val/d : ℕ) : ZMod m) • u))

def eliminate (cols : List I) (r : Vec m I) (vs : List (Column m I)) :
    List (Column m I) :=
  let t := pivot cols r vs
  clearRow cols r vs t.1 t.2.read

theorem eliminate_length (cols : List I) (r : Vec m I) (vs : List (Column m I)) :
    (eliminate cols r vs).length = vs.length + 1 := by
  simp [eliminate,clearRow]

end BinaryLog.Linear
