import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Deterministic elimination over an arbitrary field

Columns are stored as lists of coordinates. For each new row, the first
column with nonzero evaluation is divided by that evaluation. Its multiples
clear the row on every column. If the row is already zero on the current
span the update acts as the identity. A final normalization of the extra
homogeneous coordinate solves any consistent affine system.
-/

namespace BinaryLog.Eliminate

open Matrix

variable {K I J : Type*} [Field K]

structure Column (I K : Type*) where
  entries : List (I × K)

def save (cols : List I) (x : I → K) : Column I K :=
  ⟨cols.map fun i => (i,x i)⟩

variable [DecidableEq I]

def Column.read (v : Column I K) : I → K := fun i => (v.entries.lookup i).getD 0

theorem read_save {cols : List I} (hc : ∀ i, i ∈ cols) (x : I → K) :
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
      simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr he] using ih hjs

def space (vs : List (Column I K)) : Submodule K (I → K) :=
  Submodule.span K {x | ∃ v ∈ vs, v.read = x}

theorem read_mem {vs : List (Column I K)} {v : Column I K} (hv : v ∈ vs) :
    v.read ∈ space vs := Submodule.subset_span ⟨v,hv,rfl⟩

theorem space_induct {vs : List (Column I K)} {x : I → K} {P : (I → K) → Prop}
    (hx : x ∈ space vs) (mem : ∀ v ∈ vs, P v.read) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (a : K) x, P x → P (a • x)) : P x := by
  refine Submodule.span_induction (p := fun y _ => P y) ?_ zero
    (fun x y _ _ => add x y) (fun a x _ => smul a x) hx
  rintro _ ⟨v,hv,rfl⟩
  exact mem v hv

variable [Fintype I] [DecidableEq K]

/-- First nonzero evaluation, normalized to one. A missing pivot
represents a redundant row. -/
def pivot (r : I → K) (vs : List (Column I K)) : I → K :=
  match vs.find? (fun v => decide (r ⬝ᵥ v.read ≠ 0)) with
  | none => 0
  | some v => (r ⬝ᵥ v.read)⁻¹ • v.read

theorem pivot_spec (r : I → K) (vs : List (Column I K)) :
    pivot r vs ∈ space vs ∧
      (r ⬝ᵥ pivot r vs = 1 ∨ ∀ x ∈ space vs, r ⬝ᵥ x = 0) := by
  unfold pivot
  split
  next he =>
    refine ⟨(space vs).zero_mem,Or.inr fun x hx => ?_⟩
    refine space_induct (P := fun z => r ⬝ᵥ z = 0) hx ?_ (dotProduct_zero r) ?_ ?_
    · intro v hv
      have ht := List.find?_eq_none.mp he v hv
      simpa using ht
    · intro y z hy hz
      rw [dotProduct_add,hy,hz,zero_add]
    · intro a y hy
      rw [dotProduct_smul,hy,smul_zero]
  next v he =>
    have ht := List.find?_some he
    have hv : r ⬝ᵥ v.read ≠ 0 := of_decide_eq_true ht
    refine ⟨(space vs).smul_mem _ (read_mem (List.mem_of_find?_eq_some he)),Or.inl ?_⟩
    rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ hv]

def clear (r u x : I → K) : I → K := x - (r ⬝ᵥ x) • u

def eliminate (cols : List I) (r : I → K) (vs : List (Column I K)) :
    List (Column I K) :=
  let u := (save cols (pivot r vs)).read
  vs.map fun v => save cols (clear r u v.read)

variable {cols : List I} {vs : List (Column I K)} {r x : I → K}

private theorem clear_mem (hc : ∀ i, i ∈ cols) (r : I → K) (hx : x ∈ space vs) :
    clear r (pivot r vs) x ∈ space (eliminate cols r vs) := by
  let W := space (eliminate cols r vs)
  refine space_induct (P := fun z => clear r (pivot r vs) z ∈ W) hx ?_ ?_ ?_ ?_
  · intro v hv
    have h : save cols (clear r (pivot r vs) v.read) ∈ eliminate cols r vs := by
      simp only [eliminate,read_save hc]
      exact List.mem_map.mpr ⟨v,hv,rfl⟩
    simpa only [read_save hc] using read_mem h
  · simp only [clear,dotProduct_zero,zero_smul,sub_zero]
    exact W.zero_mem
  · intro y z hy hz
    rw [clear,dotProduct_add,add_smul,add_sub_add_comm]
    exact W.add_mem hy hz
  · intro a y hy
    rw [clear,dotProduct_smul,smul_eq_mul,mul_smul,← smul_sub]
    exact W.smul_mem _ hy

theorem eliminate_iff (hc : ∀ i, i ∈ cols) (r : I → K) (vs : List (Column I K)) (x : I → K) :
    x ∈ space (eliminate cols r vs) ↔ x ∈ space vs ∧ r ⬝ᵥ x = 0 := by
  constructor
  · intro hx
    refine space_induct (P := fun z => z ∈ space vs ∧ r ⬝ᵥ z = 0) hx ?_
      ⟨(space vs).zero_mem,dotProduct_zero _⟩ ?_ ?_
    · intro w hw
      simp only [eliminate,read_save hc] at hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      rw [read_save hc,clear]
      obtain ⟨hu,he⟩ := pivot_spec r vs
      refine ⟨(space vs).sub_mem (read_mem hv) ((space vs).smul_mem _ hu),?_⟩
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
      rcases he with he | he
      · rw [he,mul_one,sub_self]
      · rw [he _ (read_mem hv),zero_mul,sub_zero]
    · rintro y z ⟨hy,hy'⟩ ⟨hz,hz'⟩
      exact ⟨(space vs).add_mem hy hz,by rw [dotProduct_add,hy',hz',zero_add]⟩
    · rintro a y ⟨hy,hy'⟩
      exact ⟨(space vs).smul_mem a hy,by rw [dotProduct_smul,hy',smul_zero]⟩
  · rintro ⟨hx,hz⟩
    simpa only [clear,hz,zero_smul,sub_zero] using clear_mem hc r hx

def standard (K : Type*) [Field K] (cols : List I) : List (Column I K) :=
  cols.map fun i => save cols (Pi.single i 1)

omit [DecidableEq K] in
theorem standard_all (hc : ∀ i, i ∈ cols) (x : I → K) : x ∈ space (standard K cols) := by
  have hsum : x = ∑ i, x i • (Pi.single i 1 : I → K) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hsum]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  have hi : save cols (Pi.single i 1) ∈ standard K cols := List.mem_map.mpr ⟨i,hc i,rfl⟩
  simpa only [read_save hc] using read_mem hi

def kernel (A : Matrix J I K) (cols : List I) : List J → List (Column I K)
  | [] => standard K cols
  | j::js => eliminate cols (A j) (kernel A cols js)

theorem kernel_length (A : Matrix J I K) (cols : List I) (rows : List J) :
    (kernel A cols rows).length = cols.length := by
  induction rows with
  | nil => simp [kernel,standard]
  | cons j js ih => simp [kernel,eliminate,ih]

theorem kernel_iff_list (A : Matrix J I K) (hc : ∀ i, i ∈ cols)
    (rows : List J) (x : I → K) :
    x ∈ space (kernel A cols rows) ↔ ∀ j ∈ rows, A j ⬝ᵥ x = 0 := by
  induction rows with
  | nil => simp [kernel,standard_all hc]
  | cons j js ih =>
    rw [kernel,eliminate_iff hc,ih,List.forall_mem_cons,and_comm]

theorem kernel_iff (A : Matrix J I K) {rows : List J}
    (hr : ∀ j, j ∈ rows) (hc : ∀ i, i ∈ cols) (x : I → K) :
    x ∈ space (kernel A cols rows) ↔ ∀ j, A j ⬝ᵥ x = 0 := by
  rw [kernel_iff_list A hc]
  exact ⟨fun h j => h j (hr j),fun h j _ => h j⟩

def augment (A : Matrix J I K) (b : J → K) : Matrix J (Option I) K :=
  Matrix.of fun j i => i.elim (-b j) (A j)

omit [DecidableEq I] [DecidableEq K] in
theorem augment_dot (A : Matrix J I K) (b : J → K) (j : J) (x : Option I → K) :
    augment A b j ⬝ᵥ x = -b j * x none + A j ⬝ᵥ (fun i => x (some i)) := by
  rw [dotProduct,Fintype.sum_option]
  rfl

/-- The order of rows and columns is explicit. Duplicate indices are
harmless, and the matrix may be rectangular or singular. -/
def solve (A : Matrix J I K) (b : J → K) (rows : List J) (cols : List I) : I → K :=
  let cs := none :: cols.map some
  let y := pivot (Pi.single none 1) (kernel (augment A b) cs rows)
  fun i => y (some i)

theorem solve_correct (A : Matrix J I K) (b : J → K) (rows : List J) (cols : List I)
    (hr : ∀ j, j ∈ rows) (hc : ∀ i, i ∈ cols) (hex : ∃ x, A *ᵥ x = b) :
    A *ᵥ solve A b rows cols = b := by
  let cs := none :: cols.map some
  have hcs : ∀ i, i ∈ cs := by
    rintro (_ | i)
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hc i,rfl⟩)
  let vs := kernel (augment A b) cs rows
  let r : Option I → K := Pi.single none 1
  have hr' (x : Option I → K) : r ⬝ᵥ x = x none := by
    rw [show r = Pi.single none 1 from rfl,single_dotProduct,one_mul]
  obtain ⟨x,hx⟩ := hex
  let z : Option I → K := fun i => i.elim 1 x
  have hz : z ∈ space vs := by
    apply (kernel_iff _ hr hcs _).mpr
    intro j
    rw [augment_dot]
    change -b j * 1 + (A *ᵥ x) j = 0
    rw [hx,mul_one,neg_add_cancel]
  obtain ⟨hy,ht⟩ := pivot_spec r vs
  have hn := ht.resolve_right fun he => one_ne_zero ((hr' z).symm.trans (he z hz))
  rw [hr'] at hn
  funext j
  have h := (kernel_iff _ hr hcs _).mp hy j
  rw [augment_dot,hn,mul_one,neg_add_eq_zero] at h
  exact h.symm

end BinaryLog.Eliminate
