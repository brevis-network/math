import BinaryLog.LinearKernel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# A determinant-one pair operation on stored columns

For a row pair a,b the column transformation has first column
(v,w) given by extended gcd and second column (-b/g,a/g). The zero
pair uses the identity. The operation works for a composite modulus,
including when no column is a pivot by itself.
-/

namespace BinaryCircle.Stream

open BinaryLog.Linear

variable {m : ℕ} {I : Type*}

/-- The two columns of the integral change of parameters. -/
structure Mix where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def mix (x y : ℕ) : Mix :=
  let g := x.gcd y
  if g = 0 then ⟨1,0,0,1⟩ else
    ⟨x.gcdA y, x.gcdB y, -((y/g : ℕ) : ℤ), ((x/g : ℕ) : ℤ)⟩

/-- The transformation is unimodular over the integers, before
reduction, and sends the two evaluations to their gcd and zero. -/
theorem mix_spec (x y : ℕ) :
    let M := mix x y
    M.a*M.d - M.b*M.c = 1 ∧ M.a*x + M.b*y = (x.gcd y : ℤ) ∧ M.c*x + M.d*y = 0 := by
  by_cases h : x.gcd y = 0
  · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp h
    simp [mix]
  simp only [mix, if_neg h]
  let g := x.gcd y
  have hg : (g : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr h
  have hx : ((x/g : ℕ) : ℤ) * g = x := by
    rw [← Int.natCast_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have hy : ((y/g : ℕ) : ℤ) * g = y := by
    rw [← Int.natCast_mul, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  have he : x.gcdA y * x + x.gcdB y * y = (x.gcd y : ℤ) := by
    rw [Nat.gcd_eq_gcd_ab, mul_comm _ (x : ℤ), mul_comm _ (y : ℤ)]
  refine ⟨mul_right_cancel₀ hg ?_, he, mul_right_cancel₀ hg ?_⟩
  · rw [sub_mul, mul_assoc, hx, mul_assoc, neg_mul, hy, mul_neg, sub_neg_eq_add,
      one_mul, he]
  · rw [add_mul, mul_right_comm _ (x : ℤ), neg_mul, hy, mul_right_comm _ (y : ℤ),
      hx, zero_mul]
    ring

theorem mix_mod [NeZero m] (x y : ZMod m) :
    let M := mix x.val y.val
    (M.a : ZMod m)*M.d - (M.b : ZMod m)*M.c = 1 ∧
    (M.a : ZMod m)*x + (M.b : ZMod m)*y = (x.val.gcd y.val : ℕ) ∧
    (M.c : ZMod m)*x + (M.d : ZMod m)*y = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := mix_spec x.val y.val
  have H := fun {a b : ℤ} (h : a = b) => congrArg (fun z : ℤ => (z : ZMod m)) h
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one] using H h₁
  · simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using H h₂
  · simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      Int.cast_zero] using H h₃

/-- An ordered list of all columns, with no repetition. -/
structure Layout (cols : List I) : Prop where
  cover : ∀ i, i ∈ cols
  nodup : cols.Nodup

/-- All stored columns use the same order, so they can be zipped. -/
def Stored (cols : List I) (v : Column m I) : Prop := ∃ x, v = save cols x

def StoredList (cols : List I) (vs : List (Column m I)) : Prop := ∀ v ∈ vs, Stored cols v

/-- One sequential scan. Zero row entries do not cause modular
multiplications. -/
def hit (r : Vec m I) (v : Column m I) : ZMod m :=
  (v.entries.map fun p => let a := r p.1; if a = 0 then 0 else a * p.2).sum

/-- A single pass over two columns, retaining their common index order. -/
def combine (a b : ZMod m) (u v : Column m I) : Column m I :=
  ⟨List.zipWith (fun x y => (x.1, a*x.2 + b*y.2)) u.entries v.entries⟩

theorem combine_save (cols : List I) (a b : ZMod m) (x y : Vec m I) :
    combine a b (save cols x) (save cols y) = save cols (a • x + b • y) := by
  unfold combine save
  congr 1
  induction cols with
  | nil => rfl
  | cons i is ih => rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, ih]; rfl

/-- One two-column reduction, with all stored entries reduced modulo m. -/
def pivot (r : Vec m I) (u v : Column m I) : Column m I × Column m I :=
  let M := mix (hit r u).val (hit r v).val
  (combine M.a M.b u v, combine M.c M.d u v)

variable {cols : List I} {u v : Column m I}

theorem Stored.combine (hu : Stored cols u) (hv : Stored cols v) (a b : ZMod m) :
    Stored cols (Stream.combine a b u v) := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  exact ⟨_, combine_save cols a b x y⟩

variable [DecidableEq I]

theorem read_combine (hc : Layout cols) (hu : Stored cols u) (hv : Stored cols v)
    (a b : ZMod m) :
    (combine a b u v).read = a • u.read + b • v.read := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  rw [combine_save, read_save hc.cover, read_save hc.cover, read_save hc.cover]

theorem span_cons (v : Column m I) (vs : List (Column m I)) :
    space (v::vs) = (ZMod m) ∙ v.read ⊔ space vs := by
  unfold space
  rw [← Submodule.span_insert]
  congr 1
  ext x
  simp [eq_comm]

theorem span_pair_le {w z : Column m I} {vs : List (Column m I)}
    (a b c d : ZMod m) (hw : w.read = a • u.read + b • v.read)
    (hz : z.read = c • u.read + d • v.read) :
    space (w::z::vs) ≤ space (u::v::vs) := by
  let P := space (u::v::vs)
  have hu : u.read ∈ P := read_mem (List.mem_cons_self ..)
  have hv : v.read ∈ P := read_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [span_cons w, span_cons z, sup_le_iff, sup_le_iff, Submodule.span_singleton_le_iff_mem,
    Submodule.span_singleton_le_iff_mem, hw, hz]
  exact ⟨P.add_mem (P.smul_mem _ hu) (P.smul_mem _ hv),
    P.add_mem (P.smul_mem _ hu) (P.smul_mem _ hv),
    (space_cons v vs).trans (space_cons u _)⟩

theorem span_pair {w z : Column m I} {vs : List (Column m I)}
    (a b c d : ZMod m) (hdet : a*d - b*c = 1)
    (hw : w.read = a • u.read + b • v.read)
    (hz : z.read = c • u.read + d • v.read) :
    space (w::z::vs) = space (u::v::vs) := by
  apply le_antisymm (span_pair_le a b c d hw hz)
  apply span_pair_le d (-b) (-c) a
  · rw [hw, hz]
    calc
      u.read = (a*d-b*c) • u.read := by rw [hdet, one_smul]
      _ = _ := by module
  · rw [hw, hz]
    calc
      v.read = (a*d-b*c) • v.read := by rw [hdet, one_smul]
      _ = _ := by module

variable [Fintype I]

theorem hit_eq (hc : Layout cols) (r : Vec m I) (hu : Stored cols u) :
    hit r u = r ⬝ᵥ u.read := by
  obtain ⟨x,rfl⟩ := hu
  have he : cols.toFinset = Finset.univ := by ext i; simp [hc.cover]
  rw [read_save hc.cover, dotProduct, ← he, List.sum_toFinset _ hc.nodup]
  unfold hit save
  simp only [List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases h : r i = 0 <;> simp [h]

/-- The exact invariants of a two-column update. They concern the
span and do not assume independence of its current generators. -/
theorem pivot_spec [NeZero m] (hc : Layout cols) (r : Vec m I)
    (hu : Stored cols u) (hv : Stored cols v) (vs : List (Column m I)) :
    let p := pivot r u v
    Stored cols p.1 ∧ Stored cols p.2 ∧
    space (p.1::p.2::vs) = space (u::v::vs) ∧
    r ⬝ᵥ p.1.read = ((r ⬝ᵥ u.read).val.gcd (r ⬝ᵥ v.read).val : ℕ) ∧
    r ⬝ᵥ p.2.read = 0 := by
  obtain ⟨hdet, hfirst, hsecond⟩ := mix_mod (r ⬝ᵥ u.read) (r ⬝ᵥ v.read)
  simp only [pivot, hit_eq hc r hu, hit_eq hc r hv]
  refine ⟨hu.combine hv _ _, hu.combine hv _ _, span_pair _ _ _ _ hdet
    (read_combine hc hu hv _ _) (read_combine hc hu hv _ _), ?_, ?_⟩
  · rw [read_combine hc hu hv, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    exact hfirst
  · rw [read_combine hc hu hv, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    exact hsecond

end BinaryCircle.Stream
