import BinaryLog.Eliminate

/-!
# The field solver preserves feasible prefixes

Rows are cleared using the first available pivot. If the pivot comes
from a suffix, every earlier column already has zero evaluation and is
unchanged. Thus every prefix evolves exactly as if processed alone.
In particular, if some solution uses only a given prefix, the selected
solution also uses only that prefix. This gives degree minimization by
ordering the unknown coefficients from low degree to high degree.
-/

namespace BinaryLog.Eliminate

open Matrix

variable {K I J : Type*} [Field K] [DecidableEq I] [Fintype I] [DecidableEq K]
  {cols front : List I} {vs ws : List (Column I K)}

/-- If a row is nonzero on the prefix span, the pivot is fixed by that
prefix and remains the first pivot when more columns are added. -/
theorem pivot_prefix (r : I → K) (hp : vs <+: ws)
    (hex : ∃ x ∈ space vs, r ⬝ᵥ x ≠ 0) : pivot r ws = pivot r vs := by
  obtain ⟨tail,rfl⟩ := hp
  have he := (pivot_spec r vs).2
  unfold pivot at he ⊢
  rw [List.find?_append]
  cases h : vs.find? (fun v => decide (r ⬝ᵥ v.read ≠ 0)) with
  | some v => rfl
  | none =>
    obtain ⟨x,hx,hn⟩ := hex
    rw [h] at he
    exact (hn ((he.resolve_left (by simp)) x hx)).elim

theorem eliminate_prefix (cols : List I) (r : I → K) (hp : vs <+: ws) :
    eliminate cols r vs <+: eliminate cols r ws := by
  let f := fun u : I → K => fun v : Column I K =>
    save cols (clear r (save cols u).read v.read)
  have he : vs.map (f (pivot r vs)) = vs.map (f (pivot r ws)) := by
    apply List.map_congr_left
    intro v hv
    by_cases hz : r ⬝ᵥ v.read = 0
    · simp only [f,clear,hz,zero_smul]
    · rw [pivot_prefix r hp ⟨v.read,read_mem hv,hz⟩]
  change vs.map (f (pivot r vs)) <+: ws.map (f (pivot r ws))
  rw [he]
  exact hp.map _

/-- Work over the same storage coordinates, starting with just a prefix
of the standard basis. -/
def restricted (A : Matrix J I K) (cols front : List I) : List J → List (Column I K)
  | [] => front.map fun i => save cols (Pi.single i 1)
  | j::js => eliminate cols (A j) (restricted A cols front js)

theorem restricted_prefix (A : Matrix J I K) (hp : front <+: cols) (rows : List J) :
    restricted A cols front rows <+: kernel A cols rows := by
  induction rows with
  | nil => exact hp.map _
  | cons j js ih => exact eliminate_prefix _ _ ih

omit [DecidableEq K] in
private theorem restricted_start (hc : ∀ i, i ∈ cols) (front : List I) (x : I → K) :
    x ∈ space (front.map fun i => save cols (Pi.single i 1)) ↔
    ∀ i, i ∉ front → x i = 0 := by
  constructor
  · intro hx
    refine space_induct (P := fun y => ∀ i, i ∉ front → y i = 0) hx ?_
      (fun _ _ => rfl) ?_ ?_
    · intro v hv i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [read_save hc,Pi.single_apply,if_neg (fun he : i = j => hi (he.symm ▸ hj))]
    · intro y z hy hz i hi
      rw [Pi.add_apply,hy _ hi,hz _ hi,zero_add]
    · intro a y hy i hi
      rw [Pi.smul_apply,hy _ hi,smul_zero]
  · intro hs
    have hsum : x = ∑ i, x i • (Pi.single i 1 : I → K) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [hsum]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ front
    · apply Submodule.smul_mem
      have hmem : save cols (Pi.single i (1:K)) ∈
          front.map (fun j => save cols (Pi.single j 1)) := List.mem_map.mpr ⟨i,hi,rfl⟩
      simpa only [read_save hc] using read_mem hmem
    · rw [hs i hi,zero_smul]
      exact Submodule.zero_mem _

theorem restricted_iff (A : Matrix J I K) (hc : ∀ i, i ∈ cols)
    (front : List I) (rows : List J) (x : I → K) :
    x ∈ space (restricted A cols front rows) ↔
      (∀ i, i ∉ front → x i = 0) ∧ ∀ j ∈ rows, A j ⬝ᵥ x = 0 := by
  induction rows with
  | nil => simp only [restricted,restricted_start hc,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true]
  | cons j js ih =>
    rw [restricted,eliminate_iff hc,ih,List.forall_mem_cons,and_assoc,and_comm
      (a := ∀ j ∈ js, A j ⬝ᵥ x = 0)]

/-- Any attainable initial segment of coefficient indices also supports
the particular solution selected by `solve`. No rank hypothesis is needed. -/
theorem solve_prefix (A : Matrix J I K) (b : J → K) (rows : List J)
    (cols front : List I) (hc : ∀ i, i ∈ cols) (hp : front <+: cols)
    (hex : ∃ x, A *ᵥ x = b ∧ ∀ i, i ∉ front → x i = 0) :
    ∀ i, i ∉ front → solve A b rows cols i = 0 := by
  let cs := none :: cols.map some
  let fs := none :: front.map some
  let M := augment A b
  let r : Option I → K := Pi.single none 1
  let vs := restricted M cs fs rows
  have hf : fs <+: cs := (List.prefix_cons_inj _).mpr (hp.map _)
  have hcs : ∀ i, i ∈ cs := by
    rintro (_ | i)
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hc i,rfl⟩)
  obtain ⟨x,hx,hs⟩ := hex
  let z : Option I → K := fun i => i.elim 1 x
  have hz : z ∈ space vs := by
    apply (restricted_iff _ hcs _ _ _).mpr
    constructor
    · rintro (_ | i) hi
      · exact (hi (List.mem_cons_self ..)).elim
      · exact hs i (fun hm => hi (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hm,rfl⟩)))
    · intro j _
      unfold M
      rw [augment_dot]
      change -b j * 1 + (A *ᵥ x) j = 0
      rw [hx,mul_one,neg_add_cancel]
  have hn : r ⬝ᵥ z ≠ 0 := by
    rw [show r = Pi.single none 1 from rfl,single_dotProduct,one_mul]
    exact one_ne_zero
  have he := pivot_prefix r (restricted_prefix M hf rows) ⟨z,hz,hn⟩
  have hd := ((restricted_iff M hcs fs rows _).mp (pivot_spec r vs).1).1
  intro i hi
  change pivot r (kernel M cs rows) (some i) = 0
  rw [he]
  exact hd (some i) (by simp [fs,hi])

end BinaryLog.Eliminate
