import BinaryLog.Eliminate

/-!
# Cached elimination with an affine generating list

There is one homogeneous elimination on the augmented matrix. Its columns
are reused for the particular solution and the translated spanning list.
Each row is materialized before elimination. One dot product per active
column is saved together with that column and is reused at every entry.
-/

namespace BinaryTwo.Cached

open Matrix BinaryLog.Eliminate

variable {K I J : Type*} [Field K] [DecidableEq I] [Fintype I] [DecidableEq K]

/-- Store the row of scalar products before any column is changed. -/
def scores (r : I → K) (vs : List (Column I K)) : List (Column I K × K) :=
  vs.map (fun v => (v,r ⬝ᵥ v.read))

/-- The first nonzero score identifies the pivot, including its scale. -/
def pick (ws : List (Column I K × K)) : I → K :=
  match ws.find? (fun w => decide (w.2 ≠ 0)) with
  | none => 0
  | some w => w.2⁻¹ • w.1.read

theorem pick_scores (r : I → K) (vs : List (Column I K)) :
    pick (scores r vs) = pivot r vs := by
  simp only [pick, scores, List.find?_map, Function.comp_def, pivot]
  cases vs.find? (fun v => decide (r ⬝ᵥ v.read ≠ 0)) <;> rfl

/-- The normalizing factor and the old column are fixed before the
coordinate loop starts. -/
def update (cs : List I) (u : Column I K) (w : Column I K × K) : Column I K :=
  save cs (fun i => w.1.read i - w.2 * u.read i)

def step (cs : List I) (r : I → K) (vs : List (Column I K)) : List (Column I K) :=
  let ws := scores r vs
  let u := save cs (pick ws)
  ws.map (update cs u)

theorem step_eq (cs : List I) (r : I → K) (vs : List (Column I K)) :
    step cs r vs = eliminate cs r vs := by
  rw [step, pick_scores, scores, List.map_map]
  rfl

/-- No access to the original coefficient function occurs after this
list has been constructed. -/
def store (A : Matrix J I K) (cs : List I) (rs : List J) : List (Column I K) :=
  rs.map (fun j => save cs (A j))

def run (cs : List I) : List (Column I K) → List (Column I K)
  | [] => standard K cs
  | r :: rs => step cs r.read (run cs rs)

def cachedKernel (A : Matrix J I K) (cs : List I) (rs : List J) : List (Column I K) :=
  run cs (store A cs rs)

theorem cachedKernel_eq (A : Matrix J I K) {cs : List I} (hc : ∀ i, i ∈ cs) (rs : List J) :
    cachedKernel A cs rs = kernel A cs rs := by
  unfold cachedKernel store
  induction rs with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,run,read_save hc,step_eq,ih,kernel]

omit [DecidableEq K] [DecidableEq I] [Fintype I] in
theorem augmented_cover {cs : List I} (hc : ∀ i, i ∈ cs) :
    ∀ i, i ∈ none :: cs.map some := by
  rintro (_ | i)
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hc i,rfl⟩)

/-- Save a normalized particular solution once. The same operation also
works on a stored augmented kernel from the second interpolation. -/
def particular (cs : List I) (vs : List (Column (Option I) K)) : Column I K :=
  let y := pick (scores (Pi.single none 1) vs)
  save cs (fun i => y (some i))

theorem particular_eq (A : Matrix J I K) (b : J → K)
    {cs : List I} (hc : ∀ i, i ∈ cs) (rs : List J) :
    (particular cs (cachedKernel (augment A b) (none :: cs.map some) rs)).read =
      solve A b rs cs := by
  rw [cachedKernel_eq _ (augmented_cover hc), particular, pick_scores, read_save hc]
  rfl

/-- Make a homogeneous column affine by adding the correct multiple
of the particular solution. The last coordinate becomes one. -/
def affine (cs : List I) (x : Column I K) (v : Column (Option I) K) : Column I K :=
  let c := 1 - v.read none
  save cs (fun i => v.read (some i) + c * x.read i)

/-- Both reads use exactly the same augmented kernel. -/
def generate (cs : List I) (vs : List (Column (Option I) K)) : List (Column I K) :=
  let x := particular cs vs
  x :: vs.map (affine cs x)

def all (A : Matrix J I K) (b : J → K) (cs : List I) (rs : List J) : List (Column I K) :=
  let vs := cachedKernel (augment A b) (none :: cs.map some) rs
  generate cs vs

omit [Fintype I] [DecidableEq K] in
theorem affine_eq {cs : List I} (hc : ∀ i, i ∈ cs)
    (x : Column I K) (v : Column (Option I) K) :
    (affine cs x v).read = (fun i => v.read (some i)) + (1-v.read none) • x.read := by
  rw [affine,read_save hc]
  rfl

theorem all_length (A : Matrix J I K) (b : J → K) {cs : List I}
    (hc : ∀ i, i ∈ cs) (rs : List J) :
    (all A b cs rs).length = cs.length + 2 := by
  simp only [all,generate,List.length_cons,List.length_map,cachedKernel_eq _ (augmented_cover hc),
    kernel_length]

/-- Every entry of the returned list satisfies the original inhomogeneous
system. Conversely its linear span contains the entire affine fiber. -/
theorem all_spec (A : Matrix J I K) (b : J → K) {cs : List I} {rs : List J}
    (hc : ∀ i, i ∈ cs) (hr : ∀ j, j ∈ rs) (hex : ∃ y, A *ᵥ y = b) :
    (∀ v ∈ all A b cs rs, A *ᵥ v.read = b) ∧
    ∀ y, A *ᵥ y = b → y ∈ space (all A b cs rs) := by
  let vs := cachedKernel (augment A b) (none :: cs.map some) rs
  let x := particular cs vs
  have hx : A *ᵥ x.read = b := by
    unfold x vs
    rw [particular_eq A b hc]
    exact solve_correct A b rs cs hr hc hex
  have hvs (z : Option I → K) :
      z ∈ space vs ↔ ∀ j, augment A b j ⬝ᵥ z = 0 := by
    unfold vs
    rw [cachedKernel_eq _ (augmented_cover hc)]
    exact kernel_iff _ hr (augmented_cover hc) z
  have he : all A b cs rs = x :: vs.map (affine cs x) := rfl
  constructor
  · intro v hv
    rw [he] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hx
    obtain ⟨v,hvin,rfl⟩ := List.mem_map.mp hv
    rw [affine_eq hc,mulVec_add,mulVec_smul,hx]
    funext j
    have h := (hvs v.read).mp (read_mem hvin) j
    rw [augment_dot, neg_mul,neg_add_eq_zero] at h
    change A j ⬝ᵥ (fun i => v.read (some i)) + (1-v.read none) * b j = b j
    rw [← h]
    ring
  · intro y hy
    let z := fun i : Option I => i.elim 1 y
    have hz : z ∈ space vs := by
      apply (hvs z).mpr
      intro j
      rw [augment_dot]
      change -b j * 1 + (A *ᵥ y) j = 0
      rw [hy,mul_one,neg_add_cancel]
    let W := space (all A b cs rs)
    have hx' : x.read ∈ W := read_mem (by rw [he]; exact List.mem_cons_self ..)
    refine space_induct (P := fun u => (fun i => u (some i)) ∈ W) hz ?_ W.zero_mem
      (fun _ _ h₁ h₂ => W.add_mem h₁ h₂) (fun c _ h => W.smul_mem c h)
    intro v hv
    have h : (affine cs x v).read ∈ W := by
      apply read_mem
      rw [he]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
    rw [affine_eq hc] at h
    simpa only [add_sub_cancel_right] using W.sub_mem h (W.smul_mem (1-v.read none) hx')

end BinaryTwo.Cached
