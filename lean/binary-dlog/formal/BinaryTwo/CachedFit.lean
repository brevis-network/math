import BinaryTwo.Cached
import BinaryTwo.Fit

/-!
# One elimination per two-polynomial interpolation

The row parameters are stored as a list before forming the matrix.
There is one table evaluation and one Frobenius power for each sample.
The first call returns a particular solution. The second call reuses
its own augmented kernel to generate all required affine solutions.
-/

namespace BinaryTwo.Cached

open BinaryLog.Eliminate Polynomial Matrix

variable {K : Type*} [Field K] {d s : ℕ} {zs : List K} {Ω : Finset K} {R : K → K}

/-- Four scalars per row, including the right hand side. -/
def parameters (s : ℕ) (zs : List K) (R : K → K) : List (K × K × K × K) :=
  (Fit.rows zs.length).map fun
    | none => (0,0,0,1)
    | some i =>
      let z := zs.get i
      (z^s,z,R z,0)

def augmentedCols (d s : ℕ) : List (Option (Fit.Col d s)) :=
  none :: (Fit.cols d s).map some

theorem augmented_length (d s : ℕ) : (augmentedCols d s).length = 2*(d*s+1)+1 := by
  rw [augmentedCols,List.length_cons,List.length_map,(Fit.lengths _ _ 0).2]

theorem parameters_length (s : ℕ) (zs : List K) (R : K → K) :
    (parameters s zs R).length = zs.length + 1 := by
  rw [parameters,List.length_map,(Fit.lengths 0 s _).1]

/-- Form and save the entire augmented row before any elimination. -/
def materialize (d s : ℕ) (p : K × K × K × K) : Column (Option (Fit.Col d s)) K :=
  save (augmentedCols d s) (fun j => j.elim (-p.2.2.2) (Fit.line d s p.1 p.2.1 p.2.2.1))

def matrixRows (d s : ℕ) (zs : List K) (R : K → K) :
    List (Column (Option (Fit.Col d s)) K) :=
  (parameters s zs R).map (materialize d s)

theorem matrixRows_eq (d s : ℕ) (zs : List K) (R : K → K) :
    matrixRows d s zs R =
      store (augment (Fit.matrix d s zs R) (Fit.rhs zs.length))
        (augmentedCols d s) (Fit.rows zs.length) := by
  rw [matrixRows,parameters,List.map_map,store]
  apply List.map_congr_left
  rintro (_|i) _ <;> rfl

variable [DecidableEq K]

/-- The only elimination call for either output mode. -/
def columns (d s : ℕ) (zs : List K) (R : K → K) :=
  run (augmentedCols d s) (matrixRows d s zs R)

theorem columns_eq (d s : ℕ) (zs : List K) (R : K → K) :
    columns d s zs R =
      cachedKernel (augment (Fit.matrix d s zs R) (Fit.rhs zs.length))
        (augmentedCols d s) (Fit.rows zs.length) := by
  rw [columns,matrixRows_eq,cachedKernel]

/-- The first system returns one solution, materialized before decoding. -/
def fit (d s : ℕ) (zs : List K) (R : K → K) : Pair d s K :=
  let vs := columns d s zs R
  Fit.decode (particular (Fit.cols d s) vs).read

theorem fit_eq (d s : ℕ) (zs : List K) (R : K → K) :
    fit d s zs R = BinaryTwo.fit d s zs R := by
  rw [fit, columns_eq,augmentedCols, particular_eq _ _ Fit.mem_cols]
  rfl

theorem fit_spec (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) (hex : ∃ D A, Fits d s Ω R D A) :
    Fits d s Ω R (toPoly (fit d s zs R)).1 (toPoly (fit d s zs R)).2 := by
  rw [fit_eq]
  exact BinaryTwo.fit_spec hz hex

/-- The second system constructs its particular solution and the whole
affine generating list from the same columns. -/
def family (d s : ℕ) (zs : List K) (R : K → K) : List (Pair d s K) :=
  let vs := columns d s zs R
  (generate (Fit.cols d s) vs).map (fun v => Fit.decode v.read)

theorem family_eq (d s : ℕ) (zs : List K) (R : K → K) :
    family d s zs R =
      (all (Fit.matrix d s zs R) (Fit.rhs zs.length) (Fit.cols d s) (Fit.rows zs.length)).map
        (fun v => Fit.decode v.read) := by
  rw [family, columns_eq, all]
  rfl

theorem family_length (d s : ℕ) (zs : List K) (R : K → K) :
    (family d s zs R).length = 2*(d*s+1)+2 := by
  rw [family_eq,List.length_map,all_length _ _ Fit.mem_cols,(Fit.lengths d s 0).2]

theorem family_spec (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) (hex : ∃ D A, Fits d s Ω R D A) :
    (∀ p ∈ family d s zs R, Fits d s Ω R (toPoly p).1 (toPoly p).2) ∧
    ∀ D A, Fits d s Ω R D A →
      (D,A) ∈ Submodule.span K {z | ∃ p ∈ family d s zs R, toPoly p = z} := by
  let A := Fit.matrix d s zs R
  let b : Fit.Row zs.length → K := Fit.rhs zs.length
  let vs := all A b (Fit.cols d s) (Fit.rows zs.length)
  have he : ∃ x, A *ᵥ x = b := by
    obtain ⟨D,A,hf⟩ := hex
    exact ⟨_, Fit.encoded_solution hz hf⟩
  obtain ⟨hm,hspan⟩ := all_spec A b Fit.mem_cols Fit.mem_rows he
  rw [family_eq]
  constructor
  · intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact (Fit.matrix_iff hz _).mp (hm v hv)
  · intro D P hf
    let y := Fit.encode d s D P
    have hy := hspan y (Fit.encoded_solution hz hf)
    let W := Submodule.span K {z | ∃ p ∈ vs.map (fun v => Fit.decode v.read), toPoly p = z}
    suffices h : toPoly (Fit.decode y) ∈ W from
      (Fit.decode_encode hf.left hf.right) ▸ h
    refine space_induct (P := fun x => toPoly (Fit.decode x) ∈ W) hy ?_ ?_ ?_ ?_
    · intro v hv
      exact Submodule.subset_span ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,rfl⟩
    · rw [Fit.view_zero]
      exact W.zero_mem
    · intro x y hx hy
      rw [Fit.view_add]
      exact W.add_mem hx hy
    · intro a x hx
      rw [Fit.view_smul]
      exact W.smul_mem a hx

end BinaryTwo.Cached
