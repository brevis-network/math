import BinaryTwo.FitSystem

/-!
# An affine solution and a finite spanning family

The particular solution and the homogeneous generator list come from
deterministic field elimination. Translating each generator by the same
particular solution gives a list consisting entirely of affine solutions.
The list spans every affine solution after conversion to polynomials.
-/

namespace BinaryTwo

open Polynomial Matrix BinaryLog.Eliminate Fit

variable {d s : ℕ} {K : Type*} [Field K] [DecidableEq K]
  {zs : List K} {Ω : Finset K} {R : K → K}

/-- One solution, for the first interpolation. -/
def fit (d s : ℕ) (zs : List K) (R : K → K) : Pair d s K :=
  decode (particular d s zs R)

theorem fit_spec (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) (hex : ∃ D A, Fits d s Ω R D A) :
    Fits d s Ω R (toPoly (fit d s zs R)).1 (toPoly (fit d s zs R)).2 :=
  (matrix_iff hz _).mp (particular_spec hz hex)

/-- A list of solution pairs for the second interpolation. -/
def family (d s : ℕ) (zs : List K) (R : K → K) : List (Pair d s K) :=
  let x := particular d s zs R
  let vs := kernel (matrix d s zs R) (cols d s) (rows zs.length)
  decode x :: vs.map fun v => decode (x+v.read)

theorem fit_mem (d s : ℕ) (zs : List K) (R : K → K) :
    fit d s zs R ∈ family d s zs R := List.mem_cons_self ..

theorem family_length (d s : ℕ) (zs : List K) (R : K → K) :
    (family d s zs R).length = 2*(d*s+1)+1 := by
  simp only [family,List.length_cons,List.length_map,kernel_length,(lengths d s zs.length).2]

theorem family_spec (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) (hex : ∃ D A, Fits d s Ω R D A) :
    (∀ p ∈ family d s zs R, Fits d s Ω R (toPoly p).1 (toPoly p).2) ∧
    ∀ D A, Fits d s Ω R D A →
      (D,A) ∈ Submodule.span K {z | ∃ p ∈ family d s zs R, toPoly p = z} := by
  let M := matrix d s zs R
  let x := particular d s zs R
  let vs := kernel M (cols d s) (rows zs.length)
  have hx : M *ᵥ x = rhs zs.length := particular_spec hz hex
  have hk (y : Col d s → K) : y ∈ space vs ↔ M *ᵥ y = 0 := by
    rw [kernel_iff M mem_rows mem_cols,funext_iff]
    rfl
  have hh : family d s zs R = decode x :: vs.map (fun v => decode (x+v.read)) := rfl
  constructor
  · intro p hp
    rw [hh] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact fit_spec hz hex
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    apply (matrix_iff hz _).mp
    change M *ᵥ (x+v.read) = _
    rw [mulVec_add,hx,(hk _).mp (read_mem hv),add_zero]
  · let W := Submodule.span K {z | ∃ p ∈ family d s zs R, toPoly p = z}
    have hbase : toPoly (decode x) ∈ W :=
      Submodule.subset_span ⟨_,fit_mem d s zs R,rfl⟩
    have hcol (v : Column (Col d s) K) (hv : v ∈ vs) :
        toPoly (decode v.read) ∈ W := by
      have hsum : toPoly (decode (x+v.read)) ∈ W := by
        apply Submodule.subset_span
        exact ⟨_,by rw [hh]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,hv,rfl⟩),rfl⟩
      rw [view_add] at hsum
      simpa only [add_sub_cancel_left] using W.sub_mem hsum hbase
    have hspan (y : Col d s → K) (hy : y ∈ space vs) :
        toPoly (decode y) ∈ W := by
      refine space_induct (P := fun z => toPoly (decode z) ∈ W) hy hcol ?_ ?_ ?_
      · rw [view_zero]
        exact W.zero_mem
      · intro a b ha hb
        rw [view_add]
        exact W.add_mem ha hb
      · intro a z hz'
        rw [view_smul]
        exact W.smul_mem a hz'
    intro D A hd
    let y := encode d s D A
    have hy : M *ᵥ y = rhs zs.length := encoded_solution hz hd
    have hm : y-x ∈ space vs := (hk _).mpr (by rw [mulVec_sub,hy,hx,sub_self])
    have hw := W.add_mem (hspan _ hm) hbase
    rw [← view_add,sub_add_cancel] at hw
    exact decode_encode hd.left hd.right ▸ hw

end BinaryTwo
