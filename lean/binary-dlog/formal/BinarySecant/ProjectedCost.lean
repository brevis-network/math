import BinarySecant.Projected
import BinaryCircle.BitBudget
import BinaryCircle.CachedWork
import BinaryCircle.PlaneSparsity

/-!
# Cost of the projected single-chart elimination

Each extra copy row has at most two nonzero entries. The other rows
discard a chart and have zero entries in the output block. Thus the
support bound for only the chosen chart suffices. The arithmetic
weights are those of `BinaryCircle.Stream.Work`, excluding geometry
and the power-table reconstruction.
-/

namespace BinarySecant.Projected

open BinaryCircle.Matrix Finset

variable {T Γ X I J R : Type*} [AddCommGroup T] [AddCommGroup Γ]
  [DecidableEq T] [DecidableEq X] [DecidableEq J]
  [Fintype T] [Fintype X] [Fintype J]

section Support

variable [CommRing R] [DecidableEq R] (D : BinaryCircle.Data T Γ X I R)
  (index : J → T)

theorem base_support (a : BaseRows T Γ I) :
    (locations (matrix D index (.inl a))).card ≤
      (locations (D.matrix (originalRow a))).card := by
  have hinj : Function.Injective (originalCol (X := X) (T := T)) := by
    rintro (x|x) (y|y) h <;> simp_all [originalCol]
  have hz (j : J) : Sum.inr j ∉ locations (matrix D index (.inl a)) :=
    fun h => (mem_locations _ _).mp h rfl
  refine card_le_card_of_injOn (Sum.elim originalCol (fun _ => .inr 0)) ?_ ?_
  · rintro (x|j) hx
    · exact (mem_locations _ _).mpr ((mem_locations (matrix D index (.inl a)) (.inl x)).mp hx)
    · exact (hz j hx).elim
  · rintro (x|j) hx (y|k) hy h
    · exact congrArg Sum.inl (hinj h)
    · exact (hz k hy).elim
    · exact (hz j hx).elim
    · exact (hz j hx).elim

theorem copy_support (j : J) :
    (locations (matrix D index (.inr j))).card ≤ 2 := by
  change (locations (Pi.single (.inr j) (1:R) -
    (Pi.single (.inl (.inr (index j))) 1 : Cols T X J → R))).card ≤ 2
  exact (locations_sub _ _).trans (Nat.add_le_add (locations_single _ _) (locations_single _ _))

theorem sparse_of_matrix (q : ℕ)
    (hs : ∀ r, (locations (D.matrix r)).card ≤ q+5)
    (r : Rows T Γ I J) : (locations (matrix D index r)).card ≤ q+5 := by
  rcases r with a|j
  · exact (base_support D index a).trans (hs _)
  · exact (copy_support D index j).trans (by omega)

/-- Only the number of nonzero multiplicities on the selected chart
is required. The other chart may have arbitrary values. -/
theorem sparse (q : ℕ)
    (hs : ∀ a i k, (univ.filter fun x => D.mult true a i k x ≠ 0).card ≤ q+1)
    (r : Rows T Γ I J) : (locations (matrix D index r)).card ≤ q+5 := by
  rcases r with a|j
  · apply (base_support D index a).trans
    let D' := { D with mult := fun _ => D.mult true }
    have h := D'.sparse_of_labels q (fun _ => hs) (originalRow a)
    rcases a with a|t|⟨a,i,k⟩ <;> exact h
  · exact (copy_support D index j).trans (by omega)

end Support

section Cost

variable {L : ℕ} (D : BinaryCircle.Data T Γ X I (ZMod L))
  (index : J → T) (ts : List T) (gs : List Γ) (xs : List X) (is : List I) (js : List J)
  (ht : ∀ t, t ∈ ts) (hx : ∀ x, x ∈ xs) (hj : ∀ j, j ∈ js)

/-- The arithmetic schedule of the cached row and projection phases. -/
def work : BinaryCircle.Stream.Work :=
  BinaryCircle.Stream.Cached.work (matrix D index) (rows ts gs is js) (auxiliary ts xs) js

/-- A c-by-c basis at any row prefix, charged n bits per residue. -/
def storedBits (n : ℕ) (rs : List (Rows T Γ I J)) : ℕ :=
  let cs := BinaryCircle.Stream.keys (auxiliary ts xs) js
  BinaryCircle.Stream.cells (BinaryCircle.Stream.Cached.process (matrix D index) cs
    (BinaryLog.Linear.standard L cs) rs) * n

include ht hx hj in
theorem incoming_entries :
    let cs := BinaryCircle.Stream.keys (auxiliary ts xs) js
    ((rows ts gs is js).map fun r =>
      (BinaryLog.Linear.save cs (matrix D index r)).entries.length).sum =
      (ts.length + gs.length + ts.length*is.length^2 + js.length) *
        (Fintype.card X + Fintype.card T + Fintype.card J) := by
  rw [← rows_length ts gs is js]
  simp only [BinaryCircle.Stream.Cached.entries (matrix D index),
    BinaryCircle.Stream.keys_length _ _ (auxiliary_cover ht hx) hj, Fintype.card_sum]

omit [AddCommGroup T] [AddCommGroup Γ] [DecidableEq T] [DecidableEq X] [DecidableEq J]
  [Fintype T] [Fintype X] [Fintype J] in
theorem rows_bound {q : ℕ} (hq : 8 ≤ q)
    (hts : ts.length ≤ 2*q) (hgs : gs.length ≤ 2*q^2)
    (his : is.length ≤ q+1) (hjs : js.length ≤ 2*q) :
    (rows ts gs is js).length ≤ 3*q^3 := by
  have h₂ : 8*q ≤ q^2 := by rw [sq]; exact Nat.mul_le_mul_right q hq
  have h₃ : 8*q^2 ≤ q^3 := by
    rw [show q^3 = q*q^2 by ring]
    exact Nat.mul_le_mul_right (q^2) hq
  rw [rows_length]
  calc
    _ ≤ 2*q + 2*q^2 + 2*q*(q+1)^2 + 2*q := by gcongr
    _ = 2*q^3 + 6*q^2 + 6*q := by ring
    _ ≤ _ := by omega

omit [AddCommGroup T] [AddCommGroup Γ] [DecidableEq X] in
include ht hj in
theorem cols_bound {q : ℕ} (hq : 8 ≤ q) (hts : ts.length ≤ 2*q)
    (hjs : js.length ≤ 2*q) (hX : Fintype.card X ≤ q^2+1) :
    Fintype.card X + Fintype.card T + Fintype.card J ≤ 2*q^2 := by
  have h₂ : 8*q ≤ q^2 := by rw [sq]; exact Nat.mul_le_mul_right q hq
  have hT := BinaryLog.Linear.Cost.card_le_length ts ht
  have hJ := BinaryLog.Linear.Cost.card_le_length js hj
  omega

variable [NeZero L] {q M n : ℕ} (hq : 8 ≤ q) (hsize : q ≤ M*n^2)
  (hts : ts.length ≤ 2*q) (hjs : js.length ≤ 2*q) (hX : Fintype.card X ≤ q^2+1)

include ht hx hj hq hsize hts hjs hX

theorem storage_bound (rs : List (Rows T Γ I J)) :
    storedBits D index ts xs js n rs ≤ 4*M^4*n^9 := by
  have hc := cols_bound ts js ht hj hq hts hjs hX
  have hk := BinaryCircle.Stream.keys_layout (auxiliary_cover ht hx) hj
  simp only [storedBits, BinaryCircle.Stream.Cached.process_eq (matrix D index) hk
    (BinaryCircle.Stream.stored_standard _)]
  change BinaryCircle.Stream.cells
    (BinaryCircle.Stream.basisColumns (matrix D index) rs (auxiliary ts xs) js) * n ≤ _
  rw [BinaryCircle.Stream.basis_cells (matrix D index) rs
    (auxiliary ts xs) js (auxiliary_cover ht hx) hj, Fintype.card_sum]
  calc
    _ ≤ (2*q^2)^2*n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
    _ ≤ (2*(M*n^2)^2)^2*n := by gcongr
    _ = _ := by ring

theorem weighted_bound (hn : 0 < n) (hL : L ≤ 2^n)
    (hs : ∀ r, (locations (matrix D index r)).card ≤ q+5)
    (hgs : gs.length ≤ 2*q^2) (his : is.length ≤ q+1) :
    (work D index ts gs xs is js).weight n ≤
      BinaryCircle.Stream.costConstant (3*M^3) (2*M^2) (4*M^3) (2*M) * n^15 := by
  rw [work, BinaryCircle.Stream.Cached.work_eq (matrix D index)
    (rows ts gs is js) (auxiliary_cover ht hx) hj]
  have ha := rows_bound ts gs is js hq hts hgs his hjs
  have hc := cols_bound ts js ht hj hq hts hjs hX
  have ht' : (Fintype.card X + Fintype.card T + Fintype.card J)*js.length ≤ 4*q^3 :=
    (Nat.mul_le_mul hc hjs).trans (le_of_eq (by ring))
  have hb : q+5 ≤ 2*q := by omega
  have h := BinaryCircle.Stream.work_bound (matrix D index) (rows ts gs is js)
    (auxiliary ts xs) js (auxiliary_cover ht hx) hj (fun j _ => hs j) hL
  simp only [Fintype.card_sum] at h
  obtain ⟨hr, hp, hg⟩ := h
  exact BinaryCircle.Stream.weighted_bound hn _ (ha.trans ((Nat.mul_le_mul_left 3
    (Nat.pow_le_pow_left hsize 3)).trans (le_of_eq (by ring))))
    (hc.trans ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hsize 2)).trans (le_of_eq (by ring))))
    (ht'.trans ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hsize 3)).trans (le_of_eq (by ring))))
    (hb.trans ((Nat.mul_le_mul_left 2 hsize).trans (le_of_eq (by ring)))) hr hp hg

end Cost

end BinarySecant.Projected
