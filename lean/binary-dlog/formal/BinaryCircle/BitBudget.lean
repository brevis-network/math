import BinaryCircle.Work
import BinaryCircle.Cached

/-!
# Polynomial bounds for the fixed-width circle elimination schedule

The weight assigned to an inspected column entry is n, to a modular
product n², and to a Euclidean call n³. These weights isolate the
dependence on the input bit length from the arithmetic schedule.
The bound does not include geometric preprocessing, machine-specific
overheads or the subsequent power-table decoder.
-/

namespace BinaryCircle.Stream

open BinaryLog.Linear

/-- The standard arithmetic weights used for sequential scans,
schoolbook products and integer gcd calls. -/
def Work.weight (w : Work) (n : ℕ) : ℕ :=
  w.reads*n + w.products*n^2 + w.gcds*n^3

/-- The constant for row, column, candidate and row-support bounds
A·n^6, C·n^4, T·n^6 and B·n² respectively. -/
def costConstant (A C T B : ℕ) : ℕ :=
  (7*A*C^2 + T*C + 2*C) + (3*A*C*B + 4*C^3 + 2*T + (2*C+2)) +
    (3*C^2 + T + 2)

/-- Convert the three arithmetic estimates to the weighted degree-15
bound. All constants are explicit. -/
theorem weighted_bound {n a c t b A C T B : ℕ} (hn : 0 < n) (w : Work)
    (ha : a ≤ A*n^6) (hc : c ≤ C*n^4) (ht : t ≤ T*n^6) (hb : b ≤ B*n^2)
    (hr : w.reads ≤ a*(7*c^2) + (t*c + n*(2*c)))
    (hm : w.products ≤ a*(3*c*b) + c*n*(4*c^2) + (t*(n+1) + n*(2*c+2)))
    (hg : w.gcds ≤ c*n*(3*c) + (t+n*2)) :
    w.weight n ≤ costConstant A C T B * n^15 := by
  have hr' : w.reads ≤ (7*A*C^2 + T*C + 2*C) * n^14 := by
    calc
      _ ≤ a*(7*c^2) + (t*c + n*(2*c)) := hr
      _ ≤ (A*n^6)*(7*(C*n^4)^2) + ((T*n^6)*(C*n^4) + n*(2*(C*n^4))) := by gcongr
      _ = (7*A*C^2)*n^14 + (T*C)*n^10 + (2*C)*n^5 := by ring
      _ ≤ (7*A*C^2)*n^14 + (T*C)*n^14 + (2*C)*n^14 := by gcongr <;> decide
      _ = _ := by ring
  have hm' : w.products ≤ (3*A*C*B + 4*C^3 + 2*T + (2*C+2)) * n^13 := by
    have hn₁ : n+1 ≤ 2*n := by omega
    have hn₂ : 2*c+2 ≤ (2*C+2)*n^4 := by
      have h₁ : 0 < n^4 := pow_pos hn _
      rw [Nat.add_mul, Nat.mul_assoc]
      omega
    calc
      _ ≤ a*(3*c*b) + c*n*(4*c^2) + (t*(n+1) + n*(2*c+2)) := hm
      _ ≤ (A*n^6)*(3*(C*n^4)*(B*n^2)) + C*n^4*n*(4*(C*n^4)^2) +
          ((T*n^6)*(2*n) + n*((2*C+2)*n^4)) := by
            gcongr ?_*(3*?_ * ?_) + ?_*n*(4*?_^2) + (?_*?_ + n*?_)
      _ = (3*A*C*B)*n^12 + (4*C^3)*n^13 + (2*T)*n^7 + (2*C+2)*n^5 := by ring
      _ ≤ (3*A*C*B)*n^13 + (4*C^3)*n^13 + (2*T)*n^13 + (2*C+2)*n^13 := by
        gcongr <;> decide
      _ = _ := by ring
  have hg' : w.gcds ≤ (3*C^2 + T + 2) * n^9 := by
    calc
      _ ≤ c*n*(3*c) + (t+n*2) := hg
      _ ≤ C*n^4*n*(3*(C*n^4)) + (T*n^6+n*2) := by gcongr
      _ = (3*C^2)*n^9 + T*n^6 + 2*n := by ring
      _ ≤ (3*C^2)*n^9 + T*n^9 + 2*n^9 := by
        have h₁ : n^6 ≤ n^9 := Nat.pow_le_pow_right hn (by decide)
        have h₂ : n ≤ n^9 := Nat.le_self_pow (by decide) _
        gcongr
      _ = _ := by ring
  unfold Work.weight
  calc
    _ ≤ (7*A*C^2 + T*C + 2*C) * n^14 * n +
        (3*A*C*B + 4*C^3 + 2*T + (2*C+2)) * n^13 * n^2 +
        (3*C^2 + T + 2) * n^9 * n^3 := by gcongr
    _ = (7*A*C^2 + T*C + 2*C) * n^15 +
        (3*A*C*B + 4*C^3 + 2*T + (2*C+2)) * n^15 +
        (3*C^2 + T + 2) * n^12 := by ring
    _ ≤ (7*A*C^2 + T*C + 2*C) * n^15 +
        (3*A*C*B + 4*C^3 + 2*T + (2*C+2)) * n^15 +
        (3*C^2 + T + 2) * n^15 := by
          gcongr
          decide
    _ = _ := by unfold costConstant; ring

/-- Number of materialized residue entries in a list of stored columns. -/
def cells {m : ℕ} {I : Type*} (vs : List (Column m I)) : ℕ :=
  (vs.map (fun v => v.entries.length)).sum

theorem cells_stored {m : ℕ} {I : Type*} {cols : List I} {vs : List (Column m I)}
    (hv : StoredList cols vs) : cells vs = vs.length * cols.length := by
  induction vs with
  | nil => simp [cells]
  | cons v vs ih =>
    obtain ⟨⟨x,rfl⟩,hvs⟩ := stored_cons.mp hv
    change (save cols x).entries.length + cells vs = (vs.length+1)*cols.length
    rw [ih hvs, save, List.length_map, Nat.succ_mul, Nat.add_comm]

theorem basis_cells {m : ℕ} [NeZero m] {F I J : Type*}
    [DecidableEq F] [DecidableEq I] [Fintype F] [Fintype I]
    (R : J → Vec m (F ⊕ I)) (rows : List J) (fs : List F) (ops : List I)
    (hf : ∀ f, f ∈ fs) (hi : ∀ i, i ∈ ops) :
    cells (basisColumns R rows fs ops) = (Fintype.card F + Fintype.card I)^2 := by
  rw [basisColumns, cells_stored (kernel_stored R (keys_layout hf hi) rows),
    Stream.kernel_length, keys_length fs ops hf hi, sq]

end BinaryCircle.Stream

namespace BinaryCircle.Data

variable {T Γ X I : Type*} {L : ℕ} [AddCommGroup T] [AddCommGroup Γ]
  [DecidableEq T] [DecidableEq X] [Fintype T] [Fintype X]
  (D : Data T Γ X I (ZMod L)) (ts : List T) (gs : List Γ) (xs : List X) (is : List I)

/-- The scalar and quadratic lists are bounded by 2q and 2q². The
projective labels and divisor lists use at most q²+1 and q+1 terms. -/
theorem fast_degree_fifteen_sparse [NeZero L] (ht : ∀ t, t ∈ ts) (hx : ∀ x, x ∈ xs)
    {q M n : ℕ} (hn : 0 < n) (hq : 0 < q) (hsize : q ≤ M*n^2)
    (hL : L ≤ 2^n) (hm : ∀ r, (Matrix.locations (D.matrix r)).card ≤ q+5)
    (hts : ts.length ≤ 2*q) (hgs : gs.length ≤ 2*q^2) (his : is.length ≤ q+1)
    (hX : Fintype.card X ≤ q^2+1) :
    let w := Stream.work D.matrix (Matrix.rows ts gs is) (Matrix.copies xs) ts
    w.weight n ≤ Stream.costConstant (22*M^3) (6*M^2) (12*M^3) (6*M) * n^15 := by
  have hq₂ : q ≤ q^2 := Nat.le_self_pow (by decide) _
  have hq₃ : q^2 ≤ q^3 := Nat.pow_le_pow_right hq (by decide)
  have hcard := BinaryLog.Linear.Cost.card_le_length ts ht
  have hc : 2*Fintype.card X + Fintype.card T ≤ 6*q^2 := by omega
  have ha : 2*gs.length + 2*ts.length*is.length^2 + ts.length ≤ 22*q^3 := by
    calc
      _ ≤ 2*(2*q^2) + 2*(2*q)*(2*q)^2 + 2*q := by
        have hi : is.length ≤ 2*q := by omega
        gcongr
      _ = 4*q^2 + 16*q^3 + 2*q := by ring
      _ ≤ _ := by omega
  have ht' : (2*Fintype.card X + Fintype.card T)*ts.length ≤ 12*q^3 :=
    (Nat.mul_le_mul hc hts).trans (le_of_eq (by ring))
  have hb : q+5 ≤ 6*q := by omega
  have h := Stream.work_bound D.matrix (Matrix.rows ts gs is) (Matrix.copies xs) ts
    (Matrix.copies_cover hx) ht (fun j _ => hm j) hL
  simp only [Matrix.rows_length, Fintype.card_prod, Fintype.card_bool] at h
  obtain ⟨hr, hp, hg⟩ := h
  exact Stream.weighted_bound hn _ (ha.trans ((Nat.mul_le_mul_left 22
    (Nat.pow_le_pow_left hsize 3)).trans (le_of_eq (by ring))))
    (hc.trans ((Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hsize 2)).trans (le_of_eq (by ring))))
    (ht'.trans ((Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hsize 3)).trans (le_of_eq (by ring))))
    (hb.trans ((Nat.mul_le_mul_left 6 hsize).trans (le_of_eq (by ring)))) hr hp hg

/-- For genuine circles one may instead supply their total multiplicity. -/
theorem fast_degree_fifteen [NeZero L] (ht : ∀ t, t ∈ ts) (hx : ∀ x, x ∈ xs)
    {q M n : ℕ} (hn : 0 < n) (hq : 0 < q) (hsize : q ≤ M*n^2)
    (hL : L ≤ 2^n) (hm : ∀ j a i k, ∑ x, D.mult j a i k x = q+1)
    (hts : ts.length ≤ 2*q) (hgs : gs.length ≤ 2*q^2) (his : is.length ≤ q+1)
    (hX : Fintype.card X ≤ q^2+1) :
    let w := Stream.work D.matrix (Matrix.rows ts gs is) (Matrix.copies xs) ts
    w.weight n ≤ Stream.costConstant (22*M^3) (6*M^2) (12*M^3) (6*M) * n^15 := by
  exact D.fast_degree_fifteen_sparse ts gs xs is ht hx hn hq hsize hL
    (D.sparse q hm) hts hgs his hX

/-- Payload of the stored c-by-c matrix, with n bits assigned per
residue. This estimate applies after every prefix of the row list. -/
theorem basis_storage [NeZero L] (ht : ∀ t, t ∈ ts) (hx : ∀ x, x ∈ xs)
    {q M n : ℕ} (hq : 0 < q) (hsize : q ≤ M*n^2)
    (hts : ts.length ≤ 2*q) (hX : Fintype.card X ≤ q^2+1)
    (rows : List (Rows T Γ I)) :
    Stream.cells (Stream.basisColumns D.matrix rows (Matrix.copies xs) ts) * n ≤
      36*M^4*n^9 := by
  have hq₂ : q ≤ q^2 := Nat.le_self_pow (by decide) _
  have hcard := BinaryLog.Linear.Cost.card_le_length ts ht
  have hc : 2*Fintype.card X + Fintype.card T ≤ 6*q^2 := by omega
  rw [Stream.basis_cells D.matrix rows (Matrix.copies xs) ts (Matrix.copies_cover hx) ht, Fintype.card_prod, Fintype.card_bool]
  calc
    _ ≤ (6*q^2)^2*n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
    _ ≤ (6*(M*n^2)^2)^2*n := by gcongr
    _ = _ := by ring

/-- With the cached implementation, row construction requests one
coefficient for each matrix position, regardless of pivot choices. -/
theorem incoming_entries (ht : ∀ t, t ∈ ts) (hx : ∀ x, x ∈ xs) :
    let cs := Stream.keys (Matrix.copies xs) ts
    ((Matrix.rows ts gs is).map fun j =>
      (BinaryLog.Linear.save cs (D.matrix j)).entries.length).sum =
      (2*gs.length + 2*ts.length*is.length^2 + ts.length) *
        (2*Fintype.card X + Fintype.card T) := by
  rw [← Matrix.rows_length ts gs is]
  simp only [Stream.Cached.entries D.matrix, Stream.keys_length _ _ (Matrix.copies_cover hx) ht,
    Fintype.card_prod, Fintype.card_bool]

end BinaryCircle.Data
