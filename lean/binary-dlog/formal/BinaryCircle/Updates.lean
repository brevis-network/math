import BinaryCircle.Stream
import Mathlib.GroupTheory.Index
import Mathlib.Data.Set.Card

/-!
# Number of nontrivial row updates

Only rows which do not vanish on the current column span require an
update. Each such row decreases the order by a factor of at least two.
Consequently a system with c columns and modulus at most 2^n uses at
most c*n changes, regardless of the number or ordering of its rows.
-/

namespace BinaryCircle

open BinaryLog.Linear

namespace Stream

variable {I J : Type*} {m : ℕ}

/-- Count the actual active branches of the row loop. -/
def changes (R : J → Vec m I) (vs : List (Column m I)) : List J → ℕ
  | [] => 0
  | j :: js => (if active (R j) vs then 1 else 0) +
      changes R (update (R j) vs) js

theorem changes_le_length (R : J → Vec m I) (vs : List (Column m I)) (rows : List J) :
    changes R vs rows ≤ rows.length := by
  induction rows generalizing vs with
  | nil => simp [changes]
  | cons j js ih =>
    have h := ih (update (R j) vs)
    rw [changes, List.length_cons]
    split <;> omega

variable [DecidableEq I] [Fintype I] [NeZero m] {cols : List I} {vs : List (Column m I)}

omit [DecidableEq I] in
/-- A strict inclusion of finite submodules has index at least two. -/
theorem card_drop {A B : Submodule (ZMod m) (Vec m I)} (h : A < B) :
    2 * Nat.card A ≤ Nat.card B := by
  have hd : Nat.card A ∣ Nat.card B :=
    AddSubgroup.card_dvd_of_le (show A.toAddSubgroup ≤ B.toAddSubgroup from h.le)
  have ht : Nat.card A < Nat.card B := Set.ncard_lt_ncard
    (show (A : Set (Vec m I)) ⊂ (B : Set (Vec m I)) from h)
  obtain ⟨k, hk⟩ := hd
  rw [hk] at ht ⊢
  have hh : 2 ≤ k := by
    by_contra! hc
    have hle := Nat.mul_le_mul_left (Nat.card A) (show k ≤ 1 by omega)
    rw [mul_one] at hle
    exact ht.not_ge hle
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ hh

theorem strict_of_active (hc : Layout cols) (r : Vec m I) (hv : StoredList cols vs)
    (ha : active r vs = true) : space (update r vs) < space vs := by
  have ht := (update_spec hc r hv).2
  refine lt_iff_le_not_ge.mpr ⟨fun x hx => ((ht x).mp hx).1, ?_⟩
  obtain ⟨x, hx, hn⟩ := (active_iff hc r hv).mp ha
  exact fun hle => hn ((ht x).mp (hle hx)).2

theorem step_card (hc : Layout cols) (r : Vec m I) (hv : StoredList cols vs) :
    2^(if active r vs then 1 else 0) * Nat.card (space (update r vs)) ≤ Nat.card (space vs) := by
  split
  · rename_i ha
    rw [pow_one]
    exact card_drop (strict_of_active hc r hv ha)
  · rename_i ha
    rw [pow_zero, one_mul, update, if_neg ha]

/-- The estimate retains the order of the final solution space as an
extra factor, even when the scalar projection has a nontrivial kernel. -/
theorem changes_card (R : J → Vec m I) (hc : Layout cols) (hv : StoredList cols vs)
    (rows : List J) :
    2 ^ changes R vs rows * Nat.card (space (process R vs rows)) ≤ Nat.card (space vs) := by
  induction rows generalizing vs with
  | nil => simp [changes, process]
  | cons j js ih =>
    rw [changes, pow_add, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (ih (update_spec hc (R j) hv).1)).trans
      (step_card hc _ hv)

theorem changes_pow (R : J → Vec m I) (hc : Layout cols) (rows : List J) :
    2 ^ changes R (standard m cols) rows ≤ m ^ Fintype.card I := by
  have ha := changes_card R hc (stored_standard cols) rows
  have hb := Nat.card_le_card_of_injective (space (standard m cols)).subtype
    (space (standard m cols)).subtype_injective
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := I)] at hb
  exact (Nat.le_mul_of_pos_right _ Nat.card_pos).trans (ha.trans hb)

/-- Exact logarithmic budget, rounded down after taking the full
initial cardinality. -/
theorem changes_log (R : J → Vec m I) (hc : Layout cols) (rows : List J) :
    changes R (standard m cols) rows ≤ (m ^ Fintype.card I).log2 :=
  (Nat.le_log2 (pow_ne_zero _ (NeZero.ne _))).mpr (changes_pow R hc rows)

theorem changes_bound (R : J → Vec m I) (hc : Layout cols) (rows : List J)
    {n : ℕ} (hm : m ≤ 2^n) :
    changes R (standard m cols) rows ≤ Fintype.card I * n := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.mul_comm (Fintype.card I), pow_mul]
  exact (changes_pow R hc rows).trans (Nat.pow_le_pow_left hm _)

end Stream

namespace Data

variable {T Γ X I : Type*} {L : ℕ} [AddCommGroup T] [AddCommGroup Γ]
  [DecidableEq T] [DecidableEq X] [Fintype T] [Fintype X]
  (D : Data T Γ X I (ZMod L)) (ts : List T) (gs : List Γ) (xs : List X) (is : List I)

/-- Count updates for the same initial columns and row order as
`fastSolve`. -/
def updateCount : ℕ :=
  Stream.changes D.matrix (standard L (Stream.keys (Matrix.copies xs) ts))
    (Matrix.rows ts gs is)

theorem update_bound [NeZero L] (ht : ∀ t, t ∈ ts) (hx : ∀ x, x ∈ xs)
    {n : ℕ} (hL : L ≤ 2^n) :
    D.updateCount ts gs xs is ≤ (2*Fintype.card X + Fintype.card T) * n := by
  have hc := Stream.keys_layout (Matrix.copies_cover hx) ht
  have hb := Stream.changes_bound D.matrix hc (Matrix.rows ts gs is) hL
  simpa only [updateCount, Cols, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] using hb

end Data

end BinaryCircle
