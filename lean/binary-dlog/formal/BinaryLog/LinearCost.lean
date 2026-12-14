import BinaryLog.Linear
import BinaryLog.LinearEuclid
import Mathlib.Tactic.Linarith

/-!
# Size and arithmetic schedule of the composite-modulus solver

`visits` counts current columns processed by the row loop. `tests` counts
the entries processed by the merge loop. These use the actual list lengths
in the solver, including repeated indices. The accounting below assumes
a stored input matrix and reuses the scalar assigned to each column update.
It includes linear lookup in stored columns and a Euclidean division budget
for the gcd operations. One integer or modular arithmetic operation,
one matrix lookup and one index comparison each receive unit cost.
The schedule is an arithmetic model, with a separate width bound for
schoolbook arithmetic. It gives no machine timing guarantee.
-/

namespace BinaryLog.Linear.Cost

variable {m : ℕ} {I J : Type*} [DecidableEq I] [Fintype I]

/-- Number of column visits in either of the two row passes. -/
def visits (R : J → Vec m I) (cols : List I) : List J → ℕ
  | [] => 0
  | _::js => (kernel R cols js).length + visits R cols js

/-- Number of entries processed after the final row. -/
def tests (R : J → Vec m I) (rows : List J) (cols : List I) : ℕ :=
  ((kernel R cols rows).product cols).length

theorem visits_exact (R : J → Vec m I) (rows : List J) (cols : List I) :
    2 * visits R cols rows + rows.length =
      2 * cols.length * rows.length + rows.length^2 := by
  induction rows with
  | nil => simp [visits]
  | cons j js ih =>
    rw [visits,kernel_length,List.length_cons]
    nlinarith

theorem tests_exact (R : J → Vec m I) (rows : List J) (cols : List I) :
    tests R rows cols = (cols.length+rows.length)*cols.length := by
  change ((kernel R cols rows) ×ˢ cols).length = _
  rw [List.length_product,kernel_length]

/-- Every stored column in each kernel list has exactly `cols.length`
entries, including the additional annihilator columns. -/
theorem kernel_width (R : J → Vec m I) (rows : List J) (cols : List I) :
    ∀ v ∈ kernel R cols rows, v.entries.length = cols.length := by
  cases rows with
  | nil => simp [kernel,standard,save]
  | cons j js => simp [kernel,eliminate,clearRow,save]

theorem card_le_length (cols : List I) (hc : ∀ i, i ∈ cols) :
    Fintype.card I ≤ cols.length := by
  have he : cols.toFinset = Finset.univ := by ext i; simp [hc i]
  have h := List.toFinset_card_le cols
  rwa [he,Finset.card_univ] at h

/-- `v` counts the column visits, `t` the merge entries, `r` the rows. -/
structure Counts where
  v : ℕ
  t : ℕ
  r : ℕ

def counts (R : J → Vec m I) (rows : List J) (cols : List I) : Counts :=
  ⟨visits R cols rows,tests R rows cols,rows.length⟩

namespace Counts

/-- Two extended gcd calls per Bézout update, one ordinary gcd there,
one ordinary gcd per merge and a final inverse by extended gcd. -/
def gcds (x : Counts) := 3*x.v + x.t + 1

/-- The two row passes, each merge and the final pairing. -/
def dots (x : Counts) := 2*x.v + x.t + 1

/-- Column combinations saved in the two row passes, the extra
annihilator columns, the two merge vectors and one final rescaling. -/
def combinations (x : Counts) := 2*x.v + x.r + 2*x.t + 1

/-- Divisions for the column shifts, annihilator and complement. -/
def quotients (x : Counts) := x.v + x.r + x.t

/-- Scalar operation budget at column length `c` and modulus width `k`.
An extended Euclid step receives eight operations. A scalar product or
two-term linear combination uses at most two linear column lookups per
position, and the merge power is charged by repeated multiplication.
The first term covers the initial basis entries and the two empty vectors. -/
def operations (x : Counts) (c k : ℕ) : ℕ :=
  (c+1)^2 + 8*(2*k+1)*x.gcds + 2*c*(c+2)*x.dots +
  3*c*(c+2)*x.combinations + x.quotients + k*x.t

private theorem operations_le (x : Counts) (c k n : ℕ) (hn : 1 ≤ n)
    (hc : c+1 ≤ n) (hv : x.v + x.t + 1 ≤ n^2) (hr : x.r ≤ n) :
    x.operations c k ≤ 256*n^4*(k+1) := by
  have h₀ : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have h₁ : n^2 ≤ n^4 := Nat.pow_le_pow_right hn (by decide)
  have hg : x.gcds ≤ 3*n^2 := by unfold gcds; omega
  have hd : x.dots ≤ 2*n^2 := by unfold dots; omega
  have he : x.combinations ≤ 3*n^2 := by unfold combinations; omega
  have hq : x.quotients ≤ 2*n^2 := by unfold quotients; omega
  have ht : x.t ≤ n^2 := by omega
  have hc' : c ≤ n := by omega
  have hc'' : c+2 ≤ 2*n := by omega
  unfold operations
  calc
    _ ≤ n^2 + 8*(2*k+1)*(3*n^2) + 2*n*(2*n)*(2*n^2) +
          3*n*(2*n)*(3*n^2) + 2*n^2 + k*n^2 := by gcongr
    _ = (27+49*k)*n^2 + 26*n^4 := by ring
    _ ≤ (27+49*k)*n^4 + 26*n^4 := Nat.add_le_add (Nat.mul_le_mul_left _ h₁) le_rfl
    _ ≤ 256*n^4*(k+1) := by
      rw [← Nat.add_mul,Nat.mul_right_comm 256]
      exact Nat.mul_le_mul_right _ (by omega)

end Counts

/-- The concrete arithmetic schedule for the homogeneous solver. -/
def schedule (R : J → Vec m I) (rows : List J) (cols : List I) : ℕ :=
  (counts R rows cols).operations cols.length (m.log2+1)

theorem loop_bound (R : J → Vec m I) (rows : List J) (cols : List I) :
    visits R cols rows + tests R rows cols + 1 ≤ (cols.length + rows.length + 1)^2 := by
  rw [tests_exact]
  nlinarith [visits_exact R rows cols]

theorem schedule_bound (R : J → Vec m I) (rows : List J) (cols : List I) :
    schedule R rows cols ≤ 256*(cols.length+rows.length+1)^4*(m.log2+2) :=
  Counts.operations_le (counts R rows cols) _ _ _ (by omega) (by omega)
    (loop_bound R rows cols) (by simp [counts]; omega)

/-- For the affine solver we budget an additional column and a final
pivot pass. The extra row budget includes that pass and its inverse. -/
def affineSchedule (R : J → Vec m I) (_b : J → ZMod m) (rows : List J) (cols : List I) : ℕ :=
  let c := cols.length+1
  let v := visits R cols rows + rows.length + (c+rows.length)
  (Counts.mk v 0 (rows.length+1)).operations c (m.log2+1)

theorem affineSchedule_bound (R : J → Vec m I) (b : J → ZMod m)
    (rows : List J) (cols : List I) :
    affineSchedule R b rows cols ≤ 256*(cols.length+rows.length+3)^4*(m.log2+2) := by
  unfold affineSchedule
  dsimp only
  apply Counts.operations_le
  · omega
  · omega
  · dsimp only
    nlinarith [visits_exact R rows cols]
  · dsimp only
    omega

section Width

variable [NeZero m]

/-- The merging exponent is precisely the modulus bit width. The ordinary
gcd that follows has a second input of at most the square of that width. -/
theorem complement_width (d : ZMod m) :
    d.val ^ (m.log2+1) < 2^((m.log2+1)^2) ∧
    steps m (d.val^(m.log2+1)) ≤ 2*(m.log2+1) := by
  refine ⟨?_,steps_le Nat.lt_log2_self _⟩
  rw [sq,pow_mul]
  exact Nat.pow_lt_pow_left (d.val_lt.trans Nat.lt_log2_self) (Nat.succ_ne_zero _)

/-- Every row update takes gcd arguments bounded by the modulus. -/
theorem pivot_width {cols : List I} (hc : ∀ i, i ∈ cols) (r : Vec m I)
    (vs : List (Column m I)) (v : Column m I) :
    let x := (pivot cols r vs).1
    let y := (r ⬝ᵥ v.read).val
    x ≤ m ∧ y < m ∧ steps x y ≤ 2*(m.log2+1) ∧
    (x.gcdA y).natAbs ≤ 2^(2*(m.log2+1)^2) ∧
    (x.gcdB y).natAbs ≤ 2^(2*(m.log2+1)^2) := by
  have hx := Nat.le_of_dvd (NeZero.pos m) (pivot_spec hc r vs).dvd
  have hy := (r ⬝ᵥ v.read).val_lt
  have h₁ := hx.trans_lt Nat.lt_log2_self
  exact ⟨hx,hy,steps_le h₁ _,bezout_bits h₁ (hy.trans Nat.lt_log2_self)⟩

omit [NeZero m] in
/-- A bound for the two coefficient columns of extended gcd, also covering
the final normalization inverse. The peak includes intermediate products. -/
theorem gcd_width {x y : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    peak x y 1 0 < 2^(2*(m.log2+1)^2+1) ∧
    peak x y 0 1 < 2^(2*(m.log2+1)^2+1) := by
  have h₁ := hx.trans_lt Nat.lt_log2_self
  have h₂ := hy.trans_lt Nat.lt_log2_self
  have hh : 2^(2*(m.log2+1)^2) < (2:ℕ)^(2*(m.log2+1)^2+1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨(peak_bits h₁ h₂ (by decide) (by decide)).trans_lt hh,
    (peak_bits h₁ h₂ (by decide) (by decide)).trans_lt hh⟩

end Width

end BinaryLog.Linear.Cost
