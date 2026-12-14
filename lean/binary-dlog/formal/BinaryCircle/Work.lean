import BinaryCircle.Sparsity
import BinaryLog.LinearCost

/-!
# A schedule for the circle solver

The schedule counts stored column entries inspected, modular products
and Euclidean calls. A gcd with both Bézout coefficients receives three
calls. Index comparisons, scalar additions and copies incur linear work
in the same scans. The row coefficients are assumed available, so the
geometry of constructing the incidence lists is outside this count.
These are arithmetic budgets, not measurements of compiler performance.
-/

namespace BinaryCircle.Stream

open BinaryLog.Linear

variable {m : ℕ} {I J F : Type*}

/-- Three separate resource counts for an arithmetic schedule. -/
structure Work where
  reads : ℕ
  products : ℕ
  gcds : ℕ
  deriving Repr

def Work.add (a b : Work) : Work :=
  ⟨a.reads + b.reads, a.products + b.products, a.gcds + b.gcds⟩

/-- Count the columns visited by the short-circuit test for a zero row. -/
def probes (r : Vec m I) : List (Column m I) → ℕ
  | [] => 0
  | v::vs => if hit r v = 0 then probes r vs + 1 else 1

theorem probes_le (r : Vec m I) (vs : List (Column m I)) : probes r vs ≤ vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [probes, List.length_cons]
    split <;> omega

/-- An active row uses c-1 pair operations and one final scaling.
For each pair there are two evaluations, two combinations of columns
and at most three Euclidean calls. The last scaling uses one evaluation,
one combination and one gcd. -/
def stepWork [Fintype I] (r : Vec m I) (vs : List (Column m I)) : Work :=
  let c := vs.length
  let p := probes r vs
  let z := (Matrix.locations r).card
  if active r vs then
    let a := 2*(c-1)+1
    ⟨(p+3*a)*c, (p+a)*z + 2*a*c, 3*(c-1)+1⟩
  else ⟨p*c, p*z, 0⟩

section Rows

variable [Fintype I]

theorem step_bound (r : Vec m I) (vs : List (Column m I)) {b : ℕ}
    (hb : (Matrix.locations r).card ≤ b) :
    let c := vs.length
    let u := if active r vs then 1 else 0
    (stepWork r vs).reads ≤ 7*c^2 ∧
    (stepWork r vs).products ≤ 3*c*b + u*(4*c^2) ∧
    (stepWork r vs).gcds ≤ u*(3*c) := by
  have hp := probes_le r vs
  by_cases h : active r vs = true
  · have hc : 0 < vs.length := by cases vs <;> simp_all [active]
    simp only [stepWork, h, if_true, one_mul]
    refine ⟨?_, Nat.add_le_add ?_ ?_, ?_⟩
    · rw [sq, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    · exact Nat.mul_le_mul (by omega) hb
    · rw [sq, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    · omega
  · simp only [stepWork, if_neg h, zero_mul, add_zero]
    refine ⟨?_, Nat.mul_le_mul (by omega) hb, le_rfl⟩
    rw [sq, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

/-- Accumulate the schedule on the same states as the kernel routine. -/
def rowWork (R : J → Vec m I) (vs : List (Column m I)) : List J → Work
  | [] => ⟨0,0,0⟩
  | j::js => (stepWork (R j) vs).add (rowWork R (update (R j) vs) js)

theorem row_bound (R : J → Vec m I) (vs : List (Column m I)) (rows : List J)
    {b : ℕ} (hb : ∀ j ∈ rows, (Matrix.locations (R j)).card ≤ b) :
    let a := rows.length
    let c := vs.length
    let u := changes R vs rows
    (rowWork R vs rows).reads ≤ a*(7*c^2) ∧
    (rowWork R vs rows).products ≤ a*(3*c*b) + u*(4*c^2) ∧
    (rowWork R vs rows).gcds ≤ u*(3*c) := by
  induction rows generalizing vs with
  | nil => simp [rowWork, changes]
  | cons j js ih =>
    obtain ⟨hs, hp, hg⟩ := step_bound (R j) vs (hb j (List.mem_cons_self ..))
    have h := ih (update (R j) vs) fun i hi => hb i (List.mem_cons_of_mem _ hi)
    simp only [update_length] at h
    simp only [rowWork, Work.add, List.length_cons, changes]
    refine ⟨?_, ?_, ?_⟩
    · exact (Nat.add_le_add hs h.1).trans (le_of_eq (by ring))
    · refine (Nat.add_le_add hp h.2.1).trans ?_
      exact le_of_eq (by ring)
    · exact (Nat.add_le_add hg h.2.2).trans (le_of_eq (by ring))

variable [DecidableEq I] [NeZero m]

/-- Once the width of the modulus is fixed the number of active rows
can be replaced by the logarithmic bound. -/
theorem kernel_bound (R : J → Vec m I) {cols : List I} (hc : Layout cols)
    (rows : List J) {b n : ℕ} (hb : ∀ j ∈ rows, (Matrix.locations (R j)).card ≤ b)
    (hm : m ≤ 2^n) :
    let a := rows.length
    let c := Fintype.card I
    let work := rowWork R (standard m cols) rows
    work.reads ≤ a*(7*c^2) ∧
    work.products ≤ a*(3*c*b) + c*n*(4*c^2) ∧
    work.gcds ≤ c*n*(3*c) := by
  have hs : (standard m cols).length = Fintype.card I := by
    have hu : cols.toFinset = Finset.univ := by ext i; simp [hc.cover]
    rw [standard, List.length_map, ← List.toFinset_card_of_nodup hc.nodup, hu, Finset.card_univ]
  have h := row_bound R (standard m cols) rows hb
  simp only [hs] at h
  have ht := changes_bound R hc rows hm
  exact ⟨h.1, h.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _),
    h.2.2.trans (Nat.mul_le_mul_right _ ht)⟩

end Rows

section Selection

variable [DecidableEq F] [DecidableEq I]

/-- Count nontrivial cuts in the actual CRT scan. -/
def cuts (cs : List (F ⊕ I)) : List (Column m (F ⊕ I) × I) → ℕ
  | [] => 0
  | (v,i) :: xs =>
    let k := (pick cs xs).1
    (if k / remain k (v.read (.inr i)) = 1 then 0 else 1) + cuts cs xs

variable [NeZero m]

theorem cuts_pow (cs : List (F ⊕ I)) (xs : List (Column m (F ⊕ I) × I)) :
    0 < (pick cs xs).1 ∧ 2 ^ cuts cs xs * (pick cs xs).1 ≤ m := by
  induction xs with
  | nil => exact ⟨NeZero.pos m, by simp [cuts, pick]⟩
  | cons x xs ih =>
    rcases x with ⟨v,i⟩
    let k := (pick cs xs).1
    let u := remain k (v.read (.inr i))
    have hu : u ∣ k := Nat.gcd_dvd_left _ _
    have hu₀ := Nat.pos_of_dvd_of_pos hu ih.1
    have hle := Nat.le_of_dvd ih.1 hu
    have hstep : 2^(if k/u = 1 then 0 else 1) * u ≤ k := by
      split
      · simpa only [pow_zero,one_mul] using hle
      · rename_i hn
        have hpos : 0 < k/u := Nat.div_pos hle hu₀
        rw [pow_one]
        exact (Nat.mul_le_mul_right u (show 2 ≤ k/u by omega)).trans
          (Nat.div_mul_cancel hu).le
    refine ⟨hu₀, ?_⟩
    rw [cuts, pow_add, Nat.mul_comm, ← Nat.mul_assoc, Nat.mul_comm (pick cs _).1]
    exact (Nat.mul_le_mul_right _ hstep).trans (by rw [Nat.mul_comm]; exact ih.2)

/-- At most n full-vector combinations occur even when every potential
entry has to be tested. -/
theorem cuts_bound (cs : List (F ⊕ I)) (xs : List (Column m (F ⊕ I) × I))
    {n : ℕ} (hm : m ≤ 2^n) : cuts cs xs ≤ n := by
  have h := cuts_pow cs xs
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.le_mul_of_pos_right _ h.1).trans (h.2.trans hm)

/-- Budget one stored-column lookup and a modular power per candidate.
For a genuine cut charge a zip of two columns and two evaluations of
the projector, allowing the two uses to be computed separately. -/
def selectionWork (cs : List (F ⊕ I)) (xs : List (Column m (F ⊕ I) × I)) : Work :=
  let u := cuts cs xs
  ⟨xs.length * cs.length + u * (2*cs.length),
    xs.length * (m.log2+1) + u * (2*cs.length+2), xs.length + u*2⟩

theorem selection_bound (cs : List (F ⊕ I)) (xs : List (Column m (F ⊕ I) × I))
    {n : ℕ} (hm : m ≤ 2^n) :
    let w := selectionWork cs xs
    let c := cs.length
    let t := xs.length
    w.reads ≤ t*c + n*(2*c) ∧
    w.products ≤ t*(n+1) + n*(2*c+2) ∧
    w.gcds ≤ t+n*2 := by
  have hu := cuts_bound cs xs hm
  have hlog : m.log2 + 1 ≤ n+1 := (Nat.log2_lt (NeZero.ne m)).mpr
    (by rw [pow_succ]; have := NeZero.pos m; omega)
  simp only [selectionWork]
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _,
    Nat.add_le_add (Nat.mul_le_mul_left _ hlog) (Nat.mul_le_mul_right _ hu),
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _⟩

end Selection

section Combined

variable [DecidableEq F] [DecidableEq I] [Fintype F] [Fintype I]
  (R : J → Vec m (F ⊕ I)) (rows : List J) (fs : List F) (ops : List I)

/-- The two arithmetic phases of `Stream.solve`. The projected
certificate pass of `Stream.run` is optional and is not charged here. -/
def work : Work :=
  let cs := keys fs ops
  (rowWork R (standard m cs) rows).add
    (selectionWork cs ((basisColumns R rows fs ops).product ops))

/-- The scan sees exactly c times the supplied number of scalar indices.
Repeated entries of the scalar list are charged for every occurrence. -/
theorem test_count (hf : ∀ f, f ∈ fs) (hi : ∀ i, i ∈ ops) :
    ((basisColumns R rows fs ops).product ops).length =
      (Fintype.card F + Fintype.card I)*ops.length := by
  rw [show ((basisColumns R rows fs ops).product ops).length =
      (basisColumns R rows fs ops).length * ops.length from List.length_product _ _,
    basisColumns, Stream.kernel_length, keys_length fs ops hf hi]

theorem work_bound [NeZero m] (hf : ∀ f, f ∈ fs) (hi : ∀ i, i ∈ ops)
    {b n : ℕ} (hb : ∀ j ∈ rows, (Matrix.locations (R j)).card ≤ b) (hm : m ≤ 2^n) :
    let a := rows.length
    let c := Fintype.card F + Fintype.card I
    let t := c*ops.length
    let w := work R rows fs ops
    w.reads ≤ a*(7*c^2) + (t*c + n*(2*c)) ∧
    w.products ≤ a*(3*c*b) + c*n*(4*c^2) + (t*(n+1) + n*(2*c+2)) ∧
    w.gcds ≤ c*n*(3*c) + (t+n*2) := by
  have hk := kernel_bound R (keys_layout hf hi) rows hb hm
  have hs := selection_bound (keys fs ops) ((basisColumns R rows fs ops).product ops) hm
  simp only [Fintype.card_sum] at hk
  simp only [keys_length fs ops hf hi, test_count R rows fs ops hf hi] at hs
  exact ⟨Nat.add_le_add hk.1 hs.1, Nat.add_le_add hk.2.1 hs.2.1, Nat.add_le_add hk.2.2 hs.2.2⟩

end Combined

end BinaryCircle.Stream

namespace BinaryCircle.Data

variable {T Γ X I : Type*} {L : ℕ} [AddCommGroup T] [AddCommGroup Γ]
  [DecidableEq T] [DecidableEq X] [Fintype T] [Fintype X]
  (D : Data T Γ X I (ZMod L)) (ts : List T) (gs : List Γ) (xs : List X) (is : List I)

/-- Full budget in terms of the actual lists and the degree of each
circle divisor. No assumption about a true logarithm table is needed. -/
theorem fast_work_bound [NeZero L] (ht : ∀ t, t ∈ ts) (hx : ∀ x, x ∈ xs)
    {q n : ℕ} (hm : ∀ j a i k, ∑ x, D.mult j a i k x = q+1) (hL : L ≤ 2^n) :
    let a := 2*gs.length + 2*ts.length*is.length^2 + ts.length
    let c := 2*Fintype.card X + Fintype.card T
    let t := c*ts.length
    let w := Stream.work D.matrix (Matrix.rows ts gs is) (Matrix.copies xs) ts
    w.reads ≤ a*(7*c^2) + (t*c + n*(2*c)) ∧
    w.products ≤ a*(3*c*(q+5)) + c*n*(4*c^2) + (t*(n+1) + n*(2*c+2)) ∧
    w.gcds ≤ c*n*(3*c) + (t+n*2) := by
  have h := Stream.work_bound D.matrix (Matrix.rows ts gs is) (Matrix.copies xs) ts
    (Matrix.copies_cover hx) ht (fun j _ => D.sparse q hm j) hL
  simpa only [Matrix.rows_length, Fintype.card_prod, Fintype.card_bool] using h

end BinaryCircle.Data
