import BinaryHecke.LinearSolve
import BinaryHecke.SparseRows
import BinaryLog.LinearCost

/-!
# Matrix construction and the two elimination schedules

The arithmetic model is that of `BinaryLog.Linear.Cost`. Store the sampled
input matrices, the normalized answer and the two solver matrices. Reading
one stored coefficient, comparing two indices and performing one scalar
operation each cost one unit. The neighbor budget starts with weighted
lists, so it excludes the geometry needed to construct those lists.
The bounds concern these schedules and do not estimate Lean wall time.
-/

namespace BinaryHecke.Sparse.System.Covers

variable {A F X Y I Ω Ψ : Type*} [CommRing A] [Fintype F]
  {D : System A F Ω Ψ I} {test : X → Ω} {sg : Y → Ψ}

/-- The two local hypotheses transfer from the full equations to a
covering set of tests, with no finiteness condition on the ambient rows. -/
theorem local_inputs (h : D.Covers test sg) (hl : D.LocalInputs) :
    (D.restrictRows test sg).LocalInputs := by
  refine ⟨?_, fun f hf => ?_⟩
  · simp only [h.normalized_iff]
    exact hl.1
  · rw [h.directions_eq]
    exact hl.2 f ((h.normalized_iff f).mp hf)

end BinaryHecke.Sparse.System.Covers

namespace BinaryHecke.Sparse.Cost

open _root_.BinaryHecke.Sparse.System

variable {L : ℕ} {F X Y I : Type*}

section Neighbors

variable (tests : List X) (signs : List Y) (ops : List I)
  (signEdges : Y → List (Option F × ZMod L))
  (opEdges : I → X → List (Option F × ZMod L))

/-- Actual weighted neighbors examined when sampling all sign and
operator rows once. Repeated indices and edges are counted. -/
def visits : ℕ :=
  (signs.map fun y => (signEdges y).length).sum +
  ((ops.product tests).map fun p => (opEdges p.1 p.2).length).sum

private theorem sum_lengths {α β : Type*} (l : List α) (f : α → List β)
    (d : ℕ) (h : ∀ i ∈ l, (f i).length ≤ d) :
    (l.map fun i => (f i).length).sum ≤ l.length * d := by
  have h' := List.sum_le_card_nsmul (l.map fun i => (f i).length) d (by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
    exact h i hi)
  simpa only [List.length_map, smul_eq_mul] using h'

theorem visits_bound (d : ℕ)
    (hs : ∀ y ∈ signs, (signEdges y).length ≤ d)
    (ho : ∀ i ∈ ops, ∀ x ∈ tests, (opEdges i x).length ≤ d) :
    visits tests signs ops signEdges opEdges ≤
      (signs.length + ops.length * tests.length) * d := by
  rw [visits, Nat.add_mul]
  apply Nat.add_le_add (sum_lengths signs signEdges d hs)
  rw [← List.length_product]
  refine sum_lengths (ops.product tests) (fun p : I × X => opEdges p.1 p.2) d ?_
  intro p hp
  exact ho p.1 (List.mem_product.mp hp).1 p.2 (List.mem_product.mp hp).2

/-- Per support column, initialize one entry for each sign and operator
row, compare and write each extension entry, and budget four operations
per neighbor for a conditional addition. Include the input functional
and eigenvalue array. -/
def neighborSchedule (cols : List F) : ℕ :=
  cols.length * (signs.length + ops.length * tests.length + 2 * tests.length +
    4 * visits tests signs ops signEdges opEdges + 1) + ops.length

theorem neighbor_bound (cols : List F) (d : ℕ)
    (hs : ∀ y ∈ signs, (signEdges y).length ≤ d)
    (ho : ∀ i ∈ ops, ∀ x ∈ tests, (opEdges i x).length ≤ d) :
    neighborSchedule tests signs ops signEdges opEdges cols ≤
      cols.length * ((signs.length + ops.length * tests.length) * (4*d+1) +
        2 * tests.length + 1) + ops.length := by
  have hv := visits_bound tests signs ops signEdges opEdges d hs ho
  unfold neighborSchedule
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  calc
    _ ≤ signs.length + ops.length * tests.length + 2 * tests.length +
          4 * ((signs.length + ops.length * tests.length) * d) + 1 := by gcongr
    _ = _ := by ring

end Neighbors

section Solvers

variable [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

/-- The largest entry cost includes a fresh dot product to form a scalar
column of the tangent matrix. The last terms store the three output
vectors even with linear lookup in the solver's lists. -/
def assembly (rows : List (Row X Y I)) (cols : List F) (ops : List I) : ℕ :=
  let t := (tangentColumns cols ops).length
  rows.length * (cols.length + t + 1) * (4 * Fintype.card F + 10) +
    cols.length * (cols.length + 3) + 2 * t * (t + 3)

omit [Fintype I] [DecidableEq I] in
theorem assembly_bound (rows : List (Row X Y I)) (cols : List F) (ops : List I)
    (hc : ∀ c, c ∈ cols) :
    assembly rows cols ops ≤ 11 * (cols.length + ops.length + rows.length + 3)^3 := by
  let n := cols.length + ops.length + rows.length + 3
  have hn : 0 < n := by dsimp [n]; omega
  have hcard := BinaryLog.Linear.Cost.card_le_length cols hc
  unfold assembly
  simp only [tangentColumns_length]
  calc
    _ ≤ n * (2*n) * (4*n) + n * n + 2 * n * n := by
      have hn' : n = cols.length + ops.length + rows.length + 3 := rfl
      gcongr ?_ * ?_ * ?_ + ?_ * ?_ + 2 * ?_ * ?_ <;> omega
    _ = 8 * n^3 + 3 * n^2 := by ring
    _ ≤ 8 * n^3 + 3 * n^3 :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by decide))) _
    _ = 11 * n^3 := by ring

variable (D : System (ZMod L) F X Y I)

/-- Combine entry construction with the affine solver and with the
homogeneous solver on the matrix built from that very affine result. -/
def runSchedule (rows : List (Row X Y I)) (cols : List F) (ops : List I) : ℕ :=
  assembly rows cols ops +
    BinaryLog.Linear.Cost.affineSchedule D.main (rhs (ZMod L) X Y I) rows cols +
    BinaryLog.Linear.Cost.schedule (D.tangent (D.run rows cols ops).1)
      rows (tangentColumns cols ops)

theorem run_bound (rows : List (Row X Y I)) (cols : List F) (ops : List I)
    (hc : ∀ c, c ∈ cols) :
    runSchedule D rows cols ops ≤
      523 * (cols.length + ops.length + rows.length + 3)^4 * (L.log2 + 2) := by
  let n := cols.length + ops.length + rows.length + 3
  have hn : 0 < n := by dsimp [n]; omega
  have hb : assembly rows cols ops ≤ 11 * n^4 * (L.log2 + 2) := by
    refine (assembly_bound rows cols ops hc).trans ?_
    change 11 * n^3 ≤ _
    exact (Nat.mul_le_mul_left 11 (Nat.pow_le_pow_right hn (by decide : 3 ≤ 4))).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have ha := BinaryLog.Linear.Cost.affineSchedule_bound D.main (rhs (ZMod L) X Y I) rows cols
  have ht := BinaryLog.Linear.Cost.schedule_bound (D.tangent (D.run rows cols ops).1)
    rows (tangentColumns cols ops)
  rw [tangentColumns_length] at ht
  unfold runSchedule
  calc
    _ ≤ 11 * n^4 * (L.log2 + 2) + 256 * n^4 * (L.log2 + 2) + 256 * n^4 * (L.log2 + 2) := by
      refine Nat.add_le_add (Nat.add_le_add hb (ha.trans ?_)) (ht.trans ?_)
      all_goals
        dsimp [n]
        gcongr
        omega
    _ = _ := by dsimp [n]; ring

/-- Size bound in terms of the raw test, sign, support and operator lists. -/
theorem run_lists_bound (tests : List X) (signs : List Y) (cols : List F) (ops : List I)
    (hc : ∀ c, c ∈ cols) :
    runSchedule D (testRows tests signs ops) cols ops ≤
      523 * (cols.length + ops.length + signs.length + ops.length * tests.length + 4)^4 *
        (L.log2 + 2) := by
  have hb := run_bound D (testRows tests signs ops) cols ops hc
  rw [testRows_length] at hb
  simpa only [Nat.add_assoc] using hb

/-- For complete lists the same two solves simultaneously give a
certified answer and the displayed arithmetic bound. -/
theorem run_certified [NeZero L]
    (hl : ∀ p : L.primeFactors, (D.map (CRT.red p)).LocalInputs)
    (tests : List X) (signs : List Y) (cols : List F) (ops : List I)
    (ht : ∀ t, t ∈ tests) (hs : ∀ y, y ∈ signs) (hc : ∀ c, c ∈ cols) (hi : ∀ i, i ∈ ops) :
    D.Correct (D.run (testRows tests signs ops) cols ops) ∧
    runSchedule D (testRows tests signs ops) cols ops ≤
      523 * (cols.length + ops.length + signs.length + ops.length * tests.length + 4)^4 *
        (L.log2 + 2) :=
  ⟨D.run_lists_correct hl tests signs cols ops ht hs hc hi,
    run_lists_bound D tests signs cols ops hc⟩

/-- Start with full weighted neighbor lists. The supplied tests must
cover the support and every row incident to it. Only those tests are
assembled and solved. The two summands in the bound account for the
neighbor pass and the subsequent construction and elimination. -/
theorem covered_run [NeZero L] {Ω Ψ : Type*} [DecidableEq Ω]
    (ι : F ↪ Ω) (signEdges : Ψ → List (Option F × ZMod L))
    (opEdges : I → Ω → List (Option F × ZMod L))
    (w : F → ZMod L) (eig : I → ZMod L)
    (test : X → Ω) (sg : Y → Ψ)
    (hsupp : ∀ c, ι c ∈ Set.range test)
    (hsign : ∀ t, ∀ e ∈ signEdges t, e.1 ≠ none → t ∈ Set.range sg)
    (hop : ∀ i t, ∀ e ∈ opEdges i t, e.1 ≠ none → t ∈ Set.range test)
    (hl : ∀ p : L.primeFactors,
      ((ofNeighbors ι signEdges opEdges w eig).map (CRT.red p)).LocalInputs)
    (tests : List X) (signs : List Y) (cols : List F) (ops : List I)
    (ht : ∀ t, t ∈ tests) (hs : ∀ y, y ∈ signs) (hc : ∀ c, c ∈ cols) (hi : ∀ i, i ∈ ops)
    (d : ℕ) (hds : ∀ y ∈ signs, (signEdges (sg y)).length ≤ d)
    (hdo : ∀ i ∈ ops, ∀ x ∈ tests, (opEdges i (test x)).length ≤ d) :
    let M := (ofNeighbors ι signEdges opEdges w eig).restrictRows test sg
    let rows := testRows tests signs ops
    M.Correct (M.run rows cols ops) ∧
    neighborSchedule tests signs ops (signEdges ∘ sg) (fun i => opEdges i ∘ test) cols +
      runSchedule M rows cols ops ≤
      (cols.length * ((signs.length + ops.length * tests.length) * (4*d+1) +
        2 * tests.length + 1) + ops.length) +
      523 * (cols.length + ops.length + signs.length + ops.length * tests.length + 4)^4 *
        (L.log2 + 2) := by
  let G := ofNeighbors ι signEdges opEdges w eig
  have hcov : G.Covers test sg :=
    covers_of_neighbors test sg ι signEdges opEdges w eig hsupp hsign hop
  have hl' : ∀ p : L.primeFactors, ((G.restrictRows test sg).map (CRT.red p)).LocalInputs :=
    fun p => (hcov.map (CRT.red p)).local_inputs (hl p)
  obtain ⟨he, hb⟩ := run_certified (G.restrictRows test sg) hl' tests signs cols ops ht hs hc hi
  exact ⟨he, Nat.add_le_add (neighbor_bound tests signs ops (signEdges ∘ sg)
    (fun i => opEdges i ∘ test) cols d hds hdo) hb⟩

end Solvers

end BinaryHecke.Sparse.Cost
