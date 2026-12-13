import Mathlib

/-!
# Summing ordered products over descending paths of cube faces

Fix a terminal face. All coordinates fixed on a path to that face take
their values from it. Thus a subproblem has an already fixed set `A`
and a set `S` of coordinates still to fix. An edge `w A i` fixes `i`.
The semiring may be noncommutative, for example a square matrix ring.

The algorithm scans subsets with a binary recursion and holds one partial
sum while it computes the other. For each accepted middle face it computes
the two shorter path sums afresh. A `Run` records the arithmetic value, the number
of leaves and binary operations together, and the height of this depth-first
evaluation. In particular the counters include additions of zeros on discarded
branches. They count abstract operations and frames. The paper separately
bounds the bit cost of a matrix operation, a subset test and an edge call.

* `eval_spec` gives the permutation sum with size and height bounds.
* `cube_spec` recovers the root from a one-step recurrence on all faces.
* `column_transfer` transports a column recurrence to modular arithmetic
  after uniformly scaling every local entry.
-/

namespace FacePaths

open Finset

variable {ι R : Type*}

/-- A result with its tree size and height. A depth-first evaluation retains
at most one pending operand and the current subproblem in each frame. -/
structure Run (R : Type*) where
  val : R
  work : ℕ
  stack : ℕ

def leaf (x : R) : Run R := ⟨x, 1, 1⟩

def join (op : R → R → R) (a b : Run R) : Run R :=
  ⟨op a.val b.val, a.work + b.work + 1, max a.stack b.stack + 1⟩

private def Within (x : Run R) (h : ℕ) : Prop :=
  x.work + 1 ≤ 2 ^ h ∧ x.stack ≤ h

private theorem within_mono {x : Run R} {h k : ℕ} (hx : Within x h) (hk : h ≤ k) :
    Within x k :=
  ⟨hx.1.trans (Nat.pow_le_pow_right (by decide) hk), hx.2.trans hk⟩

private theorem within_leaf (x : R) {h : ℕ} (hh : 1 ≤ h) : Within (leaf x) h :=
  within_mono (h := 1) (by simp [Within, leaf]) hh

private theorem within_join (op : R → R → R) {x y : Run R} {h : ℕ}
    (hx : Within x h) (hy : Within y h) : Within (join op x y) (h+1) := by
  rcases hx with ⟨h₁, h₂⟩
  rcases hy with ⟨h₃, h₄⟩
  simp only [Within, join, pow_succ]
  omega

section Traversal

variable [DecidableEq ι] [AddCommMonoid R]

/-- Traverse the exclusion branch, then the inclusion branch.
The sorted list of coordinates is the only input list. -/
def visit : List ι → (Finset ι → Run R) → Run R
  | [], f => f ∅
  | i :: xs, f => join (· + ·) (visit xs f) (visit xs (fun T => f (insert i T)))

theorem visit_val (xs : List ι) (hx : xs.Nodup) (f : Finset ι → Run R) :
    (visit xs f).val = ∑ T ∈ xs.toFinset.powerset, (f T).val := by
  induction xs generalizing f with
  | nil => simp [visit]
  | cons i xs ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hx
    have h : i ∉ xs.toFinset := by simpa using hi
    rw [visit, List.toFinset_cons, sum_powerset_insert h]
    simp only [join, ih hn]

/-- The tree size plus one is additive across a binary branch. This
identity measures the traversal using the costs of the actual callbacks. -/
theorem visit_work (xs : List ι) (hx : xs.Nodup) (f : Finset ι → Run R) :
    (visit xs f).work + 1 = ∑ T ∈ xs.toFinset.powerset, ((f T).work + 1) := by
  induction xs generalizing f with
  | nil => simp [visit]
  | cons i xs ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hx
    have h : i ∉ xs.toFinset := by simpa using hi
    rw [visit, List.toFinset_cons, sum_powerset_insert h, ← ih hn f,
      ← ih hn (fun T => f (insert i T))]
    simp only [join]
    omega

private theorem visit_within (xs : List ι) (f : Finset ι → Run R) (h : ℕ)
    (hf : ∀ T ⊆ xs.toFinset, Within (f T) h) :
    Within (visit xs f) (h + xs.length) := by
  induction xs generalizing f with
  | nil => exact hf ∅ (empty_subset _)
  | cons i xs ih =>
    rw [visit, List.length_cons, ← Nat.add_assoc]
    apply within_join
    · apply ih
      intro T hT
      exact hf T (hT.trans (by simp))
    · apply ih
      intro T hT
      exact hf (insert i T) (by simpa only [List.toFinset_cons] using
        (insert_subset_insert i hT : insert i T ⊆ insert i xs.toFinset))

end Traversal

section Evaluator

variable [LinearOrder ι] [Semiring R]

/-- For a coordinate gap of zero or one, use a single leaf. -/
def direct (w : Finset ι → ι → R) (A S : Finset ι) : Run R :=
  if h : S.Nonempty then leaf (w A (S.min' h)) else leaf 1

/-- The recursion budget is an ordinary natural number. The public evaluator
supplies the cardinality of the gap, so zero budget occurs only at a leaf. -/
def descend (w : Finset ι → ι → R) : ℕ → Finset ι → Finset ι → Run R
  | 0, A, S => direct w A S
  | n+1, A, S =>
    if S.card ≤ 1 then direct w A S else
      visit (S.sort (· ≤ ·)) fun T =>
        if T.card = S.card / 2 then
          join (· * ·) (descend w n A T) (descend w n (A ∪ T) (S \ T))
        else leaf 0

/-- Evaluate the descending paths in one interval of the face lattice. -/
def eval (w : Finset ι → ι → R) (A S : Finset ι) : Run R :=
  descend w S.card A S

private theorem direct_within (w : Finset ι → ι → R) (A S : Finset ι) :
    Within (direct w A S) 1 := by
  unfold direct
  split <;> exact within_leaf _ le_rfl

private theorem descend_within (w : Finset ι → ι → R) (n : ℕ) (A S : Finset ι) :
    Within (descend w n A S) (4 * S.card + 1) := by
  induction n generalizing A S with
  | zero =>
    rw [descend]
    exact within_mono (direct_within w A S) (by omega)
  | succ n ih =>
    rw [descend]
    split
    · exact within_mono (direct_within w A S) (by omega)
    · let d := S.card - S.card / 2
      refine within_mono (visit_within _ _ (4 * d + 1 + 1) ?_) ?_
      · intro T hT
        rw [sort_toFinset] at hT
        have hc := card_sdiff_of_subset hT
        split
        · apply within_join
          · exact within_mono (ih A T) (by dsimp [d]; omega)
          · exact within_mono (ih (A ∪ T) (S \ T)) (by dsimp [d]; omega)
        · exact within_leaf _ (by omega)
      · rw [length_sort]
        dsimp [d]
        omega

/-- The leaf and operation count is below twice 16^s. Every rejected
mask contributes a zero leaf. -/
theorem eval_cost (w : Finset ι → ι → R) (A S : Finset ι) :
    (eval w A S).work + 1 ≤ 2 ^ (4 * S.card + 1) ∧
    (eval w A S).stack ≤ 4 * S.card + 1 :=
  descend_within w S.card A S

/-- The first two arguments of the transition are the fixed set and the
subset fixed at one. The last two are a new coordinate and its value. -/
def edgeAt (w : Finset ι → Finset ι → ι → Bool → R)
    (U A : Finset ι) (i : ι) : R :=
  w A (A ∩ U) i (decide (i ∈ U))

/-- Sum the contributions of all vertices, encoded by their sets of ones.
Repeated columns provide a square matrix representation of a vector. -/
def cube (w : Finset ι → Finset ι → ι → Bool → R)
    (v : Finset ι → R) (S : Finset ι) : Run R :=
  visit (S.sort (· ≤ ·)) fun U =>
    join (· * ·) (eval (edgeAt w U) ∅ S) (leaf (v U))

/-- The full sweep, including each final multiplication and the vertex sum. -/
theorem cube_cost (w : Finset ι → Finset ι → ι → Bool → R)
    (v : Finset ι → R) (S : Finset ι) :
    (cube w v S).work + 1 ≤ 2 ^ (5 * S.card + 2) ∧
    (cube w v S).stack ≤ 5 * S.card + 2 := by
  change Within (cube w v S) _
  unfold cube
  refine within_mono (visit_within _ _ (4 * S.card + 1 + 1) ?_) ?_
  · intro U _
    apply within_join
    · exact eval_cost _ _ _
    · exact within_leaf _ (by omega)
  · rw [length_sort]
    omega

end Evaluator

section Paths

variable [DecidableEq ι] [Semiring R]

/-- The ordinary path sum is a mathematical specification. Take a first
coordinate, multiply on the left by its transition, then continue without
that coordinate. With length equal to the size of the set, this visits
each possible ordering once. -/
def steps (w : Finset ι → ι → R) : ℕ → Finset ι → Finset ι → R
  | 0, _, _ => 1
  | n+1, A, S => ∑ i ∈ S, w A i * steps w n (insert i A) (S.erase i)

def paths (w : Finset ι → ι → R) (A S : Finset ι) : R :=
  steps w S.card A S

@[simp] theorem paths_empty (w : Finset ι → ι → R) (A : Finset ι) :
    paths w A ∅ = 1 := by
  simp [paths, steps]

theorem paths_first (w : Finset ι → ι → R) (A S : Finset ι) (hS : S.Nonempty) :
    paths w A S = ∑ i ∈ S, w A i * paths w (insert i A) (S.erase i) := by
  have h := card_pos.mpr hS
  unfold paths
  conv_lhs => rw [show S.card = S.card - 1 + 1 by omega, steps]
  refine sum_congr rfl fun i hi => ?_
  rw [card_erase_of_mem hi]

@[simp] theorem paths_singleton (w : Finset ι → ι → R) (A : Finset ι) (i : ι) :
    paths w A {i} = w A i := by
  rw [paths_first w A _ (singleton_nonempty i)]
  simp

/-- Sanity check on multiplicities. All weights one give exactly s!
summands, although the balanced algorithm has only exponentially many nodes. -/
theorem paths_ones (A S : Finset ι) :
    paths (fun _ _ => (1 : ℕ)) A S = S.card.factorial := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases h : S.Nonempty
    · rw [paths_first _ _ _ h]
      calc
        _ = ∑ _i ∈ S, (S.card - 1).factorial := by
          refine sum_congr rfl fun i hi => ?_
          rw [one_mul, ih _ (erase_ssubset hi), card_erase_of_mem hi]
        _ = S.card.factorial := by
          have hp := card_pos.mpr h
          rw [sum_const, smul_eq_mul]
          have e := Nat.factorial_succ (S.card - 1)
          rw [Nat.sub_add_cancel hp] at e
          exact e.symm
    · simp [not_nonempty_iff_eq_empty.mp h]

/-- Mark the first coordinate of a nonempty middle set. Removing it leaves
a k-subset of the remaining coordinates, and insertion is the inverse. -/
theorem mark_first (S : Finset ι) (k : ℕ) (f : Finset ι → ι → R) :
    (∑ T ∈ powersetCard (k+1) S, ∑ i ∈ T, f T i) =
      ∑ i ∈ S, ∑ U ∈ powersetCard k (S.erase i), f (insert i U) i := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij'
    (fun p _ => ⟨p.2, p.1.erase p.2⟩)
    (fun q _ => ⟨insert q.1 q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T,i⟩ h
    simp only [mem_sigma, mem_powersetCard] at h ⊢
    exact ⟨h.1.1 h.2, erase_subset_erase _ h.1.1,
      by rw [card_erase_of_mem h.2, h.1.2, Nat.add_sub_cancel]⟩
  · rintro ⟨i,U⟩ h
    simp only [mem_sigma, mem_powersetCard] at h ⊢
    have hU : i ∉ U := fun hi => (mem_erase.mp (h.2.1 hi)).1 rfl
    exact ⟨⟨insert_subset h.1 (h.2.1.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hU, h.2.2]⟩, mem_insert_self _ _⟩
  · rintro ⟨T,i⟩ h
    simp only [mem_sigma] at h
    simp only [insert_erase h.2]
  · rintro ⟨i,U⟩ h
    simp only [mem_sigma, mem_powersetCard] at h
    have hU : i ∉ U := fun hi => (mem_erase.mp (h.2.1 hi)).1 rfl
    simp only [erase_insert hU]
  · rintro ⟨T,i⟩ h
    simp only [mem_sigma] at h
    simp only [insert_erase h.2]

/-- Split every product after its first k factors, retaining their order.
No interchange of two factors is used. -/
theorem paths_split (w : Finset ι → ι → R) (A S : Finset ι)
    (k : ℕ) (hk : k ≤ S.card) :
    paths w A S =
      ∑ T ∈ powersetCard k S, paths w A T * paths w (A ∪ T) (S \ T) := by
  induction k generalizing A S with
  | zero => simp
  | succ k ih =>
    have hS := card_pos.mp (show 0 < S.card by omega)
    calc
      paths w A S =
          ∑ i ∈ S, w A i * ∑ U ∈ powersetCard k (S.erase i),
            paths w (insert i A) U *
              paths w (insert i A ∪ U) (S.erase i \ U) := by
        rw [paths_first w A S hS]
        refine sum_congr rfl fun i hi => ?_
        rw [ih (insert i A) (S.erase i) (by rw [card_erase_of_mem hi]; omega)]
      _ = ∑ T ∈ powersetCard (k+1) S, ∑ i ∈ T,
            (w A i * paths w (insert i A) (T.erase i)) *
              paths w (A ∪ T) (S \ T) := by
        rw [mark_first S k (fun T i =>
          (w A i * paths w (insert i A) (T.erase i)) * paths w (A ∪ T) (S \ T))]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun U hU => ?_
        have hi : i ∉ U := fun h => (mem_erase.mp ((mem_powersetCard.mp hU).1 h)).1 rfl
        have hA : insert i A ∪ U = A ∪ insert i U := by ext x; simp
        have hB : S.erase i \ U = S \ insert i U := by ext x; simp; tauto
        rw [erase_insert hi, hA, hB, mul_assoc]
      _ = _ := by
        refine sum_congr rfl fun T hT => ?_
        have hpos : 0 < T.card := by rw [(mem_powersetCard.mp hT).2]; omega
        rw [← sum_mul, ← paths_first _ _ _ (card_pos.mp hpos)]

end Paths

section Orders

variable [LinearOrder ι] [Semiring R]

/-- Used only to specify the answer. The evaluator never calls `permutations`. -/
def orders (S : Finset ι) : Finset (List ι) :=
  (S.sort (· ≤ ·)).permutations.toFinset

theorem mem_orders {xs : List ι} {S : Finset ι} :
    xs ∈ orders S ↔ xs.Nodup ∧ xs.toFinset = S := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.symm.nodup (sort_nodup _ _), ?_⟩
    ext i
    rw [List.mem_toFinset, h.mem_iff, mem_sort]
  · rintro ⟨hn, he⟩
    exact List.perm_of_nodup_nodup_toFinset_eq hn (sort_nodup _ _) (by rw [he, sort_toFinset])

theorem cons_mem_orders {xs : List ι} {S : Finset ι} {i : ι} :
    i :: xs ∈ orders S ↔ i ∈ S ∧ xs ∈ orders (S.erase i) := by
  rw [mem_orders, mem_orders, List.nodup_cons, List.toFinset_cons]
  constructor
  · rintro ⟨⟨hi,hn⟩,rfl⟩
    exact ⟨mem_insert_self _ _, hn, (erase_insert (by simpa using hi)).symm⟩
  · rintro ⟨hi,hn,he⟩
    have hm : i ∉ xs.toFinset := by rw [he]; exact notMem_erase _ _
    exact ⟨⟨by simpa using hm, hn⟩, by rw [he, insert_erase hi]⟩

/-- Multiply in the supplied order, changing the current face after each edge. -/
def along (w : Finset ι → ι → R) (A : Finset ι) : List ι → R
  | [] => 1
  | i :: xs => w A i * along w (insert i A) xs

theorem paths_orders (w : Finset ι → ι → R) (A S : Finset ι) :
    paths w A S = ∑ xs ∈ orders S, along w A xs := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases h : S.Nonempty
    · calc
        paths w A S = ∑ i ∈ S, ∑ xs ∈ orders (S.erase i),
            w A i * along w (insert i A) xs := by
          rw [paths_first w A S h]
          refine sum_congr rfl fun i hi => ?_
          rw [ih _ (erase_ssubset hi), mul_sum]
        _ = _ := by
          rw [sum_sigma']
          refine sum_bij (fun p _ => p.1 :: p.2) ?_ ?_ ?_ ?_
          · exact fun _ hm => cons_mem_orders.mpr (mem_sigma.mp hm)
          · rintro ⟨i,xs⟩ _ ⟨j,ys⟩ _ he
            change i :: xs = j :: ys at he
            cases he
            rfl
          · rintro (_ | ⟨i,xs⟩) hm
            · exact (h.ne_empty (mem_orders.mp hm).2.symm).elim
            · exact ⟨⟨i,xs⟩, mem_sigma.mpr (cons_mem_orders.mp hm), rfl⟩
          · exact fun _ _ => rfl
    · simp [not_nonempty_iff_eq_empty.mp h, orders, along]

end Orders

section Correctness

variable [LinearOrder ι] [Semiring R]

private theorem direct_val (w : Finset ι → ι → R) (A S : Finset ι)
    (h : S.card ≤ 1) :
    (direct w A S).val = paths w A S := by
  rcases eq_or_lt_of_le h with h | h
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    simp [direct, leaf]
  · have he : S = ∅ := card_eq_zero.mp (by omega)
    simp [he, direct, leaf]

private theorem descend_val (w : Finset ι → ι → R) (n : ℕ) (A S : Finset ι)
    (hn : S.card ≤ n) :
    (descend w n A S).val = paths w A S := by
  induction n generalizing A S with
  | zero =>
    rw [descend]
    exact direct_val w A S (by omega)
  | succ n ih =>
    rw [descend]
    split
    · exact direct_val w A S (by omega)
    · rw [visit_val _ (sort_nodup _ _), sort_toFinset,
        paths_split w A S (S.card / 2) (by omega),
        powersetCard_eq_filter, sum_filter]
      refine sum_congr rfl fun T hT => ?_
      by_cases h : T.card = S.card / 2
      · have hc := card_sdiff_of_subset (mem_powerset.mp hT)
        simp only [if_pos h, join, ih A T (by omega), ih (A ∪ T) (S \ T) (by omega)]
      · simp only [if_neg h, leaf]

/-- The streamed, balanced evaluator equals the full sum of ordered products. -/
theorem eval_correct (w : Finset ι → ι → R) (A S : Finset ι) :
    (eval w A S).val = paths w A S :=
  descend_val w S.card A S le_rfl

/-- The evaluator sums the product along each permutation exactly once. -/
theorem eval_orders (w : Finset ι → ι → R) (A S : Finset ι) :
    (eval w A S).val = ∑ xs ∈ orders S, along w A xs :=
  (eval_correct w A S).trans (paths_orders w A S)

/-- Unconditional correctness and resource bounds for one interval. -/
theorem eval_spec (w : Finset ι → ι → R) (A S : Finset ι) :
    let t := eval w A S
    t.val = ∑ xs ∈ orders S, along w A xs ∧
      t.work + 1 ≤ 2 ^ (4 * S.card + 1) ∧ t.stack ≤ 4 * S.card + 1 :=
  ⟨eval_orders w A S, eval_cost w A S⟩

/-- The middle-face identity also holds with the evaluator on both sides. -/
theorem eval_split (w : Finset ι → ι → R) (A S : Finset ι)
    (k : ℕ) (hk : k ≤ S.card) :
    (eval w A S).val = ∑ T ∈ powersetCard k S,
      (eval w A T).val * (eval w (A ∪ T) (S \ T)).val := by
  simp only [eval_correct]
  exact paths_split w A S k hk

omit [LinearOrder ι] in
/-- There is one admissible split per subset of the prescribed size. -/
theorem middle_count (S : Finset ι) :
    (powersetCard (S.card / 2) S).card = S.card.choose (S.card / 2) :=
  card_powersetCard _ _

/-- The exact count obtained by replacing each accepted split at this
level of the scanner by one and every discarded mask by zero. -/
theorem middle_visits (S : Finset ι) :
    (visit (S.sort (· ≤ ·))
      (fun T => leaf (if T.card = S.card / 2 then (1 : ℕ) else 0))).val =
    S.card.choose (S.card / 2) := by
  rw [visit_val _ (sort_nodup _ _), sort_toFinset]
  simp only [leaf]
  rw [← sum_filter, ← powersetCard_eq_filter, sum_const, smul_eq_mul, mul_one]
  exact middle_count S

theorem cube_val (w : Finset ι → Finset ι → ι → Bool → R)
    (v : Finset ι → R) (S : Finset ι) :
    (cube w v S).val = ∑ U ∈ S.powerset, paths (edgeAt w U) ∅ S * v U := by
  rw [cube, visit_val _ (sort_nodup _ _), sort_toFinset]
  simp only [join, leaf, eval_correct]

end Correctness

section Cube

variable [LinearOrder ι] [Semiring R]

/-- Expand the moment column of a face against all its vertices.
`A` is fixed, `B ⊆ A` records the ones, and `S` is free. -/
def expand (w : Finset ι → Finset ι → ι → Bool → R)
    (v : Finset ι → R) (A B S : Finset ι) : R :=
  ∑ U ∈ S.powerset, paths (edgeAt w (B ∪ U)) A S * v (B ∪ U)

@[simp] theorem expand_empty (w : Finset ι → Finset ι → ι → Bool → R)
    (v : Finset ι → R) (A B : Finset ι) : expand w v A B ∅ = v B := by
  simp [expand]

private theorem split_vertices {S : Finset ι} {i : ι} (hi : i ∈ S)
    (f : Finset ι → R) :
    ∑ U ∈ S.powerset, f U =
      (∑ U ∈ (S.erase i).powerset, f U) +
      ∑ U ∈ (S.erase i).powerset, f (insert i U) := by
  simpa only [insert_erase hi] using sum_powerset_insert (notMem_erase i S) f

private theorem fixed_ones {A B S T : Finset ι} (hA : Disjoint A S) (hB : B ⊆ A)
    (hT : T ⊆ S) : A ∩ (B ∪ T) = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨ha,hu⟩ := mem_inter.mp hx
    exact (mem_union.mp hu).resolve_right fun ht => disjoint_left.mp hA ha (hT ht)
  · intro hx
    exact mem_inter.mpr ⟨hB hx, mem_union_left _ hx⟩

/-- Regrouping paths by their first edge and splitting the final vertex
according to its bit at that coordinate gives the original face recurrence. -/
theorem expand_first (w : Finset ι → Finset ι → ι → Bool → R)
    (v : Finset ι → R) (A B S : Finset ι) (hA : Disjoint A S)
    (hB : B ⊆ A) (hS : S.Nonempty) :
    expand w v A B S = ∑ i ∈ S,
      (w A B i false * expand w v (insert i A) B (S.erase i) +
       w A B i true * expand w v (insert i A) (insert i B) (S.erase i)) := by
  unfold expand
  simp_rw [paths_first _ A S hS, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [split_vertices hi, mul_sum, mul_sum]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun U hU => ?_
    have h := mem_powerset.mp hU
    have h0 : i ∉ B ∪ U := by
      intro ha
      rcases mem_union.mp ha with h' | h'
      · exact disjoint_left.mp hA (hB h') hi
      · exact (mem_erase.mp (h h')).1 rfl
    have hw : edgeAt w (B ∪ U) A i = w A B i false := by
      simp [edgeAt, fixed_ones hA hB (h.trans (erase_subset _ _)), h0]
    rw [hw, mul_assoc]
  · refine sum_congr rfl fun U hU => ?_
    have h := mem_powerset.mp hU
    have h1 : insert i U ⊆ S := insert_subset hi (h.trans (erase_subset _ _))
    have hw : edgeAt w (B ∪ insert i U) A i = w A B i true := by
      simp only [edgeAt, fixed_ones hA hB h1, mem_union, mem_insert, true_or,
        or_true, decide_true]
    have hu : B ∪ insert i U = insert i B ∪ U := by ext x; simp
    rw [hw, hu, mul_assoc]

/-- One-step equation on every nonvertex face of the cube on coordinates
`J`. The value of a vertex with ones `B` is simply `q J B`. -/
def Recurrence (w : Finset ι → Finset ι → ι → Bool → R)
    (q : Finset ι → Finset ι → R) (J : Finset ι) : Prop :=
  ∀ A B, A ⊆ J → B ⊆ A → (J \ A).Nonempty →
    q A B = ∑ i ∈ J \ A,
      (w A B i false * q (insert i A) B + w A B i true * q (insert i A) (insert i B))

/-- Recover any face satisfying the one-step equations from its vertex data. -/
theorem expand_correct {w : Finset ι → Finset ι → ι → Bool → R}
    {q : Finset ι → Finset ι → R} {J : Finset ι} (hr : Recurrence w q J)
    (A B : Finset ι) (ha : A ⊆ J) (hb : B ⊆ A) :
    expand w (q J) A B (J \ A) = q A B := by
  generalize hs : J \ A = S
  induction S using Finset.strongInductionOn generalizing A B with
  | _ S ih =>
    by_cases h : S.Nonempty
    · have hd : Disjoint A S := by
        rw [← hs]
        exact disjoint_left.mpr fun _ hm hn => (mem_sdiff.mp hn).2 hm
      rw [expand_first w (q J) A B S hd hb h]
      conv_rhs => rw [hr A B ha hb (by rw [hs]; exact h), hs]
      refine sum_congr rfl fun i hi => ?_
      have hiJ : i ∈ J := (mem_sdiff.mp (hs.symm ▸ hi : i ∈ J \ A)).1
      have hA := insert_subset hiJ ha
      have hT : J \ insert i A = S.erase i := by rw [sdiff_insert, hs]
      rw [ih _ (erase_ssubset hi) (insert i A) B hA (hb.trans (subset_insert _ _)) hT,
          ih _ (erase_ssubset hi) (insert i A) (insert i B) hA (insert_subset_insert i hb) hT]
    · have hS := not_nonempty_iff_eq_empty.mp h
      have hAJ := Subset.antisymm ha (sdiff_eq_empty_iff_subset.mp (hs.trans hS))
      rw [hS, expand_empty, hAJ]

/-- The depth-first traversal uses the original transition matrices and
only calls the given value function at vertices. -/
theorem cube_correct {w : Finset ι → Finset ι → ι → Bool → R}
    {q : Finset ι → Finset ι → R} {J : Finset ι} (hr : Recurrence w q J) :
    (cube w (q J) J).val = q ∅ ∅ := by
  rw [cube_val]
  simpa only [expand, sdiff_empty, empty_union] using
    expand_correct hr ∅ ∅ (empty_subset _) (empty_subset _)

/-- Simultaneous result for the very same arithmetic traversal. -/
theorem cube_spec {w : Finset ι → Finset ι → ι → Bool → R}
    {q : Finset ι → Finset ι → R} {J : Finset ι} (hr : Recurrence w q J) :
    let t := cube w (q J) J
    t.val = q ∅ ∅ ∧ t.work + 1 ≤ 2 ^ (5 * J.card + 2) ∧ t.stack ≤ 5 * J.card + 2 :=
  ⟨cube_correct hr, cube_cost w (q J) J⟩

end Cube

section Transport

variable [DecidableEq ι] [Semiring R]

/-- There is one common factor per edge, even when the edges do not commute. -/
theorem paths_scale (w : Finset ι → ι → R) (A S : Finset ι) (c : ℕ) :
    paths (fun F i => (c : R) * w F i) A S = (c : R) ^ S.card * paths w A S := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases h : S.Nonempty
    · rw [paths_first _ A S h, paths_first w A S h, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [ih _ (erase_ssubset hi), card_erase_of_mem hi,
        ((Nat.cast_commute c (w A i)).symm.pow_right _).mul_mul_mul_comm,
        ← pow_succ', Nat.sub_add_cancel (card_pos.mpr h)]
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem paths_map {T : Type*} [Semiring T] (φ : R →+* T)
    (w : Finset ι → ι → R) (A S : Finset ι) :
    φ (paths w A S) = paths (fun F i => φ (w F i)) A S := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases h : S.Nonempty
    · rw [paths_first w A S h, paths_first _ A S h, map_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [map_mul, ih _ (erase_ssubset hi)]
    · simp [not_nonempty_iff_eq_empty.mp h]

/-- Equality of transition data is required only on reachable edges. -/
theorem paths_congr {w w' : Finset ι → ι → R} {A S J : Finset ι}
    (ha : A ⊆ J) (hs : S ⊆ J) (hd : Disjoint A S)
    (hw : ∀ F ⊆ J, ∀ i ∈ J \ F, w F i = w' F i) :
    paths w A S = paths w' A S := by
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases h : S.Nonempty
    · rw [paths_first _ A S h, paths_first _ A S h]
      refine sum_congr rfl fun i hi => ?_
      have hi' : i ∈ J \ A :=
        mem_sdiff.mpr ⟨hs hi, fun h' => disjoint_left.mp hd h' hi⟩
      have hd' : Disjoint (insert i A) (S.erase i) := by
        refine disjoint_left.mpr fun j hj h' => ?_
        obtain ⟨hne, hm⟩ := mem_erase.mp h'
        exact disjoint_left.mp hd ((mem_insert.mp hj).resolve_left hne) hm
      rw [hw A ha i hi', ih _ (erase_ssubset hi)
        (insert_subset (hs hi) ha) ((erase_subset _ _).trans hs) hd']
    · simp [not_nonempty_iff_eq_empty.mp h]

end Transport

section CubeTransport

variable [LinearOrder ι] [Semiring R]

/-- There are s transition matrices and one terminal column. -/
theorem cube_scale (w : Finset ι → Finset ι → ι → Bool → R)
    (v : Finset ι → R) (J : Finset ι) (c : ℕ) :
    (cube (fun A B i b => (c : R) * w A B i b) (fun B => (c : R) * v B) J).val =
      (c : R) ^ (J.card + 1) * (cube w v J).val := by
  rw [cube_val, cube_val, mul_sum]
  refine sum_congr rfl fun U _ => ?_
  change paths (fun F i => (c : R) * edgeAt w U F i) ∅ J * _ = _
  rw [paths_scale, (Nat.cast_commute c (paths (edgeAt w U) ∅ J)).symm.mul_mul_mul_comm,
    pow_succ]

theorem cube_map {T : Type*} [Semiring T] (φ : R →+* T)
    (w : Finset ι → Finset ι → ι → Bool → R) (v : Finset ι → R) (J : Finset ι) :
    φ (cube w v J).val =
      (cube (fun A B i b => φ (w A B i b)) (fun B => φ (v B)) J).val := by
  rw [cube_val, cube_val, map_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [map_mul, paths_map]
  rfl

theorem cube_congr {w w' : Finset ι → Finset ι → ι → Bool → R}
    {v v' : Finset ι → R} {J : Finset ι}
    (hw : ∀ A ⊆ J, ∀ B ⊆ A, ∀ i ∈ J \ A, ∀ b, w A B i b = w' A B i b)
    (hv : ∀ B ⊆ J, v B = v' B) :
    (cube w v J).val = (cube w' v' J).val := by
  rw [cube_val, cube_val]
  refine sum_congr rfl fun U hU => ?_
  rw [hv U (mem_powerset.mp hU)]
  congr 1
  apply paths_congr (empty_subset J) (Subset.refl J) (disjoint_empty_left _)
  exact fun F hF i hi => hw F hF (F ∩ U) inter_subset_left i hi _

/-- The edge and vertex routines may be supplied independently of the
abstract solution of the recurrence. -/
theorem from_vertices {w : Finset ι → Finset ι → ι → Bool → R}
    {q : Finset ι → Finset ι → R} {J : Finset ι}
    (hr : Recurrence w q J) (v : Finset ι → R) (hv : ∀ B ⊆ J, v B = q J B) :
    (cube w v J).val = q ∅ ∅ := by
  rw [cube_congr (w' := w) (fun _ _ _ _ _ _ _ => rfl) hv, cube_correct hr]

end CubeTransport

section Denominators

variable [LinearOrder ι] [Semiring R] {T U : Type*} [Semiring T] [Semiring U]

/-- A common scaling makes the local data lie in a subring `T` admitting a
map to the finite coefficient ring `U`. For example `T` can use odd
denominators, while the original recurrence over `R` uses rational data.

Only the final value after multiplication by `D` must have the specified
representative `z`. No numerator bound or denominator for any intermediate
path product is needed. This theorem also charges the modular traversal. -/
theorem dyadic_transfer
    (embed : T →+* R) (hinj : Function.Injective embed) (red : T →+* U)
    {w : Finset ι → Finset ι → ι → Bool → R}
    {q : Finset ι → Finset ι → R} {J : Finset ι}
    (hr : Recurrence w q J) (h D : ℕ) (z : T) (hz : (D : R) * q ∅ ∅ = embed z)
    (W : Finset ι → Finset ι → ι → Bool → T) (V : Finset ι → T)
    (hw : ∀ A ⊆ J, ∀ B ⊆ A, ∀ i ∈ J \ A, ∀ b,
      embed (W A B i b) = (2 : R) ^ h * w A B i b)
    (hv : ∀ B ⊆ J, embed (V B) = (2 : R) ^ h * q J B) :
    let t := cube (fun A B i b => red (W A B i b)) (fun B => red (V B)) J
    (D : U) * t.val = (2 : U) ^ (h * (J.card + 1)) * red z ∧
      t.work + 1 ≤ 2 ^ (5 * J.card + 2) ∧ t.stack ≤ 5 * J.card + 2 := by
  have he : embed (cube W V J).val = (2 : R) ^ (h * (J.card + 1)) * q ∅ ∅ := by
    rw [cube_map]
    have hs := cube_scale w (q J) J (2 ^ h)
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, cube_correct hr] at hs
    exact (cube_congr hw hv).trans hs
  have hclear : (D : T) * (cube W V J).val = (2 : T) ^ (h * (J.card + 1)) * z := by
    apply hinj
    rw [map_mul, map_natCast, he, (Nat.cast_commute D _).left_comm, hz,
      map_mul, map_pow, map_ofNat]
  refine ⟨?_, cube_cost _ _ _⟩
  have hm := congrArg red hclear
  simpa only [map_mul, map_natCast, map_pow, map_ofNat, cube_map] using hm

end Denominators

section Columns

variable [LinearOrder ι] [Semiring R] {κ : Type*}

/-- Repeating a column permits transitions and vertices to live in one
square matrix ring. This does not change the asymptotic storage per frame. -/
def columns : (κ → R) →+ Matrix κ κ R where
  toFun v := Matrix.of fun i _ => v i
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

@[simp] theorem columns_apply (v : κ → R) (i j : κ) : columns v i j = v i := rfl

variable [Fintype κ]

theorem columns_mul (M : Matrix κ κ R) (v : κ → R) :
    columns (M.mulVec v) = M * columns v := by
  ext i j
  rfl

/-- A vector-valued recurrence with square padded transitions. -/
def ColumnRecurrence (w : Finset ι → Finset ι → ι → Bool → Matrix κ κ R)
    (q : Finset ι → Finset ι → κ → R) (J : Finset ι) : Prop :=
  ∀ A B, A ⊆ J → B ⊆ A → (J \ A).Nonempty →
    q A B = ∑ i ∈ J \ A,
      ((w A B i false).mulVec (q (insert i A) B) +
       (w A B i true).mulVec (q (insert i A) (insert i B)))

variable [DecidableEq κ]

theorem ColumnRecurrence.toRecurrence
    {w : Finset ι → Finset ι → ι → Bool → Matrix κ κ R}
    {q : Finset ι → Finset ι → κ → R} {J : Finset ι}
    (hr : ColumnRecurrence w q J) : Recurrence w (fun A B => columns (q A B)) J := by
  intro A B ha hb hs
  change columns (q A B) = _
  rw [hr A B ha hb hs, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_add, columns_mul, columns_mul]

/-- All columns of the computed result equal the desired vector. -/
theorem column_spec
    {w : Finset ι → Finset ι → ι → Bool → Matrix κ κ R}
    {q : Finset ι → Finset ι → κ → R} {J : Finset ι}
    (hr : ColumnRecurrence w q J) (v : Finset ι → κ → R)
    (hv : ∀ B ⊆ J, v B = q J B) :
    let t := cube w (fun B => columns (v B)) J
    (∀ i j, t.val i j = q ∅ ∅ i) ∧
      t.work + 1 ≤ 2 ^ (5 * J.card + 2) ∧ t.stack ≤ 5 * J.card + 2 := by
  refine ⟨?_, cube_cost _ _ _⟩
  intro i j
  have eq := from_vertices hr.toRecurrence (fun B => columns (v B))
    (fun B h => congrArg columns (hv B h))
  rw [eq]
  rfl

private theorem nat_mul_entry (x : ℕ) (M : Matrix κ κ R) (i j : κ) :
    ((x : Matrix κ κ R) * M) i j = (x : R) * M i j := by
  rw [← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]

private theorem two_pow_mul_entry (x : ℕ) (M : Matrix κ κ R) (i j : κ) :
    ((2 : Matrix κ κ R) ^ x * M) i j = (2 : R) ^ x * M i j := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using nat_mul_entry (2 ^ x) M i j

/-- Entrywise modular transport of the actual column recurrence.
The input hypotheses concern only the local entries and the final
denominator-cleared column. The reduction may have a nontrivial kernel. -/
theorem column_transfer {T U : Type*} [Semiring T] [Semiring U]
    (embed : T →+* R) (hinj : Function.Injective embed) (red : T →+* U)
    {w : Finset ι → Finset ι → ι → Bool → Matrix κ κ R}
    {q : Finset ι → Finset ι → κ → R} {J : Finset ι}
    (hr : ColumnRecurrence w q J) (h D : ℕ) (z : κ → T)
    (hz : ∀ i, (D : R) * q ∅ ∅ i = embed (z i))
    (W : Finset ι → Finset ι → ι → Bool → Matrix κ κ T) (V : Finset ι → κ → T)
    (hw : ∀ A ⊆ J, ∀ B ⊆ A, ∀ i ∈ J \ A, ∀ b r c,
      embed (W A B i b r c) = (2 : R) ^ h * w A B i b r c)
    (hv : ∀ B ⊆ J, ∀ r, embed (V B r) = (2 : R) ^ h * q J B r) :
    let t := cube (fun A B i b => red.mapMatrix (W A B i b))
      (fun B => red.mapMatrix (columns (V B))) J
    (∀ i j, (D : U) * t.val i j = (2 : U) ^ (h * (J.card + 1)) * red (z i)) ∧
      t.work + 1 ≤ 2 ^ (5 * J.card + 2) ∧ t.stack ≤ 5 * J.card + 2 := by
  have ha : Function.Injective (embed.mapMatrix (m := κ)) := Matrix.map_injective hinj
  have hz' : (D : Matrix κ κ R) * columns (q ∅ ∅) = embed.mapMatrix (columns z) := by
    ext i j
    rw [nat_mul_entry]
    exact hz i
  have hw' : ∀ A ⊆ J, ∀ B ⊆ A, ∀ i ∈ J \ A, ∀ b,
      embed.mapMatrix (W A B i b) = (2 : Matrix κ κ R) ^ h * w A B i b := by
    intro A ha' B hb i hi b
    ext r c
    rw [two_pow_mul_entry]
    exact hw A ha' B hb i hi b r c
  have hv' : ∀ B ⊆ J, embed.mapMatrix (columns (V B)) =
      (2 : Matrix κ κ R) ^ h * columns (q J B) := by
    intro B hb
    ext r c
    rw [two_pow_mul_entry]
    exact hv B hb r
  obtain ⟨hd, hc⟩ := dyadic_transfer embed.mapMatrix ha red.mapMatrix hr.toRecurrence h D
    (columns z) hz' W (fun B => columns (V B)) hw' hv'
  refine ⟨?_, hc⟩
  intro i j
  have e := congrArg (fun M : Matrix κ κ U => M i j) hd
  simpa only [nat_mul_entry, two_pow_mul_entry, RingHom.mapMatrix_apply, Matrix.map_apply,
    columns_apply] using e

end Columns

-- A zero-dimensional interval contributes the identity.
#guard (eval (fun _ _ => (7 : ℕ)) ∅ (∅ : Finset ℕ)).val == 1

-- Six orders of three transitions, with four coordinates already fixed.
#guard (eval (fun _ _ => (1 : ℕ)) (range 4) {4,5,6}).val == 6

-- The two paths have weights M N and 2 N M. Exchanging their factors
-- would exchange the diagonal entries of the resulting matrix.
#guard
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
  let N : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]
  let w (A : Finset ℕ) (i : ℕ) := if i = 0 then M else if A.card = 1 then N else 2*N
  let t := eval w ∅ {0,1}
  (t.val 0 0, t.val 0 1, t.val 1 0, t.val 1 1) == (4, 3, 3, 5)

-- For five free coordinates, the all-ones result is 32 times 5!.
#guard
  let t := cube (fun _ _ _ _ => (1 : ℕ)) (fun _ => 1) (range 5)
  (t.val, t.work, t.stack) == (3840, 21951, 20)

-- Two coordinates over Gaussian residues modulo 64 give 2(1+i)^2 = 4i.
#guard
  let z : QuadraticAlgebra (ZMod 64) (-1) 0 := QuadraticAlgebra.omega
  let t := cube (fun _ _ _ b => if b then z else 1) (fun _ => 1) (range 2)
  t.val.re == 0 && t.val.im == 4

end FacePaths
