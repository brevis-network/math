import DLog.Polyspace.BlockPlan

/-!
# Regenerating the auxiliary primes and their multipliers

All scans operate on indices. An inner pass regenerates a block of primes
at a time and combines its short vector with the reduced polynomial
accumulator. Omitting the target prime affects the two cofactor products
only. The scalar evaluation is made once in the outer step, after the
inner pass. The full finite sets and sorted lists serve as specifications
in the comparisons below.

The range bounds cover the scan indices, block buffer, CRT counters and
modular polynomial accumulator. Bit complexity of the arithmetic primitives,
temporary allocation during LLL and the analytic evaluator are separate.
-/

namespace PrefixBlocks.BlockStream

open Finset Polynomial
open DLog.AuxStream (findFirst findFirst_eq none_iff)
open scoped Classical

noncomputable section

variable {p m : ℕ} {I : Input p m} {S : Stock I}

/-! ## Selecting a shift by counting eligible primes -/

def rootIndex (I : Input p m) (r : ℕ) : Option ℕ :=
  findFirst (fun a => decide (I.usableRoot I.F (a : ZMod r))) r

def point (I : Input p m) (r : ℕ) : ZMod r := ((rootIndex I r).getD 0 : ℕ)

theorem point_eq (I : Input p m) : point I = Stock.point I := by
  funext r
  simp only [point, rootIndex, findFirst_eq, Stock.point, Input.roots, decide_eq_true_eq]

def test (I : Input p m) (r : ℕ) : Bool :=
  if r.Prime ∧ Odd r ∧ r ≠ p then (rootIndex I r).isSome else false

theorem rootIndex_some (I : Input p m) (r : ℕ) :
    (rootIndex I r).isSome = true ↔ (I.roots r).Nonempty := by
  rw [← Option.ne_none_iff_isSome, ne_eq, rootIndex, none_iff, nonempty_iff_ne_empty]
  simp only [Input.roots, decide_eq_true_eq]

theorem test_iff (I : Input p m) (r R : ℕ) :
    r < R+1 ∧ test I r = true ↔ r ∈ I.pool R := by
  rw [test, Input.pool, mem_filter, Nat.mem_primesLE, Nat.lt_succ_iff]
  split
  · rw [rootIndex_some]; tauto
  · simp only [Bool.false_eq_true, and_false, false_iff]; tauto

/-- One counter suffices for testing a proposed shift. -/
def tally (I : Input p m) (n : ℕ) : ℕ :=
  n.fold (fun r _ v => if test I r then v + 1 else v) 0

theorem tally_eq (I : Input p m) (n : ℕ) :
    tally I n = ((range n).filter fun r => test I r = true).card := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have h : n ∉ (range n).filter fun r => test I r = true := by simp
    rw [tally, Nat.fold_succ, range_add_one, filter_insert]
    unfold tally at ih
    rw [ih]
    split <;> simp only [card_insert_of_notMem h]

theorem tally_le (I : Input p m) (n : ℕ) : tally I n ≤ n := by
  rw [tally_eq]
  exact (card_filter_le _ _).trans_eq (card_range _)

theorem pool_eq (I : Input p m) (R : ℕ) :
    tally I (R+1) = (I.pool R).card := by
  rw [tally_eq]
  refine congrArg Finset.card ?_
  ext r
  rw [mem_filter, mem_range, test_iff]

def selected (I : Input p m) : ℕ :=
  (findFirst (fun b => decide (I.quota ≤ tally (I.shift b) (I.limit+1))) I.limit).getD 0

theorem selected_eq (I : Input p m) : selected I = I.selected := by
  simp only [selected, findFirst_eq, decide_eq_true_eq, pool_eq, Input.selected, Input.shifts]

/-! ## A cursor for increasing prime scans -/

/-- The expensive test is skipped below lo. After the first success,
findFirst ignores the remainder of the numerical range. -/
def next (I : Input p m) (R lo : ℕ) : ℕ :=
  (findFirst (fun r => if lo ≤ r then test I r else false) (R+1)).getD 0

/-- Number of retained primes. -/
def total (I : Input p m) := Stock.groups I * I.localBits

theorem total_bound (S : Stock I) : total I ≤ S.primes.card :=
  (Stock.group_bounds I).2.trans S.enough

theorem total_pos (I : Input p m) : 0 < total I :=
  Nat.mul_pos (Nat.succ_pos _) I.localBits_pos

theorem total_le (S : Stock I) : total I ≤ S.cap+1 := by
  apply (total_bound S).trans
  rw [Stock.primes, ← pool_eq]
  exact tally_le _ _

/-- The ordered finite set is used here only to specify the cursor. -/
def source (S : Stock I) (k : ℕ) : ℕ :=
  if h : k < S.primes.card then S.primes.orderEmbOfFin rfl ⟨k,h⟩ else 0

theorem source_mem {k : ℕ} (h : k < S.primes.card) : source S k ∈ S.primes := by
  rw [source, dif_pos h]
  exact orderEmbOfFin_mem _ _ _

theorem source_lt {j k : ℕ} (hj : j < S.primes.card) (hk : k < S.primes.card) :
    source S j < source S k ↔ j < k := by
  rw [source, source, dif_pos hj, dif_pos hk, OrderEmbedding.lt_iff_lt]
  rfl

theorem source_covers {r : ℕ} (hr : r ∈ S.primes) :
    ∃ k < S.primes.card, source S k = r := by
  have h : r ∈ Set.range (S.primes.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hr
  obtain ⟨i,rfl⟩ := h
  refine ⟨i.val,i.isLt,?_⟩
  rw [source, dif_pos i.isLt]

def cursor (S : Stock I) : ℕ → ℕ
  | 0 => 0
  | k+1 => source S k + 1

theorem cursor_le {k : ℕ} (hk : k ≤ S.primes.card) : cursor S k ≤ S.cap+1 := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [cursor]
    exact Nat.succ_le_succ (S.properties (source_mem hk)).2.2.2.1

theorem cursor_source {k : ℕ} (hk : k < S.primes.card) : cursor S k ≤ source S k := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [cursor]
    exact (source_lt (Nat.lt_of_succ_lt hk) hk).mpr (Nat.lt_succ_self _)

theorem next_eq {k : ℕ} (hk : k < S.primes.card) :
    next I S.cap (cursor S k) = source S k := by
  let A := (range (S.cap+1)).filter fun r =>
    (if cursor S k ≤ r then test I r else false) = true
  have mem (r : ℕ) : r ∈ A ↔ r ∈ S.primes ∧ cursor S k ≤ r := by
    rw [show A = _ from rfl, mem_filter, mem_range, Stock.primes, ← test_iff]
    split <;> simp_all only [Bool.false_eq_true, and_false, and_true]
  have hA : source S k ∈ A := (mem _).mpr ⟨source_mem hk, cursor_source hk⟩
  have hn : A.Nonempty := ⟨_,hA⟩
  rw [next, findFirst_eq]
  change DLog.Auxiliary.firstIndex A = _
  rw [DLog.Auxiliary.firstIndex, dif_pos hn]
  refine le_antisymm (min'_le _ _ hA) ?_
  obtain ⟨hr,hl⟩ := (mem _).mp (min'_mem A hn)
  obtain ⟨j,hj,he⟩ := source_covers hr
  rw [← he] at hl ⊢
  refine le_of_not_gt fun h => ?_
  have hjk := (source_lt hj hk).mp h
  cases k with
  | zero => omega
  | succ k =>
    rw [cursor] at hl
    have hkj := (source_lt (Nat.lt_of_succ_lt hk) hj).mp hl
    omega

/-- Search intervals of different scan steps are disjoint. Earlier
integer indices may be revisited only by the cheap lower-bound guard. -/
theorem intervals_disjoint {i j : ℕ} (hij : i < j) (hj : j < S.primes.card) :
    Disjoint (Icc (cursor S i) (source S i)) (Icc (cursor S j) (source S j)) := by
  have hlt : source S i < cursor S j := by
    cases j with
    | zero => omega
    | succ j =>
      rw [cursor]
      exact Nat.lt_succ_of_le (le_of_not_gt fun h =>
        (show ¬j < i by omega) ((source_lt (Nat.lt_of_succ_lt hj) (hij.trans hj)).mp h))
  exact disjoint_left.mpr fun _ hi hj' =>
    hlt.not_ge ((mem_Icc.mp hj').1.trans (mem_Icc.mp hi).2)

/-! ## A single block buffer -/

variable {α : Type*}

/-- Process n successive primes starting at a numerical lower bound. -/
def scan (I : Input p m) (R start : ℕ) (step : α → ℕ → α) (init : α) (n : ℕ) : ℕ × α :=
  n.fold (fun _ _ state =>
    let r := next I R state.1
    (r+1, step state.2 r)) (start,init)

theorem scan_succ (I : Input p m) (R start : ℕ) (step : α → ℕ → α) (init : α) (n : ℕ) :
    scan I R start step init (n+1) =
      let state := scan I R start step init n
      let r := next I R state.1
      (r+1, step state.2 r) := by
  rw [scan, Nat.fold_succ]
  rfl

theorem scan_cursor (S : Stock I) (step : α → ℕ → α) (init : α) {k n : ℕ}
    (h : k+n ≤ S.primes.card) :
    (scan I S.cap (cursor S k) step init n).1 = cursor S (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan_succ]
    dsimp only
    rw [ih (by omega), next_eq (by omega : k+n < S.primes.card)]
    rfl

def buffer (I : Input p m) (R start n : ℕ) : ℕ × Finset ℕ :=
  scan I R start (fun s r => insert r s) ∅ n

theorem buffer_eq (S : Stock I) {k n : ℕ} (h : k+n ≤ S.primes.card) :
    buffer I S.cap (cursor S k) n =
      (cursor S (k+n), (range n).image fun j => source S (k+j)) := by
  unfold buffer
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan_succ, ih (by omega), range_add_one, image_insert]
    dsimp only
    rw [next_eq (by omega : k+n < S.primes.card)]
    rfl

theorem buffer_bound (S : Stock I) {k n : ℕ} (h : k+n ≤ S.primes.card) (hn : n ≤ I.localBits) :
    let z := buffer I S.cap (cursor S k) n
    z.1 ≤ S.cap+1 ∧ z.2.card ≤ I.localBits ∧ (∀ r ∈ z.2, r ≤ S.cap) := by
  rw [buffer_eq S h]
  refine ⟨cursor_le h, card_image_le.trans ((card_range _).le.trans hn), ?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
  have hj' := mem_range.mp hj
  exact (S.properties (source_mem (by omega : k+j < S.primes.card))).2.2.2.1

theorem source_position (S : Stock I) (i : Fin (Stock.groups I)) (j : Fin I.localBits) :
    source S (i.val * I.localBits + j.val) = S.position (i,j) := by
  have h : i.val * I.localBits + j.val < S.primes.card := by
    apply lt_of_lt_of_le _ (total_bound S)
    rw [total, mul_comm i.val, add_comm]
    exact (finProdFinEquiv (i,j)).isLt
  rw [source, dif_pos h, Stock.position]
  congr 1
  apply Fin.ext
  rw [Fin.val_castLE, finProdFinEquiv_apply_val]
  exact (add_comm _ _).trans (congrArg (j.val + ·) (mul_comm _ _))

theorem full_buffer (S : Stock I) (i : Fin (Stock.groups I)) :
    buffer I S.cap (cursor S (i.val*I.localBits)) I.localBits =
      (cursor S ((i.val+1)*I.localBits), S.batch i) := by
  have h : (i.val+1)*I.localBits ≤ S.primes.card :=
    (Nat.mul_le_mul_right _ i.isLt).trans (total_bound S)
  rw [Nat.succ_mul] at h ⊢
  rw [buffer_eq S h]
  congr 1
  ext r
  constructor
  · intro hr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    exact mem_image.mpr ⟨⟨j,mem_range.mp hj⟩,mem_univ _, (source_position S i _).symm⟩
  · intro hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    exact mem_image.mpr ⟨j.val,mem_range.mpr j.isLt,source_position S i j⟩

/-! ## Rebuilding the short vector -/

/-- CRT inside a single block. Every root is found by the same numerical
scan as in the outer pass. -/
def combine (I : Input p m) (B : Finset ℕ) : ℕ :=
  if h : ∀ r ∈ B, Nat.Prime r then
    (Nat.chineseRemainderOfFinset (fun r => (point I r).val) id B
      (fun r hr => (h r hr).ne_zero)
      (fun _ hi _ hj hij => (Nat.coprime_primes (h _ hi) (h _ hj)).mpr hij)).val
  else 0

theorem combine_eq (S : Stock I) (i : Fin (Stock.groups I)) :
    combine I (S.batch i) = (S.combined i).val := by
  have h : ∀ r ∈ S.batch i, Nat.Prime r :=
    fun _ hr => (S.properties (S.batch_subset i hr)).1
  rw [combine, dif_pos h, point_eq]
  rfl

theorem block_range (S : Stock I) (i : Fin (Stock.groups I)) :
    combine I (S.batch i) < (∏ r ∈ S.batch i, r) ∧
      (∏ r ∈ S.batch i, r) ≤ S.cap^I.localBits := by
  rw [combine_eq S]
  exact ⟨S.combined_lt i,S.modulus_upper i⟩

/-- Compute the first reduced row afresh on every pass. The original
block with all its primes is always used for lattice reduction. -/
def vector (I : Input p m) (B : Finset ℕ) : ℤ[X] :=
  let b := ∏ r ∈ B, r
  let T := (combine I B : ℤ)
  let M := Blocks.Lattice.basis I.F b T m
  Blocks.Lattice.row I.F b T (BasisReduction.transform M) ⟨0,I.hm⟩

theorem vector_eq (S : Stock I) (i : Fin (Stock.groups I)) :
    vector I (S.batch i) = (S.block i).vector I.hm := by
  rw [vector, combine_eq S]
  rfl

/-! ## The inner pass -/

structure Inner (Q r : ℕ) where
  poly : (ZMod r)[X]
  localProduct : ZMod r
  targetProduct : ZMod Q

def initial (I : Input p m) (r : ℕ) : Inner (p^m) r :=
  ⟨1 %ₘ I.F.map (Int.castRingHom (ZMod r)),1,1⟩

/-- While combining the short vectors modulo r, simultaneously form
the two cofactor residues. Only the latter omit the target prime. -/
def update (I : Input p m) (r : ℕ) (s : Inner (p^m) r) (B : Finset ℕ) : Inner (p^m) r :=
  let φ := Int.castRingHom (ZMod r)
  let u := (vector I B).map φ
  ⟨s.poly * u %ₘ I.F.map φ,
    s.localProduct * ∏ j ∈ B.erase r, (j : ZMod r),
    s.targetProduct * ∏ j ∈ B.erase r, (j : ZMod (p^m))⟩

/-- An arbitrary prefix of the inner block pass. -/
def inner (I : Input p m) (R r n : ℕ) : ℕ × Inner (p^m) r :=
  n.fold (fun _ _ s =>
    let block := buffer I R s.1 I.localBits
    (block.1,update I r s.2 block.2)) (0,initial I r)

theorem inner_cursor (S : Stock I) (r : ℕ) {n : ℕ} (hn : n ≤ Stock.groups I) :
    (inner I S.cap r n).1 = cursor S (n*I.localBits) := by
  induction n with
  | zero => simp [inner,cursor]
  | succ n ih =>
    rw [inner, Nat.fold_succ]
    unfold inner at ih
    dsimp only
    have he := full_buffer S ⟨n,hn⟩
    rw [ih (by omega), he]

theorem inner_succ (S : Stock I) (r : ℕ) {n : ℕ} (hn : n < Stock.groups I) :
    (inner I S.cap r (n+1)).2 =
      update I r (inner I S.cap r n).2 (S.batch ⟨n,hn⟩) := by
  have h := inner_cursor S r hn.le
  unfold inner at h ⊢
  rw [Nat.fold_succ]
  dsimp only
  rw [h, full_buffer S ⟨n,hn⟩]

private def localFactor (S : Stock I) (r i : ℕ) : (ZMod r)[X] :=
  if hi : i < Stock.groups I then
    ((S.block ⟨i,hi⟩).vector I.hm).map (Int.castRingHom (ZMod r))
  else 0

theorem inner_poly (S : Stock I) (r : ℕ) {n : ℕ} (hn : n ≤ Stock.groups I) :
    (inner I S.cap r n).2.poly =
      Plan.multiply (I.F.map (Int.castRingHom (ZMod r))) (localFactor S r) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [inner_succ S r hn, update, vector_eq S, ih (by omega)]
    unfold Plan.multiply
    rw [Nat.fold_succ]
    dsimp only
    rw [localFactor, dif_pos (show n < Stock.groups I from hn)]

/-- Full pass used for the coefficient modulo p, p^m or a target prime. -/
def pass (I : Input p m) (R r : ℕ) := (inner I R r (Stock.groups I)).2

theorem coord_eq [Fact p.Prime] (S : Stock I) (j r : ℕ) :
    (pass I S.cap r).poly.coeff j = S.plan.coord j r := by
  rw [pass, inner_poly S r le_rfl]
  rfl

private def omitBatch (S : Stock I) (r i : ℕ) :=
  if hi : i < Stock.groups I then (S.batch ⟨i,hi⟩).erase r else ∅

theorem inner_products (S : Stock I) (r : ℕ) {n : ℕ} (hn : n ≤ Stock.groups I) :
    (inner I S.cap r n).2.localProduct =
      ∏ i ∈ range n, ∏ j ∈ omitBatch S r i, (j : ZMod r) ∧
    (inner I S.cap r n).2.targetProduct =
      ∏ i ∈ range n, ∏ j ∈ omitBatch S r i, (j : ZMod (p^m)) := by
  induction n with
  | zero => simp [inner,initial]
  | succ n ih =>
    obtain ⟨hr,hq⟩ := ih (by omega)
    rw [inner_succ S r hn]
    simp only [update, hr, hq, prod_range_succ, omitBatch, dif_pos (show n < Stock.groups I from hn),
      and_self]

private theorem partition (S : Stock I) : S.retained = univ.biUnion S.batch := by
  ext r
  constructor
  · intro hr
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hr
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  · intro hr
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩

private theorem disjoint (S : Stock I) :
    (Set.univ : Set (Fin (Stock.groups I))).PairwiseDisjoint S.batch := by
  intro i _ j _ hij
  rw [Function.onFun, disjoint_left]
  intro r hi hj
  obtain ⟨a,_,ha⟩ := mem_image.mp hi
  obtain ⟨b,_,hb⟩ := mem_image.mp hj
  exact hij (Prod.mk.inj (S.injective (ha.trans hb.symm))).1

theorem omitted (S : Stock I) (r q : ℕ) :
    (∏ i ∈ range (Stock.groups I), ∏ j ∈ omitBatch S r i, (j : ZMod q)) =
      ∏ j ∈ S.retained.erase r, (j : ZMod q) := by
  have hd : (↑(univ : Finset (Fin (Stock.groups I))) : Set _).PairwiseDisjoint
      (fun i => (S.batch i).erase r) := by
    have hs : (↑(univ : Finset (Fin (Stock.groups I))) : Set _).PairwiseDisjoint S.batch :=
      by simpa using disjoint S
    exact hs.mono (fun _ => erase_subset _ _)
  rw [← Fin.prod_univ_eq_prod_range, partition, erase_biUnion, prod_biUnion hd]
  simp only [omitBatch, Fin.isLt, dite_true, Fin.eta]

theorem pass_products (S : Stock I) (r : ℕ) :
    (pass I S.cap r).localProduct = (∏ j ∈ S.retained.erase r, (j : ZMod r)) ∧
    (pass I S.cap r).targetProduct = ∏ j ∈ S.retained.erase r, (j : ZMod (p^m)) := by
  obtain ⟨h₁,h₂⟩ := inner_products S r le_rfl
  exact ⟨h₁.trans (omitted S r _), h₂.trans (omitted S r _)⟩

/-- At any block boundary the accumulator uses at most m coefficients
in the local residue ring and two cofactor residues. -/
theorem inner_bounds [Fact p.Prime] (S : Stock I) {r n : ℕ} (hr : 1 < r)
    (hn : n ≤ Stock.groups I) :
    let s := inner I S.cap r n
    s.1 ≤ S.cap+1 ∧ s.2.poly.natDegree < m ∧
    (∀ j, (s.2.poly.coeff j).val < r) ∧
    s.2.localProduct.val < r ∧ s.2.targetProduct.val < p^m := by
  let _ : Fact (1 < r) := ⟨hr⟩
  let _ : Fact (1 < p^m) := ⟨I.size_gt_one⟩
  refine ⟨?_,?_,fun _ => ZMod.val_lt _, ZMod.val_lt _, ZMod.val_lt _⟩
  · rw [inner_cursor S r hn]
    exact cursor_le ((Nat.mul_le_mul_right _ hn).trans (total_bound S))
  · rw [inner_poly S r hn, Plan.multiply_eq (I.monic.map _)]
    have hd : (I.F.map (Int.castRingHom (ZMod r))).natDegree = m :=
      (I.monic.natDegree_map _).trans I.degree_eq
    have hne : I.F.map (Int.castRingHom (ZMod r)) ≠ 1 := by
      intro he
      rw [he,natDegree_one] at hd
      exact I.hm.ne hd
    exact (natDegree_modByMonic_lt _ (I.monic.map _) hne).trans_eq hd

/-! ## The outer CRT pass -/

def halfScale (I : Input p m) : ℤ := 2^Nat.clog 2 (4*total I)

theorem halfScale_eq [Fact p.Prime] (S : Stock I) : halfScale I = S.plan.halfScale := by
  simp only [halfScale, Plan.halfScale, Stock.plan, length_sort, S.retained_card, total]

theorem halfScale_bound (S : Stock I) : 0 < halfScale I ∧ halfScale I ≤ 8*(S.cap+1 : ℤ) := by
  have h := total_pos I
  have hq : 1 < 4*total I := by omega
  have ht := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hq
  have he : Nat.clog 2 (4*total I) = (Nat.clog 2 (4*total I)).pred+1 :=
    (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide) hq)).symm
  have hu : 2^Nat.clog 2 (4*total I) ≤ 8*(S.cap+1) := by
    have hb := total_le S
    rw [he, pow_succ]
    omega
  exact ⟨by unfold halfScale; positivity, by unfold halfScale; exact_mod_cast hu⟩

/-- Choose the coordinate after one complete pass in characteristic p. -/
def chosen (I : Input p m) (R : ℕ) : ℕ :=
  let v := (pass I R p).poly
  (findFirst (fun j => decide (v.coeff j ≠ 0)) m).getD 0

theorem chosen_eq [Fact p.Prime] (S : Stock I) : chosen I S.cap = S.plan.chosen := by
  simp only [chosen, Plan.chosen, coord_eq S]

/-- An outer step first runs the cofactor pass with no scalar callback.
It then requests the single value w r and forms all three updates. -/
def process (I : Input p m) (R j : ℕ) (w : (r : ℕ) → ZMod r)
    (s : Blocks.Centered.State (p^m)) (r : ℕ) : Blocks.Centered.State (p^m) :=
  let data := pass I R r
  let x := w r
  let a : ℤ := ((data.poly.coeff j * x) * data.localProduct⁻¹).val
  ⟨s.trunc + 2 * halfScale I * a / (r : ℤ),
   s.weighted + a * data.targetProduct, s.modulus * r⟩

def outer (I : Input p m) (R j : ℕ) (w : (r : ℕ) → ZMod r) (n : ℕ) :=
  scan I R 0 (process I R j w) ⟨0,0,1⟩ n

def seen (S : Stock I) (n : ℕ) := (range n).image (source S)

theorem seen_card (S : Stock I) {n : ℕ} (hn : n ≤ total I) : (seen S n).card = n := by
  have h : Set.InjOn (source S) (range n : Set ℕ) := by
    intro i hi j hj he
    have hi' := (mem_range.mp hi).trans_le (hn.trans (total_bound S))
    have hj' := (mem_range.mp hj).trans_le (hn.trans (total_bound S))
    exact le_antisymm
      (le_of_not_gt fun hlt => (source_lt hj' hi').mpr hlt |>.ne he.symm)
      (le_of_not_gt fun hlt => (source_lt hi' hj').mpr hlt |>.ne he)
  rw [seen, card_image_of_injOn h, card_range]

theorem seen_succ (S : Stock I) (n : ℕ) :
    seen S (n+1) = insert (source S n) (seen S n) := by rw [seen,range_add_one,image_insert,seen]

theorem source_fresh (S : Stock I) {n : ℕ} (hn : n < total I) :
    source S n ∉ seen S n := by
  intro h
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  have hslot := hn.trans_le (total_bound S)
  have hlt := mem_range.mp hi
  exact ((source_lt (hlt.trans hslot) hslot).mpr hlt).ne he

theorem seen_total (S : Stock I) : seen S (total I) = S.retained := by
  apply eq_of_subset_of_card_le _ (by rw [seen_card S le_rfl, S.retained_card]; exact le_rfl)
  intro r hr
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hr
  let slot : Fin (Stock.groups I * I.localBits) := ⟨n, mem_range.mp hn⟩
  obtain ⟨⟨i,j⟩,he⟩ := finProdFinEquiv.surjective slot
  refine mem_image.mpr ⟨(i,j),mem_univ _,?_⟩
  have hn' : n = i.val * I.localBits + j.val := by
    have he' := congrArg Fin.val he
    rw [finProdFinEquiv_apply_val] at he'
    change j.val + I.localBits * i.val = n at he'
    rw [← he', mul_comm, add_comm]
  rw [hn', source_position]

theorem outer_cursor (S : Stock I) (j : ℕ) (w : (r : ℕ) → ZMod r)
    {n : ℕ} (hn : n ≤ total I) :
    (outer I S.cap j w n).1 = cursor S n := by
  have he : 0+n ≤ S.primes.card := by simpa using hn.trans (total_bound S)
  simpa only [zero_add, cursor, outer] using
    scan_cursor S (process I S.cap j w) ⟨0,0,1⟩ he

theorem outer_succ (S : Stock I) (j : ℕ) (w : (r : ℕ) → ZMod r)
    {n : ℕ} (hn : n < total I) :
    (outer I S.cap j w (n+1)).2 =
      process I S.cap j w (outer I S.cap j w n).2 (source S n) := by
  have he := outer_cursor S j w hn.le
  unfold outer at he ⊢
  rw [scan_succ]
  dsimp only
  rw [he, next_eq (hn.trans_le (total_bound S))]

section Signed

variable [Fact p.Prime] (S : Stock I) (j : ℕ) (w : (r : ℕ) → ZMod r)

/-- Mathematical specification of one weighted sample. -/
def weightedSample (r : ℕ) : ZMod r := S.plan.coord j r * w r

private def stateAt (n : ℕ) : Blocks.Centered.State (p^m) :=
  let a := Blocks.Centered.digit S.retained (weightedSample S j w)
  ⟨∑ r ∈ seen S n, 2 * halfScale I * a r / (r : ℤ),
   ∑ r ∈ seen S n, (a r : ZMod (p^m)) * ∏ t ∈ S.retained.erase r, (t : ZMod (p^m)),
   ∏ r ∈ seen S n, (r : ZMod (p^m))⟩

private theorem outer_state {n : ℕ} (hn : n ≤ total I) :
    (outer I S.cap j w n).2 = stateAt S j w n := by
  induction n with
  | zero => simp [outer, scan, stateAt, seen]
  | succ n ih =>
    have hf := source_fresh S (show n < total I from hn)
    obtain ⟨h₁,h₂⟩ := pass_products S (source S n)
    rw [outer_succ S j w hn, ih (by omega)]
    simp only [process, stateAt, seen_succ, sum_insert hf, prod_insert hf, h₁, h₂,
      Blocks.Centered.digit, weightedSample, coord_eq S, add_comm, mul_comm]

/-- Compare a prefix of the numerical scan to the finite-list specification.
No order is imposed on the mathematical set used for this comparison. -/
theorem outer_partial {n : ℕ} (hn : n ≤ total I) :
    (outer I S.cap j w n).2 = Blocks.Centered.scan S.plan.primes
      (weightedSample S j w) (halfScale I) (p^m) (seen S n).toList := by
  rw [outer_state S j w hn, Blocks.Centered.scan_eq S.plan.nodup (nodup_toList _),
    toList_toFinset]
  simp only [stateAt, Stock.plan, sort_toFinset]

theorem outer_complete :
    (outer I S.cap j w (total I)).2 = Blocks.Centered.scan S.plan.primes
      (weightedSample S j w) S.plan.halfScale (p^m) S.plan.primes := by
  rw [outer_state S j w le_rfl, Blocks.Centered.scan_eq S.plan.nodup S.plan.nodup, ← halfScale_eq S]
  simp only [stateAt, seen_total, Stock.plan, sort_toFinset]

theorem outer_bounds {n : ℕ} (hn : n ≤ total I) :
    let z := outer I S.cap j w n
    z.1 ≤ S.cap+1 ∧ z.2.trunc ∈ Set.Icc (0 : ℤ) (16*(S.cap+1 : ℤ)^2) ∧
      z.2.weighted.val < p^m ∧ z.2.modulus.val < p^m := by
  let _ : Fact (1 < p^m) := ⟨I.size_gt_one⟩
  refine ⟨?_,?_,ZMod.val_lt _, ZMod.val_lt _⟩
  · rw [outer_cursor S j w hn]
    exact cursor_le (hn.trans (total_bound S))
  · have pr (r : ℕ) (hr : r ∈ (seen S n).toList) : r.Prime := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_toList.mp hr)
      exact (S.properties (source_mem ((mem_range.mp hi).trans_le (hn.trans (total_bound S))))).1
    obtain ⟨hl,hu⟩ := halfScale_bound S
    rw [outer_partial S j w hn]
    have ht := Blocks.Centered.truncation_range (w := weightedSample S j w)
      S.plan.nodup (nodup_toList _) (p^m) hl pr
    refine ⟨ht.1,ht.2.trans ?_⟩
    rw [length_toList, seen_card S hn]
    have hx : (n : ℤ) ≤ S.cap+1 := by exact_mod_cast hn.trans (total_le S)
    calc
      _ ≤ (S.cap+1 : ℤ) * (16*(S.cap+1 : ℤ)) := mul_le_mul hx (by omega) (by omega) (by positivity)
      _ = _ := by ring

end Signed

/-- Reconstruct the signed coordinate in the target ring, then divide by
the unit coordinate obtained in a pass modulo the target modulus. -/
def answer (I : Input p m) (R : ℕ) (w : (r : ℕ) → ZMod r) : ℕ :=
  let j := chosen I R
  let a := (pass I R (p^m)).poly.coeff j
  let z := (outer I R j w (total I)).2
  let k := (z.trunc + halfScale I) / (2 * halfScale I)
  (-(z.weighted - k * z.modulus) * a⁻¹).val

theorem answer_eq [Fact p.Prime] (S : Stock I) (w : (r : ℕ) → ZMod r) :
    answer I S.cap w = S.plan.answer w := by
  rw [answer]
  rw [chosen_eq S, coord_eq S, outer_complete S, halfScale_eq S]
  rfl

/-! ## The scalar callback and the complete search -/

/-- Construct the logarithm tables from a fresh search for the selected
root. The auxiliary prime, input and digit dimension are the only data. -/
def data (I : Input p m) (r : ℕ) : DLog.AuxStream.Data r I.d :=
  let φ := eval₂RingHom (Int.castRingHom (ZMod r)) (point I r)
  let w := DLog.AuxStream.root r
  { w := w
    coeff := Vector.ofFn fun a => Vector.ofFn fun b =>
      DLog.AuxStream.logarithm w (φ (I.digitBase (some a) b))
    linear := Vector.ofFn fun b => DLog.AuxStream.logarithm w (φ (I.digitBase none b)) }

theorem data_eq [Fact p.Prime] (S : Stock I) (r : ℕ) : data I r = S.plan.prepare r := by
  rw [data, point_eq]
  rfl

def scalar (I : Input p m) (T : Task I.d → ℚ × ℚ) (u r : ℕ) : ZMod r :=
  let D := data I r
  ∑ k ∈ Plan.keys I u, (Plan.roundBox I D T u k : ZMod r)

theorem scalar_eq [Fact p.Prime] (S : Stock I) (T : Task I.d → ℚ × ℚ) (u : ℕ) :
    scalar I T u = S.plan.scalar T u := by
  funext r
  rw [scalar, data_eq S]
  rfl

/-- Neither the table of primes nor the full product of short vectors is
an argument. The scalar callback occurs only in the outer step. -/
def query (I : Input p m) (T : Task I.d → ℚ × ℚ) (u : ℕ) :=
  let J := I.shift (selected I)
  answer J I.limit (scalar J T u)

theorem query_eq [Fact p.Prime] (I : Input p m) (T : Task I.d → ℚ × ℚ) (u : ℕ) :
    query I T u = I.prefixQuery T u := by
  let f := fun b => answer (I.shift b) I.limit (scalar (I.shift b) T u)
  refine (congrArg f (selected_eq I)).trans ?_
  change answer (I.shift I.selected) I.stock.cap (scalar (I.shift I.selected) T u) = _
  exact (congrArg (answer (I.shift I.selected) I.stock.cap) (scalar_eq I.stock T u)).trans
    (answer_eq I.stock _)

theorem query_correct [Fact p.Prime] (I : Input p m) (fit : I.Fits)
    {T : Task I.d → ℚ × ℚ} (ht : ∀ z : Task I.d, z.Valid → z.Close (T z))
    {u : ℕ} (hu : u < p^m) : query I T u = I.count u :=
  (query_eq I T u).trans (I.prefixQuery_correct fit ht hu)

/-- Select the shift once, then keep that same shifted relation for all
prefix queries made during bisection. -/
def algorithm (I : Input p m) (T : Task I.d → ℚ × ℚ) : Option ℕ :=
  let J := I.shift (selected I)
  DLog.FiniteField.solve (p^m) (fun u => answer J I.limit (scalar J T u))

/-- Exact equality with the finite-set specification, independently of
the estimator and its accuracy. -/
theorem algorithm_eq [Fact p.Prime] (I : Input p m) (T : Task I.d → ℚ × ℚ) :
    algorithm I T = I.algorithm T := by
  change DLog.FiniteField.solve (p^m) (query I T) =
    DLog.FiniteField.solve (p^m) (I.prefixQuery T)
  exact congrArg _ (funext (query_eq I T))

theorem main [Fact p.Prime] (I : Input p m) (fit : I.Fits)
    {T : Task I.d → ℚ × ℚ} (ht : ∀ z : Task I.d, z.Valid → z.Close (T z)) :
    match algorithm I T with
    | none => ∀ i : ℕ, (I.project I.g)^i ≠ I.project I.h
    | some i => i < p^m-1 ∧ IsLeast {j : ℕ | (I.project I.g)^j = I.project I.h} i := by
  rw [algorithm_eq]
  exact I.main fit ht

/-! ## Bounds in binary units

For a b-bit upper bound on both the prime cap plus one and the field
cardinality, the following bounds give the size of the long counters
and the polynomial buffer. They apply to every prefix of each pass.
Multiplication intermediates and local LLL storage are separate.
-/

theorem index_bounds [Fact p.Prime] (I : Input p m) :
    selected I < I.limit ∧
    (∀ b n, n ≤ I.limit+1 → tally (I.shift b) n ≤ I.limit+1) ∧
    Stock.groups (I.shift (selected I)) ≤ total (I.shift (selected I)) ∧
    total (I.shift (selected I)) ≤ I.limit+1 := by
  rw [selected_eq]
  exact ⟨I.selected_spec.1, fun _ _ hn => (tally_le _ _).trans hn,
    Nat.le_mul_of_pos_right _ (Input.localBits_pos _), total_le I.stock⟩

theorem vector_range [Fact p.Prime] (S : Stock I) (i : Fin (Stock.groups I)) :
    (vector I (S.batch i)).natDegree < m ∧
    ∀ j, |(vector I (S.batch i)).coeff j| ≤ (S.modulus i : ℤ) := by
  rw [vector_eq]
  refine ⟨Blocks.Lattice.row_degree I.degree_eq _, ?_⟩
  let v := (S.block i).vector I.hm
  let u : ℤ := I.growth
  let B : ℤ := S.modulus i
  have hB : 1 ≤ B := Int.ofNat_le.mpr ((one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))).trans
    (S.modulus_lower i))
  have hu : 1 ≤ u := Int.ofNat_le.mpr I.growth_pos
  have hl := Blocks.multiplier_bound I.hm I.monic I.degree_eq (S.block i)
    hu (S.plan.block_bound i)
  have hmass : Blocks.Height.mass v ≤ B := by
    have hm := I.hm
    apply le_of_pow_le_pow_left₀ (by omega : 2*m ≠ 0) (by omega : 0 ≤ B)
    calc
      _ ≤ (Blocks.Height.mass v * u^(2*m-2))^(2*m) :=
        pow_le_pow_left₀ (Blocks.Height.mass_nonneg _)
          (le_mul_of_one_le_right (Blocks.Height.mass_nonneg _) (one_le_pow₀ hu)) _
      _ ≤ B^(2*m-1) := hl
      _ ≤ B^(2*m) := pow_le_pow_right₀ hB (Nat.sub_le _ _)
  intro j
  by_cases hj : j ∈ v.support
  · exact (single_le_sum (f := fun k => |v.coeff k|) (fun _ _ => abs_nonneg _) hj).trans hmass
  · change |v.coeff j| ≤ B
    rw [notMem_support_iff.mp hj, abs_zero]
    omega

theorem block_data_bits [Fact p.Prime] (S : Stock I) {b : ℕ} (hc : S.cap ≤ 2^b)
    (i : Fin (Stock.groups I)) :
    (S.batch i).card = I.localBits ∧ (∀ r ∈ S.batch i, r ≤ 2^b) ∧
    combine I (S.batch i) < S.modulus i ∧ S.modulus i ≤ 2^(b*I.localBits) ∧
    (vector I (S.batch i)).natDegree < m ∧
    ∀ j, |(vector I (S.batch i)).coeff j| ≤ (2 : ℤ)^(b*I.localBits) := by
  have he : S.modulus i ≤ 2^(b*I.localBits) := by
    rw [pow_mul]
    exact (S.modulus_upper i).trans (Nat.pow_le_pow_left hc _)
  have hv := vector_range S i
  exact ⟨S.batch_card i, fun _ hr => (S.properties (S.batch_subset i hr)).2.2.2.1.trans hc,
    (block_range S i).1, he, hv.1, fun j => (hv.2 j).trans (by exact_mod_cast he)⟩

theorem inner_bits [Fact p.Prime] (S : Stock I) {b r n : ℕ} (hc : S.cap+1 ≤ 2^b)
    (hq : p^m ≤ 2^b) (hr : 1 < r) (hr' : r ≤ 2^b) (hn : n ≤ Stock.groups I) :
    let s := inner I S.cap r n
    s.1 ≤ 2^b ∧ s.2.poly.natDegree < m ∧
    (∀ j, (s.2.poly.coeff j).val < 2^b) ∧
    s.2.localProduct.val < 2^b ∧ s.2.targetProduct.val < 2^b := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := inner_bounds S hr hn
  exact ⟨h₁.trans hc, h₂, fun j => (h₃ j).trans_le hr', h₄.trans_le hr', h₅.trans_le hq⟩

theorem outer_bits [Fact p.Prime] (S : Stock I) {b n : ℕ} (hc : S.cap+1 ≤ 2^b)
    (hq : p^m ≤ 2^b) (j : ℕ) (w : (r : ℕ) → ZMod r) (hn : n ≤ total I) :
    let z := outer I S.cap j w n
    z.1 ≤ 2^b ∧ z.2.trunc ∈ Set.Icc (0 : ℤ) (2^(4+2*b)) ∧
      z.2.weighted.val < 2^b ∧ z.2.modulus.val < 2^b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := outer_bounds S j w hn
  refine ⟨h₁.trans hc, ⟨h₂.1,h₂.2.trans ?_⟩, h₃.trans_le hq, h₄.trans_le hq⟩
  have ht : (S.cap : ℤ)+1 ≤ 2^b := by exact_mod_cast hc
  rw [pow_add, two_mul b, pow_add, sq]
  exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity) ht) (by norm_num)

end

end PrefixBlocks.BlockStream
