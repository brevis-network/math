import DLog.ParityStep

/-!
# Building a parity table by ascending through the prefixes

For each new column, scan the bounded integers of the required parity.
A trial makes one old-basis query and materializes the updated coefficient
vector. The same fold records the number of queries it has made. The list
of signed representatives is reused by all queries of the next stage.
-/

namespace DLog.ParityBuild

open VoronoiDescent

variable {n : ℕ} {A : ℕ → Basis n} {B C : Basis n} {L : List (Coeff n)}

section Enumeration

/-- Enumerate all binary words, including the empty word in dimension zero. -/
def patterns : (n : ℕ) → List (Class n 2)
  | 0 => [0]
  | n + 1 =>
    let rs := patterns n
    rs.map (Fin.cons 0) ++ rs.map (Fin.cons 1)

@[simp] theorem patterns_length (n : ℕ) : (patterns n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [patterns, ih, pow_succ, Nat.mul_two]

@[simp] theorem mem_patterns (r : Class n 2) : r ∈ patterns n := by
  induction n with
  | zero => simp [patterns, Subsingleton.elim r 0]
  | succ n ih =>
    rw [patterns, List.mem_append]
    have h := Fin.cons_self_tail r
    rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) (r 0) with he | he
    · exact Or.inl (List.mem_map.mpr ⟨_, ih (Fin.tail r), by rw [← he]; exact h⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_, ih (Fin.tail r), by rw [← he]; exact h⟩)

/-- Closed integer interval followed by one parity test. -/
def interval (m : ℕ) : List ℤ :=
  (List.range (2 * m + 1)).map fun j : ℕ => (j : ℤ) - m

def coordinates (m : ℕ) (b : ZMod 2) : List ℤ :=
  (interval m).filter fun k => (k : ZMod 2) = b

@[simp] theorem interval_length (m : ℕ) : (interval m).length = 2 * m + 1 := by
  simp [interval]

@[simp] theorem mem_interval {m : ℕ} {k : ℤ} : k ∈ interval m ↔ k.natAbs ≤ m := by
  simp only [interval, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro hk
    exact ⟨(k + m).toNat, by omega, by omega⟩

@[simp] theorem mem_coordinates {m : ℕ} {b : ZMod 2} {k : ℤ} :
    k ∈ coordinates m b ↔ k.natAbs ≤ m ∧ (k : ZMod 2) = b := by
  simp [coordinates]

theorem coordinates_length_le (m : ℕ) (b : ZMod 2) :
    (coordinates m b).length ≤ 2 * m + 1 :=
  (List.length_filter_le _ _).trans_eq (interval_length m)

end Enumeration

section Search

private theorem get_ofFn {α : Type*} (f : Fin n → α) : (Vector.ofFn f).get = f :=
  funext (Vector.get_ofFn f)

@[simp] theorem residue_bits (r : Class n 2) : residue 2 (bits r) = r := by
  funext j
  simp [residue, bits]

theorem residue_answer {i : Fin n} {r : Class n 2} {k : ℤ}
    (hk : (k : ZMod 2) = r i) (y : Coeff n) :
    residue 2 (answer i r k y) = r := by
  funext j
  by_cases h : j = i
  · subst j
    simp [answer, residue, seed, hk, nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]
  · simp [answer, residue, seed, h, bits, nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]

/-- One query in the old basis `B`, with the target computed in the new basis `C`. -/
def trial (B C : Basis n) (L : List (Coeff n)) (i : Fin n) (r : Class n 2)
    (k : ℤ) : Vector ℤ n :=
  let x := Vector.ofFn (target C i r k)
  let y := query B L x.get
  Vector.ofFn (answer i r k y.get)

theorem trial_get (B C : Basis n) (L : List (Coeff n)) (i : Fin n) (r : Class n 2) (k : ℤ) :
    (trial B C L i r k).get = answer i r k (query B L (target C i r k)).get := by
  simp only [trial, get_ofFn]

/-- The incumbent and the number of actual queries. -/
abbrev Row (n : ℕ) := Vector ℤ n × ℕ

def update (B C : Basis n) (L : List (Coeff n)) (i : Fin n) (r : Class n 2)
    (p : Row n) (k : ℤ) : Row n :=
  let q := trial B C L i r k
  (if lengthSq C q.get < lengthSq C p.1.get then q else p.1, p.2 + 1)

/-- Start with a valid binary candidate, which costs no query. -/
def select (B C : Basis n) (L : List (Coeff n)) (i : Fin n) (r : Class n 2) : Row n :=
  (coordinates (K n) (r i)).foldl (update B C L i r) (Vector.ofFn (bits r), 0)

private theorem scan_spec (B C : Basis n) (L : List (Coeff n)) (i : Fin n) (r : Class n 2)
    (ks : List ℤ) (hk : ∀ k ∈ ks, (k : ZMod 2) = r i)
    (p : Row n) (hp : residue 2 p.1.get = r) :
    let q := ks.foldl (update B C L i r) p
    residue 2 q.1.get = r ∧ lengthSq C q.1.get ≤ lengthSq C p.1.get ∧
    (∀ k ∈ ks, lengthSq C q.1.get ≤ lengthSq C (trial B C L i r k).get) ∧
    q.2 = p.2 + ks.length := by
  induction ks generalizing p with
  | nil => simp [hp]
  | cons k ks ih =>
    let b := update B C L i r p k
    have hq : residue 2 (trial B C L i r k).get = r := by
      rw [trial_get]
      exact residue_answer (hk k (by simp)) _
    have hb : residue 2 b.1.get = r ∧ lengthSq C b.1.get ≤ lengthSq C p.1.get ∧
        lengthSq C b.1.get ≤ lengthSq C (trial B C L i r k).get := by
      unfold b update
      dsimp only
      split
      · exact ⟨hq, le_of_lt (by assumption), le_rfl⟩
      · exact ⟨hp, le_rfl, le_of_not_gt (by assumption)⟩
    obtain ⟨hr, hl, ht, hc⟩ := ih (fun j hj => hk j (List.mem_cons_of_mem _ hj)) b hb.1
    refine ⟨hr, hl.trans hb.2.1, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hl.trans hb.2.2
      · exact ht j hj
    · change (ks.foldl (update B C L i r) b).2 = _
      rw [hc, List.length_cons]
      change p.2 + 1 + ks.length = _
      omega

theorem select_spec (B C : Basis n) (L : List (Coeff n)) (i : Fin n) (r : Class n 2) :
    let q := select B C L i r
    residue 2 q.1.get = r ∧
    (∀ k ∈ coordinates (K n) (r i),
      lengthSq C q.1.get ≤ lengthSq C (trial B C L i r k).get) ∧
    q.2 = (coordinates (K n) (r i)).length := by
  obtain ⟨hr, _, hl, hc⟩ := scan_spec B C L i r (coordinates (K n) (r i))
    (fun _ hk => (mem_coordinates.mp hk).2) (Vector.ofFn (bits r), 0)
    (by simp only [get_ofFn, residue_bits])
  exact ⟨hr, hl, (hc.trans (Nat.zero_add _))⟩

theorem select_shortest (h : Valid A) (i : Fin n) (hL : Covers (A i.val) L) (z : Coeff n) :
    lengthSq (A (i.val + 1))
      (select (A i.val) (A (i.val + 1)) L i (residue 2 z)).1.get ≤
      lengthSq (A (i.val + 1)) z := by
  obtain ⟨R⟩ := representatives_exist (h.hdet (i.val + 1) i.isLt)
  let w := R.rep (residue 2 z)
  have hw : residue 2 w = residue 2 z := R.class_eq _
  have hm : ∀ u, residue 2 u = residue 2 w →
      lengthSq (A (i.val + 1)) w ≤ lengthSq (A (i.val + 1)) u := by
    intro u hu
    have := R.shortest u
    rwa [hu, hw] at this
  have hk : w i ∈ coordinates (K n) (residue 2 z i) :=
    mem_coordinates.mpr ⟨h.hbound i w hm, congrFun hw i⟩
  refine ((select_spec _ _ L i (residue 2 z)).2.1 _ hk).trans ?_
  rw [trial_get, ← hw]
  refine (h.hstep i w _ (query_closest (h.hdet i.val i.isLt.le) hL _)).trans ?_
  exact R.shortest z

end Search

section Table

/-- Both signs are present, including two harmless copies of zero. -/
def collect (f : Class n 2 → Row n) : List (Coeff n) × ℕ :=
  let rows := (patterns n).map f
  (rows.flatMap (fun p => [p.1.get, (Vector.ofFn (-p.1.get)).get]), (rows.map Prod.snd).sum)

theorem collect_length (f : Class n 2 → Row n) :
    (collect f).1.length = 2 * 2 ^ n := by
  simp only [collect, List.length_flatMap, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate, List.length_map, patterns_length, smul_eq_mul]
  exact Nat.mul_comm _ _

theorem collect_covers (hB : B.det ≠ 0) (f : Class n 2 → Row n)
    (hp : ∀ r, residue 2 (f r).1.get = r)
    (hm : ∀ z, lengthSq B (f (residue 2 z)).1.get ≤ lengthSq B z) :
    Covers B (collect f).1 := by
  have hz : (f 0).1.get = 0 := by
    by_contra h
    have := hm 0
    rw [residue_zero, lengthSq_zero] at this
    exact (lengthSq_pos hB h).not_ge this
  let R : Representatives B := ⟨fun r => (f r).1.get, hp, hm, hz⟩
  refine ⟨R, fun z h => ?_⟩
  rw [collect, List.mem_flatMap]
  rcases ((R.mem_entries z).mp h).2 with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨f r, List.mem_map.mpr ⟨r, mem_patterns _, rfl⟩, List.mem_cons_self⟩
  · refine ⟨f r, List.mem_map.mpr ⟨r, mem_patterns _, rfl⟩, List.mem_cons_of_mem _ ?_⟩
    rw [get_ofFn]
    exact List.mem_cons_self

def start (n : ℕ) : List (Coeff n) × ℕ :=
  collect fun r => (Vector.ofFn (bits r), 0)

theorem start_covers (h : Valid A) : Covers (A 0) (start n).1 := by
  apply collect_covers (h.hdet _ (Nat.zero_le _))
  · intro r
    simp only [get_ofFn, residue_bits]
  · intro z
    simp only [get_ofFn]
    exact h.hzero z

private def store (B : Basis n) : Vector (Vector ℤ n) n :=
  Vector.ofFn (fun i => Vector.ofFn (B i))

private def read (M : Vector (Vector ℤ n) n) : Basis n :=
  Matrix.of fun i j => (M.get i).get j

private theorem read_store (B : Basis n) : read (store B) = B := by
  ext i j
  simp only [read, store, Matrix.of_apply, Vector.get_ofFn]

/-- Materialize both matrices outside the parity loop. -/
def extend (B C : Basis n) (L : List (Coeff n)) (i : Fin n) : List (Coeff n) × ℕ :=
  let old := store B
  let next := store C
  collect (select (read old) (read next) L i)

theorem extend_eq (B C : Basis n) (L : List (Coeff n)) (i : Fin n) :
    extend B C L i = collect (select B C L i) := by simp only [extend, read_store]

theorem extend_covers (h : Valid A) (i : Fin n) (hL : Covers (A i.val) L) :
    Covers (A (i.val + 1)) (extend (A i.val) (A (i.val + 1)) L i).1 := by
  rw [extend_eq]
  exact collect_covers (h.hdet (i.val + 1) i.isLt) _
    (fun r => (select_spec _ _ L i r).1) (select_shortest h i hL)

/-- Carry the signed list and its cumulative query count through the prefixes. -/
def run (A : ℕ → Basis n) : ℕ → List (Coeff n) × ℕ
  | 0 => start n
  | k + 1 =>
    let p := run A k
    if h : k < n then
      let q := extend (A k) (A (k+1)) p.1 ⟨k, h⟩
      (q.1, p.2 + q.2)
    else p

theorem run_covers (h : Valid A) (k : ℕ) (hk : k ≤ n) : Covers (A k) (run A k).1 := by
  induction k with
  | zero => exact start_covers h
  | succ k ih =>
    rw [run, dif_pos (show k < n from hk)]
    exact extend_covers h ⟨k, hk⟩ (ih (Nat.le_of_succ_le hk))

theorem run_length (A : ℕ → Basis n) (k : ℕ) : (run A k).1.length = 2 * 2 ^ n := by
  induction k with
  | zero => exact collect_length _
  | succ k ih =>
    rw [run]
    dsimp only
    split
    · exact collect_length _
    · exact ih

def build (A : ℕ → Basis n) : List (Coeff n) := (run A n).1

def queryCount (A : ℕ → Basis n) : ℕ := (run A n).2

theorem build_covers (h : Valid A) : Covers (A n) (build A) := run_covers h n le_rfl

theorem build_length (A : ℕ → Basis n) : (build A).length = 2 * 2 ^ n := run_length A n

end Table
section Count

private theorem split_length (l : List ℤ) :
    (l.filter (fun k : ℤ => (k : ZMod 2) = 0)).length +
    (l.filter (fun k : ℤ => (k : ZMod 2) = 1)).length = l.length := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) (k : ZMod 2) with h | h <;>
      simp [h] <;> omega

theorem coordinates_total (m : ℕ) :
    (coordinates m 0).length + (coordinates m 1).length = 2 * m + 1 :=
  (split_length (interval m)).trans (interval_length m)

/-- At any one position exactly half the words have each bit. -/
theorem patterns_sum (i : Fin n) (f : ZMod 2 → ℕ) :
    ((patterns n).map fun r => f (r i)).sum = 2 ^ (n - 1) * (f 0 + f 1) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [patterns, List.map_append, List.map_map, Function.comp_def, Fin.cons_zero,
        List.sum_append, List.map_const', List.sum_replicate, patterns_length, smul_eq_mul,
        Nat.add_sub_cancel, Nat.mul_add]
    | succ i =>
      simp only [patterns, List.map_append, List.map_map, Function.comp_def, Fin.cons_succ,
        List.sum_append, ih i, Nat.add_sub_cancel]
      rw [← two_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ n from Nat.zero_lt_of_lt i.isLt)]

theorem extend_count (B C : Basis n) (L : List (Coeff n)) (i : Fin n) :
    (extend B C L i).2 = 2 ^ (n - 1) * (2 * K n + 1) := by
  rw [extend_eq]
  simp only [collect, List.map_map, Function.comp_def, fun r => (select_spec B C L i r).2.2]
  exact (patterns_sum i (fun b => (coordinates (K n) b).length)).trans
    (congrArg (2 ^ (n - 1) * ·) (coordinates_total (K n)))

theorem run_count (A : ℕ → Basis n) (k : ℕ) (hk : k ≤ n) :
    (run A k).2 = k * (2 ^ (n - 1) * (2 * K n + 1)) := by
  induction k with
  | zero => simp [run, start, collect, Function.comp_def]
  | succ k ih =>
    rw [run, dif_pos (show k < n from hk)]
    dsimp only
    rw [ih (Nat.le_of_succ_le hk), extend_count, Nat.succ_mul k]

theorem queryCount_eq (A : ℕ → Basis n) :
    queryCount A = n * 2 ^ (n - 1) * (2 * K n + 1) := by
  rw [queryCount, run_count A n le_rfl, Nat.mul_assoc]

theorem queryCount_le (A : ℕ → Basis n) :
    queryCount A ≤ n * 2 ^ n * (2 * K n + 1) := by
  rw [queryCount_eq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.sub_le _ _)))

theorem queryCount_le_exp (A : ℕ → Basis n) : queryCount A ≤ 3 * 8 ^ n := by
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hk : K n ≤ 2 ^ n := (Nat.sqrt_le_self _).trans (Nat.sub_le _ _)
  calc
    queryCount A ≤ n * 2 ^ n * (2 * K n + 1) := queryCount_le A
    _ ≤ 2 ^ n * 2 ^ n * (3 * 2 ^ n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    _ = 3 * 8 ^ n := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, pow_right_comm (2 : ℕ) 3 n]
      ring

end Count

end DLog.ParityBuild
