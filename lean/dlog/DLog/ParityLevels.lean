import DLog.ParityBuild

/-!
# Sizes of the targets queried during parity preprocessing

Control the clearing scale through a bound on the entries of each new
basis. The bounds count query levels and the list scans requested by
the rational closest-vector algorithm.
-/

namespace DLog.ParityBuild

open Matrix VoronoiDescent

variable {n b : ℕ} {B : Basis n} {A : ℕ → Basis n} {k : ℤ}

/-- Entrywise bound on the new bases. No size assumption on the
orthogonal starting matrix is needed to bound the query targets. -/
def Height (A : ℕ → Basis n) (b : ℕ) : Prop :=
  ∀ (i u v : Fin n), (A (i.val + 1) u v).natAbs ≤ 2 ^ b

/-- A concrete common exponent obtained from the largest cleared entry. -/
def heightBits (A : ℕ → Basis n) : ℕ :=
  Finset.univ.sup fun p : Fin n × Fin n × Fin n =>
    Nat.clog 2 (A (p.1.val + 1) p.2.1 p.2.2).natAbs

theorem heightBits_spec (A : ℕ → Basis n) : Height A (heightBits A) := by
  intro i u v
  rw [← Nat.clog_le_iff_le_pow (by decide : 1 < 2), heightBits]
  exact Finset.le_sup_of_le (Finset.mem_univ (i, u, v)) le_rfl

theorem seed_le (i : Fin n) (r : Class n 2) (hk : k.natAbs ≤ 2 ^ n) (j : Fin n) :
    (seed i r k j).natAbs ≤ 2 ^ n := by
  unfold seed
  split
  · exact hk
  · rw [bits, Int.natAbs_natCast]
    exact (Nat.le_of_lt_succ (ZMod.val_lt _)).trans (Nat.one_le_iff_ne_zero.mpr (by positivity))

private theorem lengthSq_le {w : Coeff n}
    (hB : ∀ u v, (B u v).natAbs ≤ 2 ^ b) (hw : ∀ j, (w j).natAbs ≤ 2 ^ n) :
    lengthSq B w ≤ n * (n * (2 ^ b * 2 ^ n)) ^ 2 := by
  have hv (u : Fin n) : ((B *ᵥ w) u).natAbs ≤ n * (2 ^ b * 2 ^ n) := by
    refine (Int.natAbs_sum_le Finset.univ (fun v : Fin n => B u v * w v)).trans ?_
    have ht : ∀ v ∈ (Finset.univ : Finset (Fin n)),
        (B u v * w v).natAbs ≤ 2 ^ b * 2 ^ n := by
      intro v _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hB u v) (hw v)
    simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      Finset.sum_le_card_nsmul _ _ _ ht
  have he : lengthSq B w = ((B *ᵥ w) ⬝ᵥ (B *ᵥ w)).natAbs := by
    rw [← lengthSq_int, Int.natAbs_natCast]
  rw [he]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have ht : ∀ u ∈ (Finset.univ : Finset (Fin n)),
      ((B *ᵥ w) u * (B *ᵥ w) u).natAbs ≤ (n * (2 ^ b * 2 ^ n)) ^ 2 := by
    intro u _
    rw [Int.natAbs_mul, ← sq]
    exact Nat.pow_le_pow_left (hv u) _
  simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    Finset.sum_le_card_nsmul _ _ _ ht

private theorem growth (n b : ℕ) : n * (n * (2 ^ b * 2 ^ n)) ^ 2 ≤ 4 ^ (b + 3 * n) := by
  have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hn' : n ≤ (2 ^ n) ^ 2 :=
    hn.trans (le_self_pow₀ (Nat.one_le_iff_ne_zero.mpr (by positivity)) (by decide))
  calc
    _ ≤ (2 ^ n) ^ 2 * (2 ^ n * (2 ^ b * 2 ^ n)) ^ 2 :=
      Nat.mul_le_mul hn' (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hn) _)
    _ = _ := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, pow_right_comm 2 2 (b + 3 * n),
        pow_add, Nat.mul_comm 3 n, pow_mul]
      ring

theorem target_norm (B : Basis n) (i : Fin n) (r : Class n 2) (k : ℤ) :
    4 * normSq (target B i r k) = (lengthSq B (seed i r k) : ℚ) := by
  rw [lengthSq_cast]
  simp only [normSq, dotProduct, target, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Depth of the exact halving query, including zero targets. -/
theorem target_levels_le (hB : ∀ u v, (B u v).natAbs ≤ 2 ^ b)
    (i : Fin n) (r : Class n 2) (hk : k.natAbs ≤ 2 ^ n) :
    levels (target B i r k) ≤ b + 3 * n := by
  rw [levels, Nat.clog_le_iff_le_pow (by decide : 1 < 4), Nat.ceil_le, target_norm]
  exact_mod_cast (lengthSq_le hB (seed_le i r hk)).trans (growth n b)

/-- Sum a cost over precisely the same columns, words and allowed integers
as the query loop in `run`. -/
def schedule (f : Fin n → Class n 2 → ℤ → ℕ) : ℕ :=
  ∑ i, ((patterns n).map fun r => ((coordinates (K n) (r i)).map (f i r)).sum).sum

theorem schedule_const (A : ℕ → Basis n) (m : ℕ) :
    schedule (n := n) (fun _ _ _ => m) = queryCount A * m := by
  have he (i : Fin n) :
      ((patterns n).map fun r => ((coordinates (K n) (r i)).map (fun _ => m)).sum).sum =
        2 ^ (n - 1) * ((2 * K n + 1) * m) := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    rw [patterns_sum i (fun b => (coordinates (K n) b).length * m), ← Nat.add_mul,
      coordinates_total]
  rw [schedule, Finset.sum_congr rfl (fun i _ => he i), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, queryCount_eq]
  ring

theorem schedule_le (A : ℕ → Basis n) {f : Fin n → Class n 2 → ℤ → ℕ} {m : ℕ}
    (h : ∀ i r, ∀ k ∈ coordinates (K n) (r i), f i r k ≤ m) :
    schedule f ≤ queryCount A * m := by
  rw [← schedule_const]
  exact Finset.sum_le_sum fun i _ => List.sum_le_sum fun r _ => List.sum_le_sum (h i r)

theorem query_levels_le (hA : Height A b) (i : Fin n) (r : Class n 2)
    (hk : k ∈ coordinates (K n) (r i)) :
    levels (target (A (i.val + 1)) i r k) ≤ b + 3 * n := by
  have hK : K n ≤ 2 ^ n := (Nat.sqrt_le_self _).trans (Nat.sub_le _ _)
  exact target_levels_le (hA i) i r ((mem_coordinates.mp hk).1.trans hK)

def levelCount (A : ℕ → Basis n) : ℕ :=
  schedule fun i r k => levels (target (A (i.val + 1)) i r k)

theorem levelCount_le (hA : Height A b) :
    levelCount A ≤ queryCount A * (b + 3 * n) :=
  schedule_le A fun i r _ hk => query_levels_le hA i r hk

theorem levelCount_le_exp (hA : Height A b) :
    levelCount A ≤ 3 * 8 ^ n * (b + 3 * n) :=
  (levelCount_le hA).trans (Nat.mul_le_mul_right _ (queryCount_le_exp A))

/-- Each level uses `3^n - 1` corrections. Each correction scans the
signed list of the previous stage. This counts list entries examined. -/
def scanCount (A : ℕ → Basis n) : ℕ :=
  levelCount A * (3 ^ n - 1) * (2 * 2 ^ n)

theorem scanCount_le_exp (hA : Height A b) :
    scanCount A ≤ 6 * 48 ^ n * (b + 3 * n) := by
  calc
    scanCount A ≤ 3 * 8 ^ n * (b + 3 * n) * 3 ^ n * (2 * 2 ^ n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (levelCount_le_exp hA) (Nat.sub_le _ _))
    _ = _ := by
      rw [show (48 : ℕ) = 8 * 3 * 2 by decide, mul_pow, mul_pow]
      ring

section Measured

/-- Instrument a list fold with one count per entry. -/
private def countedFold {α β : Type} (f : α → β → α) (l : List β) (a : α) (m : ℕ) :
    α × ℕ :=
  l.foldl (fun p b => (f p.1 b, p.2 + 1)) (a, m)

private theorem countedFold_eq {α β : Type} (f : α → β → α) (l : List β) (a : α) (m : ℕ) :
    countedFold f l a m = (l.foldl f a, m + l.length) := by
  induction l generalizing a m with
  | nil => rfl
  | cons b l ih =>
    change countedFold f l (f a b) (m + 1) = _
    rw [ih, List.foldl_cons, List.length_cons]
    congr 1
    omega

private def measuredIncrement (B : Basis n) (L : List (Coeff n)) (x : Vec ℚ n) : Row n :=
  let p := countedFold
    (fun a b => if score B x a.get < score B x b then Vector.ofFn b else a)
    L (Vector.replicate n 0) 0
  (if 1 < score B x p.1.get then p.1 else Vector.replicate n 0, p.2)

private theorem measuredIncrement_eq (B : Basis n) (L : List (Coeff n)) (x : Vec ℚ n) :
    measuredIncrement B L x = (increment B L x, L.length) := by
  simp only [measuredIncrement, countedFold_eq, Nat.zero_add]
  rfl

private def measuredCorrections (B : Basis n) (L : List (Coeff n)) (x : Vec ℚ n) :
    ℕ → Row n
  | 0 => (Vector.replicate n 0, 0)
  | k + 1 =>
    let a := measuredCorrections B L x k
    let y := Vector.ofFn (x - point ℚ B a.1.get)
    let w := measuredIncrement B L y.get
    (Vector.ofFn (a.1.get + w.1.get), a.2 + w.2)

private theorem measuredCorrections_eq (B : Basis n) (L : List (Coeff n)) (x : Vec ℚ n) (k : ℕ) :
    measuredCorrections B L x k = (corrections B L x k, k * L.length) := by
  induction k with
  | zero => simp [measuredCorrections, corrections]
  | succ k ih =>
    simp only [measuredCorrections, ih, measuredIncrement_eq, corrections, Nat.succ_mul]

private def measuredScaled (B : Basis n) (L : List (Coeff n)) : Vec ℚ n → ℕ → Row n
  | _, 0 => (Vector.replicate n 0, 0)
  | x, k + 1 =>
    let half := Vector.ofFn ((2 : ℚ)⁻¹ • x)
    let a := measuredScaled B L half.get k
    let y := Vector.ofFn ((2 : ℕ) • a.1.get)
    let u := Vector.ofFn (x - point ℚ B y.get)
    let c := measuredCorrections B L u.get (3 ^ n - 1)
    (Vector.ofFn (y.get + c.1.get), a.2 + c.2)

private theorem measuredScaled_eq (B : Basis n) (L : List (Coeff n)) (x : Vec ℚ n) (k : ℕ) :
    measuredScaled B L x k = (scaledQuery B L x k, k * (3 ^ n - 1) * L.length) := by
  induction k generalizing x with
  | zero => simp [measuredScaled, scaledQuery]
  | succ k ih =>
    simp only [measuredScaled, ih, measuredCorrections_eq, scaledQuery]
    congr 1
    ring

/-- Execute the same halving query and count entries while scanning the list. -/
def measuredQuery (B : Basis n) (L : List (Coeff n)) (x : Vec ℚ n) : Row n :=
  measuredScaled B L x (levels x)

theorem measuredQuery_eq (B : Basis n) (L : List (Coeff n)) (x : Vec ℚ n) :
    measuredQuery B L x = (query B L x, levels x * (3 ^ n - 1) * L.length) :=
  measuredScaled_eq B L x _

private theorem schedule_mul (f : Fin n → Class n 2 → ℤ → ℕ) (m : ℕ) :
    schedule (fun i r k => f i r k * m) = schedule f * m := by
  simp only [schedule, List.sum_map_mul_right, Finset.sum_mul]

/-- The count agrees with the instrumented inner loop at every queried
site, using the actual signed list from the previous stage. -/
theorem scanCount_eq (A : ℕ → Basis n) :
    scanCount A = schedule (fun i r k =>
      (measuredQuery (A i.val) (run A i.val).1 (target (A (i.val + 1)) i r k)).2) := by
  simp only [measuredQuery_eq, run_length, schedule_mul, scanCount, levelCount]

end Measured

end DLog.ParityBuild
