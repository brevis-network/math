import DLog.PrimeTable
import DLog.Recover

/-!
# Regenerating the auxiliary primes during CRT

The scan holds a candidate, two remaining counts and the caller's accumulator.
It stops at the first of the search limit and the requested number of accepted
primes. The cofactor scans repeat the same test without evaluating any residues.
The lists used to compare the scans with the reference table occur only in proofs.
-/

namespace DLog.PrimeStream

open DLog.FiniteField (radix liftedBase)

variable {p : ℕ} {α : Type*}

/-- A left fold over the first `quota` accepted numbers in a bounded interval. -/
def foldFrom (accept : ℕ → Bool) (step : α → ℕ → α) : ℕ → ℕ → ℕ → α → α
  | 0, _, _, acc => acc
  | _ + 1, _, 0, acc => acc
  | n + 1, r, k + 1, acc =>
    if accept r then foldFrom accept step n (r + 1) k (step acc r)
    else foldFrom accept step n (r + 1) (k + 1) acc

theorem foldFrom_eq (accept : ℕ → Bool) (step : α → ℕ → α)
    (fuel first quota : ℕ) (init : α) :
    foldFrom accept step fuel first quota init =
      (((List.range' first fuel).filter accept).take quota).foldl step init := by
  induction fuel generalizing first quota init with
  | zero => simp [foldFrom]
  | succ n ih =>
    cases quota with
    | zero => simp [foldFrom]
    | succ k =>
      cases he : accept first <;> simp [foldFrom, List.range'_succ, he, ih]

/-- Multiplication over a bounded range without a list of indices. -/
def product (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  n.fold (fun i _ acc => acc * f i) 1

theorem product_eq (n : ℕ) (f : ℕ → ℕ) :
    product n f = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    unfold product at ih ⊢
    rw [Nat.fold_succ, ih, Finset.prod_range_succ]

/-- Small data shared by all scans. The exclusion product has only the
lifted bases as factors, independent of the number of auxiliary primes. -/
structure Source (p : ℕ) where
  exclusion : ℕ
  bound : ℕ
  quota : ℕ

def source (g h : (ZMod p)ˣ) (d : ℕ) : Source p :=
  let B := radix p d
  let a := product d fun i => product d fun j => liftedBase g B (i + j)
  let v := product d fun j => liftedBase h⁻¹ B j
  ⟨a * v, PrimeTable.searchLimit (PrimeTable.budget p d), Recover.modulusCount p d⟩

/-- `Nat.minFac` tests two and then odd trial divisors up to the square root. -/
def Source.accept (S : Source p) (r : ℕ) : Bool :=
  decide ((2 ≤ r ∧ r.minFac = r) ∧ r ≠ 2 ∧ r ≠ p ∧ ¬ r ∣ S.exclusion)

def Source.fold (S : Source p) (step : α → ℕ → α) (init : α) : α :=
  foldFrom S.accept step (S.bound + 1) 0 S.quota init

def Source.length (S : Source p) : ℕ := S.fold (fun n _ => n + 1) 0

/-- Regenerate the other primes and multiply simultaneously modulo `p` and `r`. -/
def Source.cofactors (S : Source p) (r : ℕ) : ZMod p × ZMod r :=
  S.fold (fun t j => if j = r then t else (t.1 * j, t.2 * j)) (1, 1)

/-- The residue callback occurs only in the outer pass. -/
def Source.scan (S : Source p) (b : ℕ → ℕ) (P : ℕ) : CRT.State p :=
  S.fold (fun t r =>
    let c := S.cofactors r
    let a := ((b r : ZMod r) * c.2⁻¹).val
    ⟨t.truncated + P * a / r, t.weighted + a * c.1, t.modulus * r⟩) ⟨0, 0, 1⟩

def Source.stream (S : Source p) (b : ℕ → ℕ) (P : ℕ) : ℕ :=
  let t := S.scan b P
  let k := (t.truncated + P / 2) / P
  (t.weighted - (k : ZMod p) * t.modulus).val

variable (g h : (ZMod p)ˣ) (d : ℕ)

/-- Count using the actual number of selected primes, including for inputs
where the number of eligible primes could be smaller than the quota. -/
def count (b : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  let S := source g h d
  let P := Recover.scale S.length
  fun U => (((p - 1 : ℕ) : ZMod p)⁻¹ * (S.stream (b U) P : ZMod p)).val

def solve (b : ℕ → ℕ → ℕ) : Option ℕ :=
  FiniteField.solve p (count g h d b)

/-! ## Agreement with the sorted reference table -/

theorem accept_iff (r : ℕ) :
    (source g h d).accept r = true ↔
      r.Prime ∧ r ≠ 2 ∧ r ≠ p ∧ ¬ r ∣ PrimeTable.baseProduct g h d (radix p d) := by
  simp only [Source.accept, decide_eq_true_eq, source, product_eq, PrimeTable.baseProduct,
    Nat.prime_def_minFac]

private theorem sorted_candidates :
    (List.range ((source g h d).bound + 1)).filter (source g h d).accept =
      (PrimeTable.eligible g h d).sort (· ≤ ·) := by
  let xs := (List.range ((source g h d).bound + 1)).filter (source g h d).accept
  have hn : xs.Nodup := List.nodup_range.filter _
  have hs : xs.Pairwise (· ≤ ·) :=
    (List.pairwise_lt_range.filter _).imp (fun hlt => hlt.le)
  have he : xs.toFinset = PrimeTable.eligible g h d := by
    ext r
    simp only [xs, List.mem_toFinset, List.mem_filter, List.mem_range, Nat.lt_succ_iff,
      accept_iff, PrimeTable.eligible, Finset.mem_filter, Nat.mem_primesLE, and_assoc]
    rfl
  rw [← he]
  exact ((List.toFinset_sort _ hn).mpr hs).symm

theorem fold_eq (step : α → ℕ → α) (init : α) :
    (source g h d).fold step init = (PrimeTable.table g h d).foldl step init := by
  rw [Source.fold, foldFrom_eq, ← List.range_eq_range', sorted_candidates]
  rfl

theorem length_eq : (source g h d).length = (PrimeTable.table g h d).length := by
  rw [Source.length, fold_eq, List.foldl_add_const, one_mul, zero_add]

theorem cofactors_eq (r : ℕ) :
    (source g h d).cofactors r = CRT.scanCofactors (PrimeTable.table g h d) id r p := by
  rw [Source.cofactors, fold_eq]
  rfl

theorem scan_eq (b : ℕ → ℕ) (P : ℕ) :
    (source g h d).scan b P =
      CRT.scan (PrimeTable.table g h d) id b P p (PrimeTable.table g h d) := by
  rw [Source.scan, fold_eq]
  simp_rw [cofactors_eq]
  rfl

theorem stream_eq (b : ℕ → ℕ) (P : ℕ) :
    (source g h d).stream b P = CRT.stream (PrimeTable.table g h d) id b P p := by
  rw [Source.stream, scan_eq]
  rfl

theorem count_eq (b : ℕ → ℕ → ℕ) (U : ℕ) :
    count g h d b U = Recover.count p (PrimeTable.table g h d) b U := by
  simp only [count, length_eq, stream_eq, Recover.count]

/-- Exact agreement for arbitrary inputs and arbitrary local residues. -/
theorem solve_eq (b : ℕ → ℕ → ℕ) :
    solve g h d b = Recover.solve p (PrimeTable.table g h d) b := by
  exact congrArg (FiniteField.solve p) (funext (count_eq g h d b))

end DLog.PrimeStream
