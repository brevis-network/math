import DLog.Program
import DLog.Result

/-!
# Weighted count for the rational reference program

The counter uses the rational input of each retained product and the same
closed-ball traversal as the evaluator. It obtains the prefix queries by
running the rational search with the same proposal. The count includes
internal tree nodes as well as leaves.

Each ordinary unit has weight `n^a`. For a product in dimension `D = 2d` we
reserve `D + 1` reduction calls at weight `n^a C^D D^(D/2)` each. This is a
pricing convention. No claim on the running time of an arbitrary proposal,
the exhaustive fallback, or the counter itself follows from the theorem.
-/

namespace DLog.ProgramWork

open Finset Filter DLog.DigitBoxes DLog.FiniteField DLog.Auxiliary DLog.DigitPhase
open DLog.PrimeTable DLog.LatticeRecovery DLog.Budget DLog.Cost DLog.SharpWork
open DLog.GramLoop (Proposal)
open DLog.RationalGeometry (QMat QV)

variable {p d r U n J : ℕ}

/-- The exact number of nodes in the traversal for one product, with the
same rational center, squared lengths and squared radius as the evaluator. -/
def treeVisits (S : Proposal) (b : ℕ) (z : Fin (d+d) → ℤ) (L : Fin (d+d) → ℕ)
    (A : QMat d) (c : QV d) (i : Box.ProductIndex (d+d) J) : ℕ :=
  let input := RationalFrameSum.input b z L A c i
    (Program.changes S d A (RationalProducts.width L i))
  ExactBall.rationalVisits input.center input.sq (64 * (Precision.bits b (d+d) : ℚ))

/-- Include one setup and the uniform allowance for local changes of basis. -/
def productCharge (S : Proposal) (b C : ℕ) (z : Fin (d+d) → ℤ) (L : Fin (d+d) → ℕ)
    (A : QMat d) (c : QV d) (i : Box.ProductIndex (d+d) J) : ℕ :=
  1 + (2*d + 1) * (C^(2*d) * (2*d)^d) + treeVisits S b z L A c i

/-- Use the same sparse index set, widths and rational phase data as
`Executable.frequency`. Empty boxes contribute no positive sums. -/
def frequencyCharge (S : Proposal) (g h : (ZMod p)ˣ) (U r : ℕ)
    (k : Fin d × Fin d) (t C : ℕ) : ℕ :=
  let B := radix p d
  let b := bits p r
  let L := lengths B U (p-1) k
  if ∀ i, 0 < L i then
    let w := generator r
    let A := reducedA g d B w t
    let c := reducedC h d B w t
    let z := corner B U (p-1) k
    1 + ∑ i ∈ RationalProducts.products b (stop b) L, productCharge S b C z L A c i
  else 0

/-- Accumulate the signed numerator pair while counting one visit per call.
The two components use a single recursion, including nodes with no children. -/
def measuredFold (branch : List ℤ → Finset ℤ) (f : List ℤ → ℤ × ℤ) :
    ℕ → List ℤ → (ℤ × ℤ) × ℕ
  | 0, z => (f z.reverse, 1)
  | n+1, z => (0, 1) + ∑ i ∈ branch z, measuredFold branch f n (i :: z)

theorem measuredFold_eq (branch : List ℤ → Finset ℤ) (f : List ℤ → ℤ × ℤ)
    (n : ℕ) (z : List ℤ) :
    measuredFold branch f n z =
      (RationalSum.foldLeaves branch f n z, ExactBall.nodeCount branch n z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [measuredFold, RationalSum.foldLeaves, ExactBall.nodeCount]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, ih, zero_add]
    · simp only [Prod.snd_add, Prod.snd_sum, ih]

/-- Use the exact branching intervals and leaf operation of `Product.accumulate`. -/
def measuredProduct (P : RationalSum.Product) (ℓ : ℕ) : (ℤ × ℤ) × ℕ :=
  measuredFold (ExactBall.rationalChoices P.center P.sq (64 * (ℓ : ℚ)))
    (fun xs => (P.scalar xs).evaluate ℓ) P.sq.length []

/-- Counting nodes in the product computation leaves its two numerators
unchanged and yields exactly the node term used in `productCharge`. -/
theorem measuredProduct_eq (S : Proposal) (b : ℕ) (z : Fin (d+d) → ℤ)
    (L : Fin (d+d) → ℕ) (A : QMat d) (c : QV d) (i : Box.ProductIndex (d+d) J) :
    let P := (RationalFrameSum.input b z L A c i
      (Program.changes S d A (RationalProducts.width L i))).toProduct
    let ℓ := Precision.bits b (d+d)
    measuredProduct P ℓ = (P.accumulate ℓ, treeVisits S b z L A c i) := by
  intro P ℓ
  rw [measuredProduct, measuredFold_eq]
  rfl


/-- Compute and charge each retained product in the same traversal. -/
def measuredWindow (S : Proposal) (b J C : ℕ) (z : Fin (d+d) → ℤ)
    (L : Fin (d+d) → ℕ) (A : QMat d) (c : QV d) : (ℚ × ℚ) × ℕ :=
  let ℓ := Precision.bits b (d+d)
  let v := ∑ i ∈ RationalProducts.products b J L,
    let P := (RationalFrameSum.input b z L A c i
      (Program.changes S d A (RationalProducts.width L i))).toProduct
    let m := measuredProduct P ℓ
    (m.1, 1 + (2*d+1) * (C^(2*d) * (2*d)^d) + m.2)
  (((v.1.1 : ℚ) / 2^(110*ℓ), (v.1.2 : ℚ) / 2^(110*ℓ)), 1 + v.2)

theorem measuredWindow_eq (S : Proposal) (b J C : ℕ) (z : Fin (d+d) → ℤ)
    (L : Fin (d+d) → ℕ) (A : QMat d) (c : QV d) :
    measuredWindow S b J C z L A c =
      (RationalFrameSum.evaluate b J z L A c
          (fun i => Program.changes S d A (RationalProducts.width L i)),
       1 + ∑ i ∈ RationalProducts.products b J L, productCharge S b C z L A c i) := by
  simp only [measuredWindow, Prod.fst_sum, Prod.snd_sum, measuredProduct_eq,
    RationalFrameSum.evaluate, RationalSum.traverse, RationalSum.accumulate, productCharge]

/-- Record the computed rational value and its charge together. -/
def measuredFrequency (S : Proposal) (g h : (ZMod p)ˣ) (U r : ℕ)
    (k : Fin d × Fin d) (t C : ℕ) : (ℚ × ℚ) × ℕ :=
  let B := radix p d
  let b := bits p r
  let L := lengths B U (p-1) k
  if ∀ i, 0 < L i then
    let w := generator r
    measuredWindow S b (stop b) C (corner B U (p-1) k) L
      (reducedA g d B w t) (reducedC h d B w t)
  else ((0, 0), 0)

/-- The instrumented and uninstrumented computations agree exactly. -/
theorem measuredFrequency_eq (S : Proposal) (g h : (ZMod p)ˣ) (U r : ℕ)
    (k : Fin d × Fin d) (t C : ℕ) :
    measuredFrequency S g h U r k t C =
      (Executable.frequency (Program.changes S) g h U r k t,
       frequencyCharge S g h U r k t C) := by
  simp only [measuredFrequency, Executable.frequency, frequencyCharge]
  split
  · exact measuredWindow_eq S _ _ _ _ _ _ _
  · rfl

/-- The negative transform contains one term for each frequency pair. -/
def boxCharge (S : Proposal) (g h : (ZMod p)ˣ) (U r : ℕ)
    (k : Fin d × Fin d) (C : ℕ) : ℕ :=
  (r-1)^2 + ∑ t ∈ range (r-1), frequencyCharge S g h U r k t C

/-- Reserve the same rescan and power-table allowances as in `Work`. -/
def primeCharge (S : Proposal) (g h : (ZMod p)ˣ) (d U r C : ℕ) : ℕ :=
  scanLimit (Nat.clog 2 p) d ^ 2 + r^2 +
    ∑ k ∈ Recover.indices p d U, boxCharge S g h U r k C

def prefixCharge (S : Proposal) (g h : (ZMod p)ˣ) (d C U : ℕ) : ℕ :=
  1 + scanLimit (Nat.clog 2 p) d ^ 2 +
    ((table g h d).map fun r => primeCharge S g h d U r C).sum

/-- Record the actual calls to the prefix counter of `Executable.search`. -/
def logSearch (S : Proposal) (g h : (ZMod p)ˣ) (d : ℕ) : List ℕ × Option ℕ :=
  solveLog p (Recover.count p (table g h d) (RationalInput.residues p
    (RationalInput.transform (Exponentials.negativeRoot p))
    (Executable.frequency (Program.changes S) g h (d := d))))

theorem logSearch_spec (S : Proposal) (g h : (ZMod p)ˣ) (d : ℕ) :
    (logSearch S g h d).1.length ≤ Nat.clog 2 p + 1 ∧
      (logSearch S g h d).2 = Executable.search (Program.changes S) g h d :=
  solveLog_spec _ _

def charge (S : Proposal) (g h : (ZMod p)ˣ) (d a C : ℕ) : ℕ :=
  ((logSearch S g h d).1.map (prefixCharge S g h d C)).sum * (Nat.clog 2 p)^a

/-- The rational counter uses exactly the digit count in `Program.runWith`.
At two, the program answers directly without a prefix search. -/
def operations (S : Proposal) (g h : (ZMod p)ˣ) (a C : ℕ) : ℕ :=
  if p = 2 then 1 else charge S g h (dimension (Nat.clog 2 p) 5) a C

/-- The rational traversal agrees node for node with its geometric frame. -/
theorem treeVisits_eq (S : Proposal) (n r : ℕ) (z : Fin (d+d) → ℤ) (L : Fin (d+d) → ℕ)
    (A : QMat d) (c : QV d) (i : Box.ProductIndex (d+d) J)
    (F : Precision.Frame (A.map (Rat.cast : ℚ → ℝ)) (Box.width L i))
    (hF : Program.changes S d A (RationalProducts.width L i) = RationalFrameSum.ofFrame F) :
    let s := (F.right ++ Enumeration.dual F.left).reverse
    let center := F.center (fun j => (c j : ℝ)) (Box.center (bitSize n r) z L i)
    treeVisits S (bitSize n r) z L A c i =
      Enumeration.visits (ExactBall.choices center s (Budget.radius n d r)) s [] := by
  intro s center
  rw [treeVisits, hF, Work.radius_eq]
  have he := RationalFrame.visits_eq (bitSize n r) z L A c i F
    (B := 64 * (Precision.bits (bitSize n r) (d+d) : ℚ)) (by positivity)
  push_cast at he
  exact he

/-- Validity of the checked change supplies the frame. No property of
the proposal itself is assumed. -/
theorem treeVisits_le (S : Proposal) (n r : ℕ) (hd : 0 < d)
    (z : Fin (d+d) → ℤ) (L : Fin (d+d) → ℕ) (hL : ∀ i, 0 < L i)
    (A : QMat d) (c : QV d) (i : Box.ProductIndex (d+d) J) :
    treeVisits S (bitSize n r) z L A c i ≤ nodes n d r := by
  obtain ⟨F, hF⟩ := (Program.valid S).product A L hL i
  have hdim : (F.reduction.input F.input).length = 2*d := by rw [F.dim, two_mul]
  have hb := ExactBall.inBall
    (F.center (fun j => (c j : ℝ)) (Box.center (bitSize n r) z L i))
    F.run.order.2 (Budget.radius n d r)
  exact (treeVisits_eq S n r z L A c i F hF).trans_le (run_bounds F.run hd hdim hb).2

/-- At odd primes the query record ends with the answer of the same execution. -/
theorem runWith_eq_log (S : Proposal) (g h : (ZMod p)ˣ) (hp : p ≠ 2) :
    Program.runWith S g h = (logSearch S g h (dimension (Nat.clog 2 p) 5)).2 := by
  rw [Program.runWith, Executable.solve, if_neg hp]
  exact (logSearch_spec S g h _).2.symm

/-- The per-product estimate permits the full reduction allowance even
when the alternating recursion stops early. -/
theorem product_le (S : Proposal) (h : Balanced n d) (e : Envelope n d r)
    (C : ℕ) (z : Fin (d+d) → ℤ) (L : Fin (d+d) → ℕ) (hL : ∀ i, 0 < L i)
    (A : QMat d) (c : QV d) (i : Box.ProductIndex (d+d) J) :
    productCharge S (bitSize n r) C z L A c i ≤ n^3 * (factor C * scale n)^d := by
  have hnodes := treeVisits_le S n r h.hd z L hL A c i
  let u := (factor C * scale n)^d
  have hs : 2*d ≤ 6 * scale n := by
    have h₀ := Nat.le_mul_of_pos_right d (clog_bounds h.hn).1
    have h₁ := (balance h.hd h.lower h.upper).2
    omega
  have h₀ : 1 ≤ u := by unfold u factor scale; exact Nat.one_le_pow _ _ (by positivity)
  have h₁ : C^(2*d) * (2*d)^d ≤ u := by
    rw [pow_mul, ← mul_pow]
    apply Nat.pow_le_pow_left
    calc
      _ ≤ C^2 * (6 * scale n) := Nat.mul_le_mul_left _ hs
      _ = 6*C^2 * scale n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  have h₂ : nodes n d r ≤ u := e.nodes_le.trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _)
  have h₃ : 2*d+3 ≤ n^3 := by
    have hn := h.hn
    have ht : 2^2 * n ≤ n^2 * n := Nat.mul_le_mul_right n (Nat.pow_le_pow_left hn 2)
    have hd := h.hdn
    rw [show n^3 = n^2 * n by ring]
    omega
  calc
    _ ≤ u + (2*d + 1) * u + u :=
      Nat.add_le_add (Nat.add_le_add h₀ (Nat.mul_le_mul_left _ h₁)) (hnodes.trans h₂)
    _ = (2*d+3) * u := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h₃

/-- Apply the sparse product bound to the actual rational index set. -/
theorem frequency_le (S : Proposal) (g h : (ZMod p)ˣ) (bal : Balanced (Nat.clog 2 p) d)
    (e : Envelope (Nat.clog 2 p) d r) {k : Fin d × Fin d}
    (hk : k ∈ Recover.indices p d U) (t C : ℕ) :
    frequencyCharge S g h U r k t C ≤ (Nat.clog 2 p)^4 * core (Nat.clog 2 p) d C := by
  let n := Nat.clog 2 p
  have hn : 2 ≤ n := bal.hn
  rw [Recover.indices_eq] at hk
  have hs := length_bounds (by unfold radix; positivity : 0 < radix p d) hk
  have hL : ∀ i, 0 < lengths (radix p d) U (p-1) k i := fun i => (hs i).1
  have hp := e.products_le (lengths (radix p d) U (p-1) k) (fun i => (hs i).2)
  simp only [frequencyCharge, if_pos hL, RationalProducts.products_eq]
  refine (Nat.add_le_add_left (sum_le_sum fun i _ => product_le S bal e C _ _ hL _ _ i) 1).trans ?_
  rw [sum_const, smul_eq_mul]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) 1).trans ?_
  have hpow : (2^80 * scale n^2 * Nat.clog 2 n)^(d+d) *
      (n^3 * (factor C * scale n)^d) = n^3 * core n d C := by
    rw [← two_mul, pow_mul, mul_left_comm, ← mul_pow]
    unfold core constant
    ring
  change 1 + (2^80 * scale n^2 * Nat.clog 2 n)^(d+d) *
      (n^3 * (factor C * scale n)^d) ≤ n^4 * core n d C
  rw [hpow]
  have hpos : 1 ≤ n^3 * core n d C := Nat.mul_pos (by positivity) (core_pos bal C)
  calc
    _ ≤ 2 * (n^3 * core n d C) := by omega
    _ ≤ n * (n^3 * core n d C) := Nat.mul_le_mul_right _ hn
    _ = _ := by ring

theorem box_le (S : Proposal) (g h : (ZMod p)ˣ) (bal : Balanced (Nat.clog 2 p) d)
    (e : Envelope (Nat.clog 2 p) d r) (hr : r ≤ scanLimit (Nat.clog 2 p) d)
    {k : Fin d × Fin d} (hk : k ∈ Recover.indices p d U) (C : ℕ) :
    boxCharge S g h U r k C ≤ (Nat.clog 2 p)^20 * perPrime (Nat.clog 2 p) d C := by
  let n := Nat.clog 2 p
  have hs : r-1 ≤ H n d * n^10 := (Nat.sub_le r 1).trans (hr.trans (scan_le bal.hn d))
  unfold boxCharge
  refine (Nat.add_le_add (Nat.pow_le_pow_left hs 2)
    (sum_le_sum fun t _ => frequency_le S g h bal e hk t C)).trans ?_
  rw [sum_const, smul_eq_mul, card_range]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _).trans ?_
  calc
    _ = n^20 * (H n d)^2 + n^14 * (H n d * core n d C) := by unfold n; ring
    _ ≤ n^20 * (H n d)^2 + n^20 * (H n d * core n d C) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (le_trans (by decide : 1 ≤ 2) bal.hn) (by decide))) _
    _ = _ := by unfold perPrime n; ring

theorem prime_le (S : Proposal) (g h : (ZMod p)ˣ) (bal : Balanced (Nat.clog 2 p) d)
    (e : Envelope (Nat.clog 2 p) d r) (hr : r ≤ scanLimit (Nat.clog 2 p) d)
    (U C : ℕ) :
    primeCharge S g h d U r C ≤ (Nat.clog 2 p)^23 * perPrime (Nat.clog 2 p) d C := by
  let n := Nat.clog 2 p
  let u := n^20 * perPrime n d C
  have hA : scanLimit n d ^ 2 ≤ u := square_le bal C
  have hB := (Nat.pow_le_pow_left hr 2).trans hA
  have hbox : (Recover.indices p d U).card ≤ n^2 := by
    rw [Recover.indices_eq]
    exact (card_activePairs_le ..).trans (Nat.pow_le_pow_left bal.hdn 2)
  unfold primeCharge
  refine (Nat.add_le_add (Nat.add_le_add hA hB)
    (sum_le_sum fun _ hk => box_le S g h bal e hr hk C)).trans ?_
  rw [sum_const, smul_eq_mul]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ hbox) _).trans ?_
  have hsmall : 2+n^2 ≤ n^3 := by
    have hn : 2 ≤ n := bal.hn
    have hsq := Nat.pow_le_pow_left hn 2
    have hm := Nat.mul_le_mul_right (n^2) hn
    rw [show n^3 = n*n^2 by ring]
    omega
  calc
    _ = (2+n^2) * u := by change u + u + n^2 * u = _; ring
    _ ≤ n^3 * u := Nat.mul_le_mul_right _ hsmall
    _ = _ := by unfold u n; ring

theorem prefix_le (S : Proposal) [Fact p.Prime] (g h : (ZMod p)ˣ)
    (bal : Balanced (Nat.clog 2 p) d)
    (env : ∀ r ∈ PrimeTable.table g h d, Envelope (Nat.clog 2 p) d r) (U C : ℕ) :
    prefixCharge S g h d C U ≤ (Nat.clog 2 p)^25 *
      (H (Nat.clog 2 p) d ^ 3 + H (Nat.clog 2 p) d ^ 2 * core (Nat.clog 2 p) d C) := by
  let n := Nat.clog 2 p
  let P := PrimeTable.table g h d
  let w := n^23 * perPrime n d C
  have hP : TableBound n d P := table_bound g h bal.hd bal.hdn
  have hn : 2 ≤ n := bal.hn
  have hh : 2 ≤ H n d := by unfold H height; omega
  have hsum : (P.map (fun r => primeCharge S g h d U r C)).sum ≤ P.length * w := by
    have he := List.sum_le_card_nsmul (P.map (fun r => primeCharge S g h d U r C)) w (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact prime_le S g h bal (env r hr) (hP.2 r hr) U C)
    simpa only [List.length_map, smul_eq_mul] using he
  have hscan : scanLimit n d ^ 2 ≤ w := (square_le bal C).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide)))
  have hone : 1 ≤ w := le_trans (by unfold scanLimit; exact Nat.one_le_pow _ _ (by positivity)) hscan
  have hlen : 2 + P.length ≤ n^2 * H n d := by
    have hle : P.length ≤ H n d + 2 := hP.1
    exact (show 2 + P.length ≤ 4 * H n d by omega).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2))
  calc
    _ ≤ w + w + P.length * w := Nat.add_le_add (Nat.add_le_add hone hscan) hsum
    _ = (2 + P.length) * w := by ring
    _ ≤ n^2 * H n d * w := Nat.mul_le_mul_right _ hlen
    _ = _ := by unfold w perPrime n; ring

/-- Combine the per-prefix bound with the count of actual bisection queries. -/
theorem charge_le_sharp (S : Proposal) [Fact p.Prime] (g h : (ZMod p)ˣ)
    (bal : Balanced (Nat.clog 2 p) d)
    (env : ∀ r ∈ PrimeTable.table g h d, Envelope (Nat.clog 2 p) d r) (a C : ℕ) :
    let n := Nat.clog 2 p
    charge S g h d a C ≤ n^(a+27) * (H n d ^ 3 + H n d ^ 2 * core n d C) := by
  intro n
  let w := n^25 * (H n d ^ 3 + H n d ^ 2 * core n d C)
  have hsum := List.sum_le_card_nsmul ((logSearch S g h d).1.map (prefixCharge S g h d C)) w (by
    intro x hx
    obtain ⟨U, _, rfl⟩ := List.mem_map.mp hx
    exact prefix_le S g h bal env U C)
  rw [List.length_map, smul_eq_mul] at hsum
  have hn : 2 ≤ n := bal.hn
  have hcount : (logSearch S g h d).1.length ≤ n^2 :=
    (logSearch_spec S g h d).1.trans (show n+1 ≤ n^2 by nlinarith)
  refine (Nat.mul_le_mul_right (n^a) (hsum.trans (Nat.mul_le_mul_right w hcount))).trans ?_
  exact le_of_eq (by unfold w; ring)

/-- Explicit upper bound before converting to natural logarithms. -/
theorem operations_le [Fact p.Prime] (S : Proposal) (g h : (ZMod p)ˣ) (hp : 3 ≤ p)
    (a C : ℕ) :
    operations S g h a C ≤ SharpLimits.weighted (Nat.clog 2 p) 5 (a+27) (constant C) 2 := by
  have hb := Result.balanced (LatticeRecovery.big_enough hp)
  rw [operations, if_neg (by omega : p ≠ 2)]
  exact charge_le_sharp S g h hb (fun _ hr => Result.envelope g h hb hr) a C

/-- The same asymptotic bound holds uniformly for the weighted count of
every proposal's own search. Correctness includes subgroup nonmembership
and the least nonnegative solution for an arbitrary base. -/
theorem all_proposals (a C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g h : (ZMod p)ˣ, ∀ S : GramLoop.Proposal,
      ((match Program.runWith S g h with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
       (operations S g h a C : ℝ) ≤ Real.exp ((2 * Real.sqrt 10 + ε) * naturalScale p)) := by
  have hk : 1 ≤ constant C := by
    unfold constant factor
    exact Nat.mul_pos (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop 3, SharpLimits.of_le_five (a+27) hk hε] with p h₁ h₂
  intro hp g h S
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨Program.runWith_correct S g h, h₂ _ (operations_le S g h h₁ a C)⟩

/-- Specialization to the self-contained program. The exhaustive
fallback can exceed the price assigned to a reduction call. -/
theorem solve (a C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ g h : (ZMod p)ˣ,
      ((match Program.solve g h with
       | none => h ∉ Subgroup.zpowers g
       | some i => IsLeast {j : ℕ | g ^ j = h} i) ∧
       (operations GramLoop.trivial g h a C : ℝ) ≤
         Real.exp ((2 * Real.sqrt 10 + ε) * naturalScale p)) := by
  filter_upwards [all_proposals a C hε] with p hp
  exact fun hprime g h => hp hprime g h GramLoop.trivial

end DLog.ProgramWork
