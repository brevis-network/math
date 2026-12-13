import DLog.SquareTheta
import DLog.AdaptiveTheta
import DLog.PairPayload
import DLog.LLLTerminal
import DLog.DuplicationStorage

/-!
# Rational sizes in the reduction to a square theta sum

The square approximation and the exact rectangular factor use the same
Schur pivots and normalized leading rows. The rectangular factor is used
only in the proof of the size bound. The square evaluator never constructs
that factor.
-/

namespace DLog.SquareBits

open Matrix Finset
open RationalGeometry (QMat QV castMatrix)
open RationalLLL (coefficients project)
open PairRows (Height Entries Coordinates detBits)
open PairSquares (rows budgets places)
open SquareApprox (upperRoot approx)
open GramMatrix (Valid)

variable {n H K J : ℕ}

section Roots

private theorem nat_height {a : ℕ} (h : a ≤ 2 ^ H) : Height (a : ℚ) H := by
  simpa only [Height, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast] using
    And.intro h (Nat.one_le_two_pow (n := H))

private theorem sqrt_le {a b : ℕ} (h : a ≤ b ^ 2) : a.sqrt ≤ b := by
  exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (h.trans_lt
    (Nat.pow_lt_pow_left (Nat.lt_succ_self b) (by decide))))

/-- The exact-square branch needs no extra bits from the precision argument. -/
theorem exact_root_height {q : ℚ} (hq : Height q H) :
    Height ((Nat.sqrt (q.num.natAbs * q.den) : ℚ) / (q.den : ℚ)) (2 * H) := by
  have hs := sqrt_le ((Nat.mul_le_mul hq.1 hq.2).trans_eq (sq _).symm)
  exact ((nat_height hs).div (nat_height hq.2)).mono (by omega)

/-- The integer argument to the square root in the inexact branch. -/
theorem radicand_le {q : ℚ} (hq : Height q H) (p : ℕ) :
    q.num.natAbs * q.den * (2 ^ (p + 3)) ^ 2 ≤ (2 ^ (H + (p + 3))) ^ 2 := by
  rw [pow_add 2 H, mul_pow, sq (2 ^ H)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hq.1 hq.2)

/-- Both branches of the executable upper square root. -/
theorem upperRoot_height {q : ℚ} (hq : Height q H) (p : ℕ) :
    Height (upperRoot q p) (2 * (H + p) + 7) := by
  unfold upperRoot
  dsimp only
  split
  · exact (exact_root_height hq).mono (by omega)
  · let N := q.num.natAbs * q.den * (2 ^ (p + 3)) ^ 2
    have hn : N.sqrt + 1 ≤ 2 ^ (H + (p + 3) + 1) := by
      have he : N.sqrt ≤ 2 ^ (H + (p + 3)) := sqrt_le (radicand_le hq p)
      have hp := Nat.one_le_two_pow (n := H + (p + 3))
      rw [pow_succ]
      omega
    have hd : q.den * 2 ^ (p + 3) ≤ 2 ^ (H + (p + 3)) := by
      rw [pow_add 2 H]
      exact Nat.mul_le_mul_right _ hq.2
    exact ((nat_height hn).div (nat_height hd)).mono (by omega)

end Roots

section Elimination

private def joined (r : ℚ) (u : Vector ℚ n) (M : QMat n) : QMat (n+1) :=
  of (vecCons (vecCons r fun j => r * u.get j) fun i => vecCons 0 (M i))

/-- Expose a step of the cached square algorithm as a matrix identity. -/
private theorem approx_step (G : QMat (n+1)) (p : ℕ) : approx G p =
    joined (upperRoot (G 0 0) p) (coefficients G) (approx (project G (coefficients G)) p) := by
  let M := joined (upperRoot (G 0 0) p) (coefficients G) (approx (project G (coefficients G)) p)
  rw [approx, FastMatrix.tabulate_eq]
  ext i j
  change ((Vector.ofFn fun k => Vector.ofFn (M k)).get i).get j = M i j
  rw [Vector.get_ofFn, Vector.get_ofFn]

private theorem pivot_pos {G : QMat (n+1)} (hg : Valid G) : 0 < G 0 0 := by
  have h := RationalLLL.leading_det_pos hg (Nat.succ_le_succ (Nat.zero_le n))
  rwa [RationalLLL.leading_det_succ hg (Nat.zero_le n), det_isEmpty, mul_one] at h

private theorem pivot_height {q : ℚ} (hq : 0 < q) (hb : places q ≤ K) :
    Height q (2 * K) := by
  have h := (Nat.le_pow_clog (by decide : 1 < 4) (q.num.natAbs * q.den + 1)).trans
    (Nat.pow_le_pow_right (by decide) hb)
  rw [show 4 = (2 : ℕ)^2 by decide, ← pow_mul] at h
  have hp := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have h₁ := Nat.le_mul_of_pos_right q.num.natAbs q.den_pos
  have h₂ := Nat.le_mul_of_pos_left q.den hp
  exact ⟨by omega, by omega⟩

private theorem split_nonzero {q : ℚ} (hq : 0 < q) :
    ∃ x ∈ PairSquares.split q, x ≠ 0 := by
  by_contra! h
  apply hq.ne'
  rw [← PairSquares.split_sum hq.le]
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  simp [h x hx]

private theorem row_height {G : QMat n} (hg : (castMatrix G).PosDef)
    (he : Entries G H) (v : QV n) (hv : v ∈ rows G) (i : Fin n) :
    Height (v i) (16 * detBits n H + 1) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  have hh := PairRows.factor_entry_bound hg he
  rw [PairSquares.factor, FastMatrix.tabulate_eq] at hh
  have hi := hh ⟨k, hk⟩ i
  change Height (((rows G).toArray[k]'(by rw [List.size_toArray]; exact hk)) i) _ at hi
  rwa [List.getElem_toArray] at hi

private theorem coefficients_height {G : QMat (n + 1)} (hg : Valid G)
    (hr : ∀ v ∈ rows G, ∀ i, Height (v i) J) (i : Fin n) :
    Height ((coefficients G).get i) (2 * J) := by
  obtain ⟨x, hx, hn⟩ := split_nonzero (pivot_pos hg)
  have he : x • PairSquares.row (coefficients G) ∈ rows G := by
    rw [rows, List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have h := (hr _ he i.succ).div (hr _ he 0)
  simp only [Pi.smul_apply, smul_eq_mul, PairSquares.row, Fin.cons_zero, Fin.cons_succ,
    mul_one, mul_div_cancel_left₀ _ hn] at h
  rw [two_mul]
  exact h

private theorem approx_aux {G : QMat n} (hg : Valid G) (p : ℕ)
    (hb : ∀ b ∈ budgets G, b ≤ K) (hr : ∀ v ∈ rows G, ∀ i, Height (v i) J) :
    Entries (approx G p) (2 * (2 * K + p) + 7 + 2 * J) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    have hq := pivot_height (pivot_pos hg) (hb (places (G 0 0)) (by simp [budgets]))
    have hx := upperRoot_height hq p
    have hbt : ∀ b ∈ budgets (project G (coefficients G)), b ≤ K := by
      intro b h
      exact hb b (by rw [budgets, FastMatrix.tabulate_eq]; exact List.mem_cons_of_mem _ h)
    have hrt : ∀ v ∈ rows (project G (coefficients G)), ∀ i, Height (v i) J := by
      intro v hv i
      have he : PairSquares.extend v ∈ rows G := by
        rw [rows, FastMatrix.tabulate_eq, List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨v, hv, rfl⟩)
      simpa only [PairSquares.extend, Fin.cons_succ] using hr _ he i.succ
    have ht := ih (RationalLLL.projection_le hg 0).1 hbt hrt
    intro i j
    rw [approx_step, joined, of_apply]
    cases i using Fin.cases with
    | zero =>
      rw [cons_val_zero]
      cases j using Fin.cases with
      | zero => simpa only [cons_val_zero] using hx.mono (Nat.le_add_right _ (2 * J))
      | succ j => rw [cons_val_succ]; exact hx.mul (coefficients_height hg hr j)
    | succ i =>
      rw [cons_val_succ]
      cases j using Fin.cases with
      | zero => rw [cons_val_zero]; exact PairRows.height_zero _
      | succ j => rw [cons_val_succ]; exact ht i j

/-- The bit length is linear in the requested rounding precision.
The other term comes from minors of the original Gram matrix. -/
theorem approx_height {G : QMat n} (hg : (castMatrix G).PosDef)
    (he : Entries G H) (p : ℕ) :
    Entries (approx G p) (48 * detBits n H + 2 * p + 13) := by
  obtain ⟨R, hr, hd⟩ := PairPoisson.factor_exists hg
  have hv : Valid G := ⟨R, hd, hr.symm⟩
  have hb (b : ℕ) (h : b ∈ budgets G) : b ≤ 4 * detBits n H + 1 := by
    obtain ⟨j, hj, rfl⟩ := PairRows.budget_eq hv h
    exact ((PairRows.leading_height he (Nat.succ_le_of_lt hj)).div
      (PairRows.leading_height he hj.le)).places_le.trans (by omega)
  exact (approx_aux hv p hb (row_height hg he)).mono (by omega)

end Elimination

section Payload

open PairPayload (digits payload)

theorem digits_height (q : ℚ) : Height q (digits q) := by
  have hn := Nat.le_pow_clog (by decide : 1 < 2) (q.num.natAbs + 1)
  have hd := Nat.le_pow_clog (by decide : 1 < 2) (q.den + 1)
  unfold digits
  exact ⟨(Nat.le_succ _).trans (hn.trans (Nat.pow_le_pow_right (by decide) (by omega))),
    (Nat.le_succ _).trans (hd.trans (Nat.pow_le_pow_right (by decide) (by omega)))⟩

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Each individual entry and the number of rows are bounded by the sum
of binary digit counts of the basis, shift and frequency. -/
theorem payload_bounds (F : Matrix ι κ ℚ) (a ξ : ι → ℚ) :
    let P := payload F a ξ
    Fintype.card ι ≤ P ∧ Entries F P ∧ Coordinates a P ∧ Coordinates ξ P := by
  intro P
  have hr (i : ι) : (∑ j, digits (F i j)) + digits (a i) + digits (ξ i) ≤ P :=
    single_le_sum (f := fun k => (∑ j, digits (F k j)) + digits (a k) + digits (ξ k))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : Fintype.card ι = ∑ _ : ι, (1 : ℕ) := by simp
    rw [he]
    refine sum_le_sum fun i _ => ?_
    have h : 1 ≤ digits (a i) := by unfold digits; omega
    omega
  · intro i j
    have he : digits (F i j) ≤ ∑ l, digits (F i l) :=
      single_le_sum (f := fun l => digits (F i l)) (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact (digits_height _).mono (by have := hr i; omega)
  · intro i
    exact (digits_height _).mono (by have := hr i; omega)
  · intro i
    exact (digits_height _).mono (by have := hr i; omega)

/-- Concatenating the two column blocks does not change the binary payload. -/
theorem payload_reorder (F : Matrix ι κ ℚ) (e : Fin n ≃ κ) (a ξ : ι → ℚ) :
    payload (F.submatrix id e) a ξ = payload F a ξ := by
  unfold payload
  exact sum_congr rfl fun i _ =>
    congrArg (fun x => x + digits (a i) + digits (ξ i)) (e.sum_comp fun j => digits (F i j))

end Payload

section Geometry

open SquareShift (gram center offset delta turn frequency)
open SquareTheta (projected basis shift precision)
open PairPayload (payload)

variable {ι : Type} [Fintype ι] {F : Matrix ι (Fin n) ℚ} {a ξ : ι → ℚ}

/-- The actual query made to a square evaluator. -/
structure Query (n : ℕ) where
  B : QMat n
  c : QV n
  ν : QV n
  p : ℕ

def query (F : Matrix ι (Fin n) ℚ) (a ξ : ι → ℚ) (t : ℕ) : Query n :=
  let B := basis F a t
  let c := shift F B a
  ⟨B, c, frequency F B ξ, t + SquareSeries.height B c + 4⟩

theorem evaluate_eq (O : BallTheta.Oracle) (F : Matrix ι (Fin n) ℚ) (a ξ : ι → ℚ) (t : ℕ) :
    let q := query F a ξ t
    SquareTheta.evaluate O F a ξ t =
      Exponentials.mul (SquareSeries.gain (delta F a) (turn F a ξ) q.p) (O n q.B q.c q.ν q.p) :=
  rfl

def gramBits (P : ℕ) := P * (P + P + 1)

def centerBits (n P : ℕ) := n * (4 * detBits n (gramBits P) + gramBits P + 1)

def projectedBits (n P : ℕ) := n * (P + centerBits n P + 1)

def offsetBits (n P : ℕ) := P + projectedBits n P + 1

def scalarBits (n P : ℕ) := P * (offsetBits n P + offsetBits n P + 1)

def rootBits (n P t : ℕ) := t + PairRows.massBits n P P + 2

def basisBits (n P t : ℕ) := 48 * detBits n (gramBits P) + 2 * rootBits n P t + 13

def shiftBits (n P t : ℕ) := n * (basisBits n P t + centerBits n P + 1)

def frequencyBits (n P t : ℕ) := n * (4 * detBits n (basisBits n P t) + gramBits P + 1)

def requestBits (n P t : ℕ) := t + PairRows.massBits n n (basisBits n P t) + 4

def dataBits (n P t : ℕ) := basisBits n P t + shiftBits n P t + frequencyBits n P t

def payloadBits (n P t : ℕ) := n * ((n + 2) * (2 * dataBits n P t + 3))

theorem gram_height (hF : Entries F H) (hm : Fintype.card ι ≤ H) :
    Entries (gram F) (gramBits H) := by
  rw [SquareShift.gram_eq]
  exact (hF.transpose.mul hF).mono (Nat.mul_le_mul_right _ hm)

theorem gram_pos (hf : Function.Injective F.mulVec) : (castMatrix (gram F)).PosDef := by
  have hp := PosDef.conjTranspose_mul_self _ (PairReference.embed_injective hf)
  rw [conjTranspose_eq_transpose_of_trivial] at hp
  have he : castMatrix (gram F) = (PairNode.embed F)ᵀ * PairNode.embed F := by
    rw [SquareShift.gram_eq]
    ext i j
    exact RingHom.map_matrix_mul _ _ _ _ (Rat.castHom ℝ)
  rwa [he]

theorem transpose_height (hF : Entries F H) (hm : Fintype.card ι ≤ H) (ha : Coordinates a H) :
    Coordinates (Fᵀ *ᵥ a) (gramBits H) :=
  fun i => (hF.transpose.mulVec ha i).mono (Nat.mul_le_mul_right _ hm)

theorem center_height (hF : Entries F H) (hm : Fintype.card ι ≤ H) (ha : Coordinates a H) :
    Coordinates (center F a) (centerBits n H) := by
  have hi : Entries (gram F)⁻¹ (4 * detBits n (gramBits H)) :=
    PairRows.inverse (gram_height hF hm)
  rw [center, RationalGeometry.inverse_eq]
  simpa only [Fintype.card_fin, centerBits] using hi.mulVec (transpose_height hF hm ha)

theorem height_le (hF : Entries F H) (a : ι → ℚ) :
    SquareSeries.height F a ≤ PairRows.massBits n (Fintype.card ι) H :=
  Nat.clog_le_of_le_pow (PairRows.power_le hF a)

theorem precision_le (hF : Entries F H) (hm : Fintype.card ι ≤ H) (a : ι → ℚ) (t : ℕ) :
    precision F a t ≤ rootBits n H t := by
  have hh := height_le hF (projected F a)
  have he : PairRows.massBits n (Fintype.card ι) H ≤ PairRows.massBits n H H := by
    unfold PairRows.massBits PairRows.widthBits PairRows.leftBits detBits
    gcongr
  unfold precision rootBits
  exact Nat.add_le_add_right (Nat.add_le_add_left (hh.trans he) _) _

theorem basis_height (hf : Function.Injective F.mulVec) (hF : Entries F H)
    (hm : Fintype.card ι ≤ H) (a : ι → ℚ) (t : ℕ) :
    Entries (basis F a t) (basisBits n H t) := by
  have hp := precision_le hF hm a t
  exact (approx_height (gram_pos hf) (gram_height hF hm) (precision F a t)).mono
    (by unfold basisBits; omega)

theorem request_le (hf : Function.Injective F.mulVec) (hF : Entries F H)
    (hm : Fintype.card ι ≤ H) (a ξ : ι → ℚ) (t : ℕ) :
    (query F a ξ t).p ≤ requestBits n H t := by
  have he := height_le (basis_height hf hF hm a t) (shift F (basis F a t) a)
  rw [Fintype.card_fin] at he
  exact Nat.add_le_add_right (Nat.add_le_add_left he _) _

private theorem dot_height {u v : ι → ℚ} (hu : Coordinates u H) (hv : Coordinates v H)
    {m : ℕ} (hm : Fintype.card ι ≤ m) :
    Height (u ⬝ᵥ v) (m * (H + H + 1)) := by
  have he := Height.sum univ (fun i => (hu i).mul (hv i))
  rw [card_univ] at he
  exact he.mono (Nat.mul_le_mul_right _ hm)

/-- The height parameters bound normalized numerators and denominators by
powers of two. All bounds use only the column count, the sum of input
digit lengths, and the requested absolute precision. -/
structure Geometry (F : Matrix ι (Fin n) ℚ) (a ξ : ι → ℚ) (t P : ℕ) : Prop where
  rows : Fintype.card ι ≤ P
  gram : Entries (SquareShift.gram F) (gramBits P)
  center : Coordinates (SquareShift.center F a) (centerBits n P)
  projected : Coordinates (SquareTheta.projected F a) (projectedBits n P)
  offset : Coordinates (SquareShift.offset F a) (offsetBits n P)
  delta : Height (SquareShift.delta F a) (scalarBits n P)
  turn : Height (SquareShift.turn F a ξ) (scalarBits n P)
  root : precision F a t ≤ rootBits n P t
  basis : Entries (query F a ξ t).B (basisBits n P t)
  shift : Coordinates (query F a ξ t).c (shiftBits n P t)
  frequency : Coordinates (query F a ξ t).ν (frequencyBits n P t)
  request : (query F a ξ t).p ≤ requestBits n P t
  payload : PairPayload.payload (query F a ξ t).B (query F a ξ t).c (query F a ξ t).ν ≤
    payloadBits n P t

theorem geometry_of_bounds (hf : Function.Injective F.mulVec) (hm : Fintype.card ι ≤ H)
    (hF : Entries F H) (ha : Coordinates a H) (hξ : Coordinates ξ H) (t : ℕ) :
    Geometry F a ξ t H := by
  have hc := center_height hF hm ha
  have hp : Coordinates (projected F a) (projectedBits n H) := by
    simpa only [Fintype.card_fin, projected, projectedBits] using hF.mulVec hc
  have ho : Coordinates (offset F a) (offsetBits n H) :=
    fun i => (ha i).sub (hp i)
  have hb := basis_height hf hF hm a t
  have hs : Coordinates (shift F (basis F a t) a) (shiftBits n H t) := by
    simpa only [Fintype.card_fin, shift, shiftBits] using hb.mulVec hc
  have hi : Entries (basis F a t)⁻¹ (4 * detBits n (basisBits n H t)) :=
    PairRows.inverse hb
  have hv : Coordinates (frequency F (basis F a t) ξ) (frequencyBits n H t) := by
    rw [frequency, RationalGeometry.inverse_eq]
    simpa only [Fintype.card_fin, frequencyBits] using hi.transpose.mulVec (transpose_height hF hm hξ)
  have hξ' : Coordinates ξ (offsetBits n H) := fun i => (hξ i).mono (by unfold offsetBits; omega)
  refine ⟨hm, gram_height hF hm, hc, hp, ho, dot_height ho ho hm,
    dot_height hξ' ho hm, precision_le hF hm a t, hb, hs, hv, request_le hf hF hm a ξ t, ?_⟩
  have he := PairPayload.payload_le
    (hb.mono (by unfold dataBits; omega : basisBits n H t ≤ dataBits n H t))
    (fun i => (hs i).mono (by unfold dataBits; omega))
    (fun i => (hv i).mono (by unfold dataBits; omega))
  simpa only [Fintype.card_fin, query, payloadBits] using he

/-- Size control for exactly the data sent by `SquareTheta.evaluate`. -/
theorem geometry (hf : Function.Injective F.mulVec) (a ξ : ι → ℚ) (t : ℕ) :
    Geometry F a ξ t (payload F a ξ) := by
  obtain ⟨hm, hF, ha, hξ⟩ := payload_bounds F a ξ
  exact geometry_of_bounds hf hm hF ha hξ t

end Geometry

end DLog.SquareBits
