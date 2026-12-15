import DLog.Polyspace.MomentSplit

/-!
# Signed integer recovery for one denominator per Taylor order

This supplementary calculation models the centered residue convention in
modular_faces.py. It uses the verified Lean matrix traversal. The Python
vector implementation uses different local scalings. Only the total
scaling, integrality and congruence of a row enter the decoder lemma.
-/

namespace MomentRows

open ModularIntegral FaceMoments Finset DLog.IntegralError
open DLog.MomentTable (moment_bound guardBits guardFactor)
open DLog.MomentDenominator (axisDen coefficientDen)

def centered (B : ℕ) (x : ℤ) : ℤ :=
  (x + 2^B) % 2^(B+1) - 2^B

/-- This half-open convention maps the midpoint itself to -2^B. -/
theorem centered_eq {B : ℕ} {x y : ℤ} (hx : x ≡ y [ZMOD 2^(B+1)]) (hy : |y| < 2^B) :
    centered B x = y := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hy
  have he : (x+2^B) % 2^(B+1) = (y+2^B) % 2^(B+1) := hx.add_right _
  rw [centered, he, Int.emod_eq_of_lt (by omega) (by rw [pow_succ]; omega), add_sub_cancel_right]

def signed (B : ℕ) (v : ModularIntegral.Mod (B+1)) : Whole :=
  ⟨centered B v.re.val, centered B v.im.val⟩

theorem signed_eq {B : ℕ} (z : Whole) (h : ‖asComplex (whole z)‖ < 2^B) :
    signed B (modWhole (B+1) z) = z := by
  have step {a : ℤ} (ha : |a| < 2^B) :
      centered B ((a : ZMod (2^(B+1))).val : ℤ) = a := by
    apply centered_eq _ ha
    have he := (ZMod.intCast_eq_intCast_iff (↑(a : ZMod (2^(B+1))).val) a (2^(B+1))).mp
      (by simp)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using he
  have hr := (Complex.abs_re_le_norm _).trans_lt h
  have hi := (Complex.abs_im_le_norm _).trans_lt h
  simp [asComplex, whole, onPair] at hr hi
  ext
  · exact step (by exact_mod_cast hr)
  · exact step (by exact_mod_cast hi)

/-- K = halfBits + 1 is the bit length of the largest cleared denominator
plus the power/series magnitude guard and two extra bits. -/
def halfBits (p : Leaf) (S D : ℕ) :=
  Nat.log 2 (D*S^p.degree*p.degree.factorial) + 1 +
    guardBits ⌈p.height⌉₊ p.degree + 1

theorem room (p : Leaf) (S D : ℕ) :
    D*S^p.degree*p.degree.factorial * guardFactor p < 2^halfBits p S D := by
  refine Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
      (show 0 < guardFactor p by unfold guardFactor; positivity)) ?_
  rw [guardFactor, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold halfBits; omega)

/-- With the shared upper bound on the order, signs are recovered for
every row even when individual moments are much larger than their sum. -/
theorem recovered (p : Leaf) {S D j : ℕ} (hs : 0 < S) (hj : j ≤ p.degree)
    (z : Whole) (hz : whole z = (D : Exact) * S^j * j.factorial *
      moment (polynomial p.A p.u p.c) j) :
    signed (halfBits p S D) (modWhole _ z) = z := by
  have hle : D*S^j*j.factorial ≤ D*S^p.degree*p.degree.factorial :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs hj))
      (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_dvd_factorial hj))
  have h : ((D : ℝ)*(S : ℝ)^j * j.factorial) * guardFactor p < 2^halfBits p S D := by
    exact_mod_cast (Nat.mul_le_mul_right (guardFactor p) hle).trans_lt (room p S D)
  apply signed_eq
  rw [hz]
  simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (moment_bound p hj) (by positivity)).trans_lt h

section Traversal

open DLog.MomentDenominator (row_clears coefficientDen_pos axisDen_pos)

variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] [Fintype κ]

/-- Use one modular table for all orders but multiply each row by its
own clearing factor before centering. The scale 2^u is introduced by
the face traversal itself. -/
def read (p : Leaf) (w : Edges ι κ) (v : Vertices ι κ) (J : Finset ι)
    (row : Fin (p.degree+1) → κ) (col : κ) (h S D : ℕ) : Vector Whole (p.degree+1) :=
  let u := h * (J.card+1)
  let B := halfBits p S (D*2^u)
  let t := (tableRun (B+1) h w v J).val
  Vector.ofFn fun j => signed B
    (((D * S^j.val * j.val.factorial : ℕ) : ModularIntegral.Mod (B+1)) * t.read (row j) col)

theorem read_eq (p : Leaf) {w : Edges ι κ} {v : Vertices ι κ} {J : Finset ι}
    {q : Finset ι → Finset ι → κ → Exact} {h S D : ℕ}
    (hr : FacePaths.ColumnRecurrence w q J) (hv : ∀ T ⊆ J, v T = q J T)
    (hh : Admissible w v J h) (row : Fin (p.degree+1) → κ) (col : κ)
    (hS : coefficientDen p ∣ S) (hs : 0 < S) (hD : axisDen p.degree ^ p.dim ∣ D)
    (j : Fin (p.degree+1)) (hj : q ∅ ∅ (row j) = moment (polynomial p.A p.u p.c) j.val) :
    whole ((read p w v J row col h S D).get j) =
      ((D*2^(h * (J.card+1)) : ℕ) : Exact) * S^j.val * j.val.factorial *
        moment (polynomial p.A p.u p.c) j.val := by
  let u := h * (J.card+1)
  let B := halfBits p S (D*2^u)
  have hj' := Nat.le_of_lt_succ j.isLt
  obtain ⟨z, hz⟩ := RingHom.mem_range.mp (row_clears p hS hD hj')
  have ht := modular_sum (D := D*S^j.val*j.val.factorial) hr hv hh
    (fun _ : Unit => row j) col (B+1) z (by rw [Fintype.sum_unique, hj, hz])
  simp only [Fintype.sum_unique] at ht
  have he : whole ((2:Whole)^u * z) =
      ((D*2^u : ℕ) : Exact) * S^j.val * j.val.factorial *
        moment (polynomial p.A p.u p.c) j.val := by
    rw [map_mul, map_pow, map_ofNat, hz]
    push_cast
    ring
  have hm : (2 : ModularIntegral.Mod (B+1))^u * modWhole _ z =
      modWhole _ ((2:Whole)^u * z) := by rw [map_mul, map_pow, map_ofNat]
  simp only [read, Vector.get_ofFn, tableRun_eq]
  rw [ht, hm, recovered p hs hj' _ he]
  exact he

end Traversal

abbrev dim (p : Leaf) := Fintype.card (Fin p.dim)
abbrev order (p : Leaf) := p.degree + dim p
def edges (p : Leaf) := transitions (order p) p.A p.u p.c univ
def vertices (p : Leaf) := vertexColumn (order p) p.A p.u p.c
def scaleBits (p : Leaf) := (scan (edges p) (vertices p) univ).val
def common (p : Leaf) := axisDen p.degree ^ p.dim * 2^(scaleBits p * (dim p + 1))

/-- Actual integer rows with no rational normalization in between. -/
def vector (p : Leaf) :=
  read p (edges p) (vertices p) univ
    (fun j => ⟨j.val, by unfold order; omega⟩) 0 (scaleBits p)
    (coefficientDen p) (axisDen p.degree ^ p.dim)

theorem vector_eq (p : Leaf) (j : Fin (p.degree+1)) :
    whole ((vector p).get j) = (common p : Exact) * (coefficientDen p)^j.val *
      j.val.factorial * moment (polynomial p.A p.u p.c) j.val := by
  let row : Fin (p.degree+1) → Fin (order p+1) :=
    fun i => ⟨i.val, by unfold order; omega⟩
  refine read_eq p (transitions_correct (order p) p.A p.symm p.u p.c univ)
    (fun T _ => (indexed_vertex (order p) p.A p.u p.c univ T).symm)
    (scan_admissible _ _ _) row 0 (dvd_refl _) (DLog.MomentDenominator.coefficientDen_pos p)
    (dvd_refl _) j ?_
  rw [indexed_root, column, if_pos (by dsimp [order, dim, row]; omega)]

def evaluate (p : Leaf) (r : ℚ) : Exact :=
  let z := vector p
  DLog.MomentSplit.exactValue (fun j => if h : j < p.degree+1 then z.get ⟨j,h⟩ else 0)
    r.num r.den (coefficientDen p) (common p) p.degree

/-- Signed centering and binary splitting agree with the separate
rational rows for every symmetric quadratic and every rational scalar. -/
theorem main (p : Leaf) (r : ℚ) :
    evaluate p r = DLog.MomentTable.evaluateAt p (r : Exact) := by
  have hd : 0 < common p := Nat.mul_pos
    (pow_pos (DLog.MomentDenominator.axisDen_pos _) _) (by positivity)
  let v := moment (polynomial p.A p.u p.c)
  rw [evaluate, DLog.MomentSplit.exactValue_eq _ r.num r.den (coefficientDen p)
    (common p) p.degree (Rat.pos _) (DLog.MomentDenominator.coefficientDen_pos p)
    hd v, DLog.MomentTable.evaluateAt, DLog.MomentTable.horner_eq]
  · simp only [DLog.MomentTable.compute_eq, Rat.cast_def r]
    exact (Fin.sum_univ_eq_sum_range (fun j => ((r.num : Exact)/r.den)^j * v j) _).symm
  · intro j hj
    rw [dif_pos (Nat.lt_succ_of_le hj)]
    exact vector_eq p ⟨j, Nat.lt_succ_of_le hj⟩

-- Linear complex polynomial (-2+3i)x, forcing the singular transfer.
-- The order-j moment is (-2+3i)^j/(j+1)!.
private def linearTest : Leaf :=
  ⟨1, 0, by simp [Matrix.IsSymm], ![⟨-2, 3⟩], 0, 1, 0, 5⟩

#guard
  let z := evaluate linearTest (-5/24)
  (z.re, z.im) == (661043413/573308928, -153068585/382205952)

#print axioms centered_eq
#print axioms recovered
#print axioms read_eq
#print axioms vector_eq
#print axioms main

end MomentRows
