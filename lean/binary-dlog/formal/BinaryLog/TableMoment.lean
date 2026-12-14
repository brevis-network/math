import BinaryLog.Gap
import BinaryLog.Moment
import BinaryLog.Parameters
import BinaryLog.RadixBasic

/-!
# From the indexed common-power table to the Gram data

The table is queried only at elements of the field with q² elements.
The two nonnegative offsets r and s allow either direction for the
half-radix correction.
-/

namespace BinaryLog.Moment

variable {I K : Type*} [Field I] [Fintype I] [DecidableEq I] [Field K] [CharP K 2]

/-- A masked second moment obtained using the input table and public parameters. -/
def inputGram (q : ℕ) (e : I →+* K) (α : K) (u : I) (T : I → K) (c r s v w : ℕ) : K :=
  ∑ z : Iˣ, e (z : I) ^ (v+q*w) *
    (T z * normBase q e α z ^ c /
      (normBase q e α z ^ r * (T (u*z) * normBase q e α (u*z) ^ (c+s))))

omit [CharP K 2] [Fintype I] [DecidableEq I] in
theorem factors_orbit {q d : ℕ} (e : I →+* K) (α : K) (u : I)
    (a : Fin d × Bool → ℕ) (hu : u ^ q = u) :
    Gap.factors (orbit q d e α u) a =
      pairedPoly α (e u) q (fun i => a (i, false)) (fun i => a (i, true)) := by
  have h : ∀ i : ℕ, e u ^ (q ^ i) = e u := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, ← map_pow, hu]
  simp only [Gap.factors, Fintype.prod_prod_type, Fintype.prod_bool, orbit, if_true,
    Bool.false_eq_true, if_false, one_mul, Finset.prod_mul_distrib, pairedPoly, digitPoly,
    mul_pow, h]
  rw [mul_comm]

/-- Correctness of the masked second moment computed from the input table. -/
theorem inputGram_eq {q k d m : ℕ} (e : I →+* K) (hcard : Fintype.card I = q^2)
    (α : K) (u : I) (a : Fin d × Bool → ℕ) (x c r s : ℕ)
    (hq : q = 2^k) (hq' : 2 ≤ q) (hu : u^q = u) (hu₀ : u ≠ 0)
    (hα : α^(q^d) = α) (hbig : α^(q^2) ≠ α)
    (ha : Radix.pack q (fun i => a (i,false)) + r ≡ x+c [MOD q^d-1])
    (hb : Radix.pack q (fun i => a (i,true)) + (x+(c+s)) ≡ 0 [MOD q^d-1])
    (hm : m ≤ q/8) (hS : (∑ i, a i) + q/8 ≤ m*q) (v w : ℕ)
    (hv : 0 < v) (hw : 0 < w) (hv' : v ≤ q-2) (hw' : w ≤ q-2) :
    inputGram q e α u (fun z => normBase q e α z ^ x) c r s v w =
      (transfer (Gap.factors (orbit q d e α u) a).coeff q v m *
       transfer (Gap.factors (orbit q d e α u) a).coeff q w m).trace := by
  have hu' : e u ^ q = e u := by rw [← map_pow, hu]
  have hsum : (∑ i, a (i,false)) + (∑ i, a (i,true)) + q/8 ≤ m*q := by
    rw [Fintype.sum_prod_type] at hS
    simp only [Fintype.sum_bool, Finset.sum_add_distrib] at hS
    rw [add_comm (∑ i, a (i,false))]
    exact hS
  rw [factors_orbit e α u a hu]
  rw [← masked_second_moment e hcard α (e u) (fun i => a (i,false)) (fun i => a (i,true))
    x c r s (fun t => pairFactor α t q ^ x) (fun _ _ => rfl) hq hq' hu'
    ((map_ne_zero e).mpr hu₀) hα hbig ha hb hm hsum v w hv hw hv' hw']
  simp only [inputGram, maskedPair, normBase, pairFactor, map_mul]

end BinaryLog.Moment

