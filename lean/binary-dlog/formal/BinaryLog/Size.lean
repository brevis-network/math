import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Explicit parameters for the binary-field reduction

The quadratic table has `q²` entries of `n` bits each. The bit bound below
is for the table alone. It does not charge for the work of constructing it.
-/

namespace BinaryLog.Size

/-- Arithmetic conditions and table length for dimension `n`,
binary radix exponent `k` and auxiliary degree `d`. -/
structure Bounds (n k d : ℕ) : Prop where
  hd : 3 ≤ d
  heven : Even d
  hk : 0 < k
  hdiv : n ∣ k * d
  hsize : 256 * d^2 ≤ 2^k
  hq : 2^k ≤ 2048 * n^2
  hbits : (2^k)^2 * n ≤ 4194304 * n^5
  hM : 0 < 2^n - 1
  hdvd : 2^n - 1 ∣ (2^k)^d - 1

/-- Take the first power of two strictly above `256 * d²`. -/
theorem bounds {n : ℕ} (hn : 2 ≤ n) :
    Bounds n (Nat.log2 (256 * (2*n)^2) + 1) (2*n) := by
  let d := 2*n
  let t := 256 * d^2
  let k := Nat.log2 t + 1
  have ht : t ≠ 0 := by unfold t d; positivity
  have hq : 2^k ≤ 2048*n^2 := by
    calc
      2^k = 2^t.log2 * 2 := pow_succ _ _
      _ ≤ t * 2 := Nat.mul_le_mul_right 2 (Nat.log2_self_le ht)
      _ = _ := by unfold t d; ring
  have hdiv : n ∣ k*d := dvd_mul_of_dvd_right (dvd_mul_left n 2) k
  refine ⟨by omega, ⟨n, by omega⟩, Nat.succ_pos _, hdiv, Nat.lt_log2_self.le, hq, ?_, ?_, ?_⟩
  · calc
      (2^k)^2*n ≤ (2048*n^2)^2*n :=
        Nat.mul_le_mul_right n (Nat.pow_le_pow_left hq _)
      _ = 4194304*n^5 := by ring
  · exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega))
  · rw [← pow_mul]
    exact Nat.pow_sub_one_dvd_pow_sub_one 2 hdiv

end BinaryLog.Size
