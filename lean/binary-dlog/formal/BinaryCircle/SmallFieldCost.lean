import BinaryCircle.SmallField
import BinaryCircle.MarkedCost

/-!
# Arithmetic budget for the two binary searches and the marked field

The binary tests follow the actual stopping index. For the low d bits
of a candidate, the budget includes d+1 index comparisons and one
power-of-two shift, division, and remainder per bit. It also rebuilds
the successful list after the scan. These are arithmetic operation
counts. Costs of allocating lists and processing individual machine
bits are excluded, as are curve selection and construction of embeddings.
-/

namespace BinaryCircle.SmallField.Cost

open BinaryTwo.Parameters (q q_pow q_log2 q_bound_input)
open BinaryHecke.CurveSearch (Rational)

def build (d : ℕ) : ℕ := 4*d+1

def scan (d : ℕ) : ℕ → ℕ → ℕ
  | _,0 => 0
  | i,t+1 => build d + Rabin.Cost.test 1 (candidate d i) +
      if accept d i then 0 else scan d (i+1) t

def total (d : ℕ) := scan d 0 (2^d) + build d

theorem scan_bound (d i t : ℕ) :
    scan d i t ≤ (build d + Rabin.Cost.budget 1 d) * trials d i t := by
  induction t generalizing i with
  | zero => simp [scan,trials]
  | succ t ih =>
    have ht := Rabin.Cost.test_bound 1 _ (degree d i) (length d i)
    rw [scan,trials]
    split
    · rw [add_zero,mul_one]
      exact Nat.add_le_add_left ht _
    rw [Nat.mul_add,mul_one]
    exact Nat.add_le_add (Nat.add_le_add_left ht _) (ih _)

theorem per_candidate (d : ℕ) : build d + Rabin.Cost.budget 1 d ≤ 64*(d+2)^4 := by
  unfold build Rabin.Cost.budget
  have h := Nat.div_le_self d 2
  calc
    _ ≤ 4*d+1 + (d+2 + (42*(d+2)^2*1+16*(d+2)^3)*d) := by gcongr
    _ ≤ _ := by ring_nf; omega

theorem total_bound (d : ℕ) : total d ≤ 64*(d+2)^4 * (count d+1) := by
  rw [total,Nat.mul_succ]
  apply Nat.add_le_add
  · exact (scan_bound d 0 _).trans (Nat.mul_le_mul_right _ (per_candidate d))
  exact (Nat.le_add_right _ _).trans (per_candidate d)

theorem pair (m : ℕ) :
    total m + total (2*m) ≤ 64*(2*m+2)^4*(count m+count (2*m)+2) := by
  rw [show count m+count (2*m)+2 = count m+1+(count (2*m)+1) by omega,
    Nat.mul_add]
  refine Nat.add_le_add ((total_bound m).trans ?_) (total_bound _)
  gcongr
  omega

variable {n : ℕ}

theorem width (hn : 4 ≤ n) : (q (2*n)).log2 ≤ 6*n := by
  have h : (q (2*n)).log2 ≤ 14+2*n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    rw [q_log2,← q_pow,pow_add]
    conv_rhs => rw [Nat.mul_comm 2 n,pow_mul]
    exact (q_bound_input hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  omega

theorem standard (hn : 4 ≤ n) :
    let m := (q (2*n)).log2
    total m + total (2*m) ≤ 2^52*n^8 := by
  let m := (q (2*n)).log2
  have hm : m ≤ 6*n := width hn
  have hw : 2*m+2 ≤ 16*n := by omega
  have ht : count m + count (2*m) ≤ 2^29*n^4 := count_standard hn
  have h₄ : 1 ≤ n^4 := Nat.one_le_pow _ _ (by omega)
  have hc : count m + count (2*m)+2 ≤ 2^30*n^4 := by omega
  exact (pair m).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 64
    (Nat.pow_le_pow_left hw 4)) hc).trans_eq (by ring))

theorem marked {k : Type*} [Field k] [DecidableEq k] [Fintype k] {H : ℕ}
    (hn : 4 ≤ n) (b : Rational k (2*n) H) (enc : k ≃ Fin (q (2*n))) :
    MarkedConstruction.Cost.search b enc n ≤ 2^33*n^7 := by
  have hq := q_bound_input hn
  have h₂ : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
  have h₁ : q (2*n)+1 ≤ 2^15*n^2 := by omega
  have h₃ : (q (2*n)).log2+1 ≤ 8*n := by have := width hn; omega
  have hd : 2*n+2 ≤ 4*n := by omega
  apply (MarkedConstruction.Cost.polynomial_bound b enc (by omega) rfl).trans
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 128 h₁)
    (Nat.pow_le_pow_left hd 4)) h₃).trans_eq (by ring)

theorem three_searches {k : Type*} [Field k] [DecidableEq k] [Fintype k] {H : ℕ}
    (hn : 4 ≤ n) (b : Rational k (2*n) H) (enc : k ≃ Fin (q (2*n))) :
    let m := (q (2*n)).log2
    total m + total (2*m) + MarkedConstruction.Cost.search b enc n ≤ 2^53*n^8 := by
  have ht := standard hn
  have hm := marked hn b enc
  have hpow : n^7 ≤ n^8 := Nat.pow_le_pow_right (by omega) (by decide)
  dsimp only at ht ⊢
  omega

end BinaryCircle.SmallField.Cost
