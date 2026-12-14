import BinaryKummer.FamilyRun
import BinaryKummer.FamilyDegrees
import BinaryLog.LinearCost

/-!
# Quantitative bounds for Kummer preprocessing

This is a weighted arithmetic schedule. Field operations and powers,
modular operations, index tests and lookups are primitives. The linear
solver schedule is charged an additional factor for recomputing relation
entries. The prime-power comparison count is the one from the instrumented
routine. Field model construction, the input embedding and the online
decoder are separate. This file makes no assertion about evaluator timing.
-/

namespace BinaryKummer.Family.Cost

open BinaryLog

variable {a s q b j : ℕ}

theorem binary_width (p : Parameters a s q b j) : 4*a*b ≤ q := by
  have ha : a ≤ s := by rw [p.hs]; exact Nat.lt_two_pow_self.le
  have hd : 4*b ≤ s := by have := (Pipeline.size_bounds p.hd p.size).2.1; omega
  rw [show 4*a*b = a*(4*b) by ring,p.hq,sq]
  exact Nat.mul_le_mul ha hd

theorem ambient_width (p : Parameters a s q b j) : 4*a*(q-1) ≤ 4*q^2 := by
  have ha : a ≤ s := by rw [p.hs]; exact Nat.lt_two_pow_self.le
  have hs : s ≤ q := p.hq.symm ▸ Nat.le_self_pow (by decide) s
  rw [sq,← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (ha.trans hs)) (Nat.sub_le _ _)

theorem modulus_width (p : Parameters a s q b j) :
    (part a s q b).log2 + 1 ≤ q := by
  have hp := Nat.le_of_dvd p.small_pos p.dvd_small
  have hl := (Nat.log2_lt p.retained.pos.ne').mpr (hp.trans_lt p.bit_size)
  exact Nat.le_trans hl (binary_width p)

theorem large_width (p : Parameters a s q b j) : big q < 2^(4*q^2) := by
  rw [big,p.ambient_binary]
  exact (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)).trans_le
    (Nat.pow_le_pow_right (by decide) (ambient_width p))

/-- Width of the large power used when stripping the coefficient primes.
The first argument to Euclid is still just the subfield order. -/
theorem strip_width (p : Parameters a s q b j) :
    (q^2-1)^(4*a*b) < 2^(2*q^2) ∧
    Linear.Cost.steps (small s b) ((q^2-1)^(4*a*b)) ≤ 2*q := by
  have hq : 0 < q := by have := p.hq3; omega
  have hs : small s b < 2^q :=
    p.bit_size.trans_le (Nat.pow_le_pow_right (by decide) (binary_width p))
  refine ⟨?_,Linear.Cost.steps_le hs _⟩
  calc
    _ ≤ (q^2-1)^q := Nat.pow_le_pow_right p.base_pos (binary_width p)
    _ < ((2^q)^2)^q := Nat.pow_lt_pow_left
      (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)))
      hq.ne'
    _ = _ := by rw [← pow_mul,← pow_mul,show q*(2*q) = 2*q^2 by ring]

/-- Large-index inversion in the projection and recombination steps can
use Bézout with polynomial-length signed intermediates. -/
theorem index_width (p : Parameters a s q b j) {x y : ℕ}
    (hx : x ≤ big q) (hy : y ≤ big q) :
    Linear.Cost.steps x y ≤ 8*q^2 ∧
    Linear.Cost.peak x y 1 0 ≤ 2^(32*q^4) ∧
    Linear.Cost.peak x y 0 1 ≤ 2^(32*q^4) := by
  have hx' := hx.trans_lt (large_width p)
  have hy' := hy.trans_lt (large_width p)
  rw [show 8*q^2 = 2*(4*q^2) by ring, show 32*q^4 = 2*(4*q^2)^2 by ring]
  exact ⟨Linear.Cost.steps_le hx' _,Linear.Cost.peak_bits hx' hy' (by decide) (by decide),
    Linear.Cost.peak_bits hx' hy' (by decide) (by decide)⟩

variable {I U K : Type*} [Field I] [Fintype I] [DecidableEq I]
  [Fintype U] [DecidableEq U] [Field K] [DecidableEq K]

/-- The arithmetic schedule of the actual relation matrix solver. -/
theorem matrix_bound (p : Parameters a s q b j)
    (R : Row I U → U → ZMod (part a s q b))
    (hI : Fintype.card I = q) (idx : I ≃ Fin ((2^a)^2)) (cols : List U)
    (hl : cols.length = q+1) :
    Linear.Cost.schedule R (Enumerate.rows idx cols) cols ≤ 2^17*q^9 := by
  have hq := p.hq3
  have hm := modulus_width p
  have hs : (part a s q b).log2+2 ≤ 2*q := by omega
  have hw : cols.length + (Enumerate.rows idx cols).length + 1 ≤ 4*q^2 := by
    rw [Enumerate.rows_length hI,hl]
    nlinarith
  calc
    _ ≤ _ := Linear.Cost.schedule_bound R (Enumerate.rows idx cols) cols
    _ ≤ 256*(4*q^2)^4*(2*q) := by gcongr
    _ = _ := by ring

/-- Number of generator tests and digit comparisons on the small part. -/
def comparisons (p : Parameters a s q b j) (A : I → K) (idx : I ≃ Fin ((2^a)^2)) : ℕ :=
  let is := Search.elements idx
  (is.map fun i => (PrimePower.measuredTable A (small s b) (smooth a s q b)
      p.factors is i).2).sum

omit [Fintype I] [Field I] [DecidableEq I] in
theorem comparisons_bound (p : Parameters a s q b j) (A : I → K)
    (idx : I ≃ Fin ((2^a)^2)) : comparisons p A idx ≤ 2*q^4 := by
  have hs := binary_width p
  have hq : q ≤ q^2 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ q*((4*a*b)*(q+(q^2-1))) := smooth_comparisons p A idx
    _ ≤ q*(q*(2*q^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hs (by omega))
    _ = _ := by ring

/-- Slot weights for the scalar and point searches, trial division of
the smooth part, and orbit testing. Every candidate up to `q²-1` receives
a full scan up to that bound for primality and a width-sized division loop. -/
def searches (q : ℕ) : ℕ :=
  q*(q+1) + 3*q^2 + q^2*(q^2+q+1) + q*(2*q+1)^2

/-- Two norm factors, two shifts per factor, two lists of roots per shift.
Each list tests all `q²` candidates and has exactly `j` roots. For a root,
the radial extension scans at most `q²` pairs with a character lookup of
at most `q` powers. -/
def conversion (q j : ℕ) : ℕ :=
  8*q*(q^2 + j*q^2*(q+1))

/-- Overweight every matrix solver operation by two nested small-field
scans, covering the trace, character and circle sum in a row entry. -/
def entryWeight (q : ℕ) := 32*(q+1)^2

def preprocessing (p : Parameters a s q b j)
    (R : Row I U → U → ZMod (part a s q b)) (A : I → K)
    (idx : I ≃ Fin ((2^a)^2)) (cols : List U) : ℕ :=
  searches q + conversion q j + 16*(comparisons p A idx + q^2) +
    entryWeight q * Linear.Cost.schedule R (Enumerate.rows idx cols) cols

theorem searches_bound (hq : 1 ≤ q) : searches q ≤ 32*q^4 := by
  have h₂ : q ≤ q^2 := Nat.le_self_pow (by decide) _
  have h₃ : q^2 ≤ q^3 := Nat.pow_le_pow_right hq (by decide)
  have h₄ : q^3 ≤ q^4 := Nat.pow_le_pow_right hq (by decide)
  unfold searches
  nlinarith

theorem conversion_bound (p : Parameters a s q b j) : conversion q j ≤ 24*q^5 := by
  have hj : j ≤ q := (Nat.le_of_dvd (by have := p.hq3; omega : 0 < q-1)
    (show j ∣ q-1 by rw [← p.hj]; exact dvd_mul_left _ _)).trans (Nat.sub_le ..)
  have hq : 1 ≤ q := by have := p.hq3; omega
  have h₁ : q+1 ≤ 2*q := by omega
  have h₂ : q^2 ≤ q^4 := Nat.pow_le_pow_right hq (by decide)
  unfold conversion
  calc
    _ ≤ 8*q*(q^4 + q*q^2*(2*q)) := by gcongr
    _ = _ := by ring

/-- Polynomial in the family parameter `q`, with the matrix solve and
prime-power comparison counts instantiated at their actual list sizes. -/
theorem preprocessing_bound (p : Parameters a s q b j)
    (R : Row I U → U → ZMod (part a s q b)) (A : I → K)
    (hI : Fintype.card I = q) (idx : I ≃ Fin ((2^a)^2)) (cols : List U)
    (hl : cols.length = q+1) :
    preprocessing p R A idx cols ≤ 2^25*q^11 := by
  have hq : 1 ≤ q := by have := p.hq3; omega
  have h₄ : q^4 ≤ q^11 := Nat.pow_le_pow_right hq (by decide)
  have h₅ : q^5 ≤ q^11 := Nat.pow_le_pow_right hq (by decide)
  have h₂ : q^2 ≤ q^11 := Nat.pow_le_pow_right hq (by decide)
  have hw : entryWeight q ≤ 128*q^2 := by
    unfold entryWeight
    calc
      _ ≤ 32*(2*q)^2 := by gcongr; omega
      _ = _ := by ring
  have hm := Nat.mul_le_mul hw (matrix_bound p R hI idx cols hl)
  rw [show 128*q^2*(2^17*q^9) = 2^24*q^11 by ring] at hm
  have hs := searches_bound hq
  have hc := conversion_bound p
  have hp := comparisons_bound p A idx
  unfold preprocessing
  omega

variable {L : Type*} [Field L] [Fintype L] [DecidableEq L]

/-- Instantiate preprocessing with the same matrix, norm bases and point
order as `Family.run`. -/
def setup (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (e : I →+* L) (f : L →+* K) (θ : K) (idx : I ≃ Fin ((2^a)^2))
    (coeff : L ≃ Fin (q^2)) : ℕ :=
  let _ := Fintype.ofList (Enumerate.points q coeff) (Enumerate.mem_points coeff)
  let D := chooseData p hI idx p.retained.dvd p.retained.const
  let A := Enumerate.circle hI idx e
  let z := (beta q j θ (f (chooseOmega q coeff)))⁻¹
  preprocessing p (D.rows A) (normBase s (f.comp e) z) idx (Enumerate.points q coeff)

theorem setup_bound (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (hL : Fintype.card L = q^2)
    (e : I →+* L) (f : L →+* K) (θ : K) (idx : I ≃ Fin ((2^a)^2))
    (coeff : L ≃ Fin (q^2)) :
    setup p hI e f θ idx coeff ≤ 2^25*q^11 := by
  let _ := Fintype.ofList (Enumerate.points q coeff) (Enumerate.mem_points coeff)
  dsimp only [setup]
  exact preprocessing_bound p _ _ hI idx _ (Enumerate.points_length hL coeff)

/-- Combine the weighted preprocessing budget with an online decoder
whose radix is `s` and whose ambient degree is `4*a*(q-1)`. -/
theorem combined_bound (p : Parameters a s q b j) {u v : ℕ}
    (hu : u ≤ 2^25*q^11) (hv : v ≤ 2^20*(4*a*(q-1)+1)*s^12) :
    u+v ≤ 2^26*q^11 := by
  have hq : 0 < q := by have := p.hq3; omega
  have hq' : 0 < q^2 := Nat.pow_pos hq
  have hn := ambient_width p
  have he : s^12 = q^6 := by rw [p.hq,← pow_mul]
  have hm : v ≤ 2^20*5*q^11 := by
    calc
      _ ≤ _ := hv
      _ ≤ 2^20*(5*q^2)*q^6 := by rw [he]; gcongr; omega
      _ = 2^20*5*q^8 := by ring
      _ ≤ 2^20*5*q^11 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by decide))
  omega

set_option exponentiation.threshold 512 in
theorem near_power {u n : ℕ} (hu : 0 < u) (hn : n = 2^u-1 ∨ n = 2^u+1) :
    ∃ a s q j, Parameters a s q n j ∧ n ∣ 4*a*n ∧ 2^26*q^11 ≤ 2^312*n^66 := by
  obtain ⟨a,s,q,j,p,hd,hq⟩ := Degrees.near_power hu hn
  have hn' := p.hb
  have h₁ : n+1 ≤ 2*n := by omega
  refine ⟨a,s,q,j,p,hd,?_⟩
  calc
    _ ≤ 2^26*((256*(4*n)^2*(2*n))^2)^11 := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (hq.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h₁) _)) _)
    _ = _ := by ring

set_option exponentiation.threshold 512 in
theorem short_period {n h C : ℕ} (hh : 0 < h) (hn : 0 < n)
    (hp : n ∣ 2^h-1) (hc : 2^h ≤ n^C) :
    ∃ a s q j, Parameters a s q n j ∧ n ∣ 4*a*n ∧
      2^26*q^11 ≤ 2^290*n^(44+22*C) := by
  obtain ⟨a,s,q,j,p,hd,hq⟩ := Degrees.short_period hh hn hp
  refine ⟨a,s,q,j,p,hd,?_⟩
  calc
    _ ≤ 2^26*((256*(4*n)^2*n^C)^2)^11 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (hq.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hc) _)) _)
    _ = _ := by rw [pow_add,Nat.mul_comm 22 C,pow_mul]; ring

end BinaryKummer.Family.Cost
