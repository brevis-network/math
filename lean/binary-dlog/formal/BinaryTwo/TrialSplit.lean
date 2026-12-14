import BinaryTwo.ReportCost

/-!
# A bounded scan for the smooth part and retained order

Scan the integers 2 through B in increasing order. The next divisor
encountered is automatically prime, since all its smaller prime factors
have already been removed. Successive divisions by it extract the entire
power and record the factor for the two-input algorithm. Neither a
factorial nor a separate primality test occurs in the computation.
-/

namespace BinaryTwo.TrialSplit

open BinaryHermite BinaryLog.PrimePower

variable {p m n a q d B : ℕ}

/-- Divide until the first failed divisibility test. Fuel n is enough
for every positive input strictly below 2^n. -/
def divide (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (0,m)
  | t+1, m =>
    if p ∣ m then
      let z := divide p t (m/p)
      (z.1+1,z.2)
    else (0,m)

theorem divide_spec (hp : 1 < p) (hm : 0 < m) (hw : m < 2^n) :
    let z := divide p n m
    p^z.1*z.2=m ∧ ¬p ∣ z.2 := by
  induction n generalizing m with
  | zero => rw [pow_zero] at hw; omega
  | succ n ih =>
    rw [pow_succ] at hw
    rw [divide]
    split
    next hd =>
      have h₁ := Nat.div_pos (Nat.le_of_dvd hm hd) (by omega)
      have h₂ : m/p < 2^n := (Nat.div_lt_iff_lt_mul (by omega)).mpr
        (hw.trans_le (Nat.mul_le_mul_left _ hp))
      obtain ⟨he,hn⟩ := ih h₁ h₂
      dsimp only
      exact ⟨by rw [pow_succ',Nat.mul_assoc,he,Nat.mul_div_cancel' hd],hn⟩
    next hd => simp [hd]

/-- The number of divisibility tests in the extraction. -/
def tests (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, m => if p ∣ m then 1 + tests p t (m/p) else 1

theorem tests_le (p n m : ℕ) : tests p n m ≤ (divide p n m).1+1 := by
  induction n generalizing m with
  | zero => simp [tests]
  | succ n ih =>
    by_cases h : p ∣ m
    · simp only [tests,divide,if_pos h]
      have := ih (m/p)
      omega
    · simp [tests,divide,h]

/-- No prime up through the given threshold divides the number. -/
def Clean (B m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ m → B < p

theorem first_prime (hp : 1 < p) (hd : p ∣ m) (hc : Clean (p-1) m) : p.Prime := by
  apply Nat.prime_def_lt'.mpr
  refine ⟨hp,?_⟩
  intro j hj hlt hdiv
  have hu := hc _ (Nat.minFac_prime (by omega : j ≠ 1))
    ((Nat.minFac_dvd j).trans (hdiv.trans hd))
  have hv := Nat.minFac_le (by omega : 0 < j)
  omega

/-- Both orders and the prime powers of the smooth order. -/
structure Split (B m : ℕ) where
  S : ℕ
  L : ℕ
  factors : Factors S
  mul : S*L=m
  support : ∀ p : ℕ, p.Prime → p ∣ S → p ≤ B
  clean : Clean B L

private def finish (B m : ℕ) (hc : Clean B m) : Split B m :=
  ⟨1,m,.nil,one_mul _,fun _ hp hd => (hp.not_dvd_one hd).elim,hc⟩

private def attach {e t : ℕ} (hp : p.Prime) (he : 0 < e) (hb : p ≤ B)
    (hm : p^e*t=m) (hn : ¬p ∣ t) (z : Split B t) : Split B m := by
  have hd : z.S ∣ t := ⟨_,z.mul.symm⟩
  have hg := (hp.coprime_iff_not_dvd.mpr (fun h => hn (h.trans hd))).pow_left e
  refine ⟨p^e*z.S,z.L,.cons hp he hg z.factors,by rw [Nat.mul_assoc,z.mul,hm],?_,z.clean⟩
  intro j hj hjd
  rcases hj.dvd_mul.mp hjd with hu|hu
  · exact (Nat.le_of_dvd hp.pos (hj.dvd_of_dvd_pow hu)).trans hb
  · exact z.support _ hj hu

/-- There are r candidate divisors still to check. The candidate at
the current step is B-r+1, and its first power is tested here. -/
def scan (n B : ℕ) : (r m : ℕ) → r < B → 0 < m → m < 2^n → Clean (B-r) m → Split B m
  | 0,m,_,_,_,hc => finish B m hc
  | r+1,m,hr,hm,hw,hc => by
    let p := B-r
    have hp : 1 < p := by unfold p; omega
    have hc' : Clean (p-1) m := by rw [show p-1=B-(r+1) by unfold p; omega]; exact hc
    if hd : p ∣ m then
      have hpr := first_prime hp hd hc'
      let z := divide p n (m/p)
      have h₀ := Nat.div_pos (Nat.le_of_dvd hm hd) hpr.pos
      have hs := (divide_spec hp h₀ ((Nat.div_le_self _ _).trans_lt hw)).1
      have hn : ¬p ∣ z.2 := (divide_spec hp h₀ ((Nat.div_le_self _ _).trans_lt hw)).2
      have he : p^(z.1+1)*z.2=m := by
        rw [pow_succ',Nat.mul_assoc,hs,Nat.mul_div_cancel' hd]
      have hdiv : z.2 ∣ m := ⟨_,by rw [← he,Nat.mul_comm]⟩
      have ht : Clean p z.2 := by
        intro j hj hu
        have := hc' j hj (hu.trans hdiv)
        refine lt_of_le_of_ne (by omega) ?_
        intro h
        rw [← h] at hu
        exact hn hu
      exact attach hpr (Nat.succ_pos _) (Nat.sub_le _ _) he hn
        (scan n B r z.2 (by omega) (Nat.pos_of_dvd_of_pos hdiv hm)
          ((Nat.le_of_dvd hm hdiv).trans_lt hw) ht)
    else
      have ht : Clean p m := by
        intro j hj hu
        have := hc' j hj hu
        exact lt_of_le_of_ne (by omega) (fun h => hd (h ▸ hu))
      exact scan n B r m (by omega) hm hw ht

/-- Run the scan on a general positive n-bit number. -/
def run (n B m : ℕ) (hb : 0 < B) (hm : 0 < m) (hw : m < 2^n) : Split B m :=
  scan n B (B-1) m (by omega) hm hw (by
    intro p hp _
    have := hp.one_lt
    omega)


/-- The count follows the same branches as the scan. -/
def trialCount (n B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, m =>
    let p := B-r
    if p ∣ m then
      1 + tests p n (m/p) + trialCount n B r (divide p n (m/p)).2
    else 1 + trialCount n B r m

theorem scan_tests {r : ℕ} (hr : r < B) (hm : 0 < m) (hw : m < 2^n)
    (hc : Clean (B-r) m) :
    trialCount n B r m ≤ r + (scan n B r m hr hm hw hc).factors.digits := by
  induction r generalizing m with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [scan,trialCount]
    dsimp only
    split_ifs with hd
    · erw [dif_pos hd]
      simp only [attach,Factors.digits]
      have ht := tests_le (B-r) n (m/(B-r))
      generalize_proofs h₁ h₂ h₃ h₄
      have hrec := ih h₁ h₂ h₃ h₄
      omega
    · erw [dif_neg hd]
      generalize_proofs h₁ h₂
      have hrec := ih h₁ hm hw h₂
      omega

theorem Split.S_le (z : Split B m) (hm : 0 < m) : z.S ≤ m :=
  Nat.le_of_dvd hm ⟨_,z.mul.symm⟩

theorem Split.L_le (z : Split B m) (hm : 0 < m) : z.L ≤ m :=
  Nat.le_of_dvd hm ⟨_,by rw [Nat.mul_comm,z.mul]⟩

theorem count_bound (hb : 0 < B) (hm : 0 < m) (hw : m < 2^n) :
    trialCount n B (B-1) m < B-1+n := by
  have hc : Clean (B-(B-1)) m := by
    intro p hp _
    have := hp.one_lt
    omega
  let z := run n B m hb hm hw
  have h₁ : trialCount n B (B-1) m ≤ B-1+z.factors.digits := scan_tests (by omega) hm hw hc
  exact h₁.trans_lt (Nat.add_lt_add_left (z.factors.digits_lt ((z.S_le hm).trans_lt hw)) _)

open BinaryHermite.Square (remaining smooth)

/-- The disjoint prime supports determine the orders uniquely. -/
theorem Split.orders (P : Square n a q d) (z : Split (2*q) (2^n-1)) :
    z.S = smooth n q ∧ z.L = remaining n q := by
  have h₁ : z.L.Coprime (smooth n q) := by
    apply Nat.coprime_of_dvd
    intro p hp hl hs
    exact (z.clean p hp hl).not_ge (P.small_prime hp hs)
  have h₂ : (remaining n q).Coprime z.S := by
    apply Nat.coprime_of_dvd
    intro p hp hl hs
    exact (P.retained_large hp hl).not_ge (z.support p hp hs)
  have he : z.L = remaining n q := by
    apply Nat.dvd_antisymm
    · apply h₁.dvd_of_dvd_mul_left
      rw [P.smooth_mul]
      exact dvd_of_mul_left_eq _ z.mul
    · apply h₂.dvd_of_dvd_mul_left
      rw [z.mul]
      exact Square.remaining_dvd n q
  refine ⟨?_,he⟩
  exact Nat.mul_right_cancel P.remaining_pos (by rw [← he,z.mul,he,P.smooth_mul])

/-- Only the positive group order and the bound 2q are used by the scan. -/
def split (P : Square n a q d) : Split (2*q) (2^n-1) :=
  run n (2*q) (2^n-1) (by have := P.q_pos; omega) P.M_pos
    (BinaryHecke.Parameters.Good.M_lt n)

theorem split_eq (P : Square n a q d) :
    (split P).S = smooth n q ∧ (split P).L = remaining n q :=
  (split P).orders P

theorem split_cost (P : Square n a q d) :
    trialCount n (2*q) (2*q-1) (2^n-1) < 2*q-1+n :=
  count_bound (by have := P.q_pos; omega) P.M_pos (BinaryHecke.Parameters.Good.M_lt n)

theorem standard_cost (hn : 4 ≤ n) :
    let q := Parameters.q (2*n)
    trialCount n (2*q) (2*q-1) (2^n-1) < 2^15*n^2 + n := by
  have h := split_cost (Parameters.square (by omega : 2 ≤ n))
  have hq := Parameters.q_bound_input hn
  dsimp only
  omega

variable {K : Type*} [Field K] [DecidableEq K]

/-- Directly consume the factor list computed by the trial scan. -/
def smoothReport (P : Square n a q d) (x y : K) : Report × List ℕ :=
  let z := split P
  ReportCost.ph z.S z.factors x y

theorem smoothReport_cost (P : Square n a q d) (x y : K) :
    ReportCost.products (smoothReport P x y).2 ≤ n*(9+2*q)*(2*n) := by
  let z := split P
  have ht := ReportCost.ph_bound z.factors z.support x y
  have hs := (z.S_le P.M_pos).trans_lt (BinaryHecke.Parameters.Good.M_lt n)
  exact (ht.products_le hs).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (z.factors.digits_lt hs).le))

theorem smoothReport_correct [Fintype K] (P : Square n a q d) (hL : (split P).L=1)
    (hK : Fintype.card K=2^n) (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    Report.Valid x y (smoothReport P x y).1 := by
  have hm := (split P).mul
  rw [hL,mul_one] at hm
  rw [smoothReport,ReportCost.ph_eq]
  exact Report.ph_correct _ (by rw [hm,← hK]; exact FiniteField.pow_card_sub_one_eq_one _ hx)
    (by rw [hm,← hK]; exact FiniteField.pow_card_sub_one_eq_one _ hy)

theorem smoothReport_eq [Fintype K] (P : Square n a q d) (hL : (split P).L=1)
    (hK : Fintype.card K=2^n) (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    (smoothReport P x y).1 = P.smoothReport x y :=
  (smoothReport_correct P hL hK x y hx hy).unique
    (P.smoothReport_correct ((split_eq P).2.symm.trans hL) hK x y hx hy)

end BinaryTwo.TrialSplit
