import Mathlib.Data.Nat.Log
import BinaryHermite.Basic

/-!
# Bounded binary searches for Hermite recovery

A search receives a true upper endpoint and finds the least true index.
The second return value records the number of probes. For a sequence of
minimum degrees the monotone test asks whether a strict drop from the
initial affine upper bound has occurred.
-/

namespace BinaryHermite

/-- Search the closed interval `[lo,lo+width]` and return the answer and
the actual number of tests. The upper endpoint is certified externally. -/
def bisect (test : ℕ → Bool) (lo width : ℕ) : ℕ × ℕ :=
  if width = 0 then (lo,0) else
    let h := width/2
    let next := if test (lo+h) then bisect test lo h
      else bisect test (lo+h+1) (width-h-1)
    (next.1,next.2+1)
termination_by width
decreasing_by all_goals omega

theorem bisect_probes (test : ℕ → Bool) (lo width : ℕ) {k : ℕ} (hk : width < 2^k) :
    (bisect test lo width).2 ≤ k := by
  induction k generalizing lo width with
  | zero =>
    have hz : width = 0 := by rw [pow_zero] at hk; omega
    rw [bisect,if_pos hz]

  | succ k ih =>
    rw [pow_succ] at hk
    rw [bisect]
    by_cases hw : width = 0
    · rw [if_pos hw]
      exact Nat.zero_le _
    rw [if_neg hw]
    dsimp only
    split
    · exact Nat.succ_le_succ (ih _ _ (by omega))
    · exact Nat.succ_le_succ (ih _ _ (by omega))

private theorem bisect_aux (test : ℕ → Bool) (lo width : ℕ)
    (hmono : ∀ i j, i ≤ j → j ≤ lo+width → test i = true → test j = true)
    (hlo : ∀ i < lo, test i = false) (hhi : test (lo+width) = true) :
    let v := (bisect test lo width).1
    v ≤ lo+width ∧ test v = true ∧ ∀ i < v, test i = false := by
  induction width using Nat.strong_induction_on generalizing lo with
  | h width ih =>
    rw [bisect]
    by_cases hw : width = 0
    · subst width
      simpa using And.intro (Nat.le_refl lo) (And.intro hhi hlo)
    rw [if_neg hw]
    dsimp only
    split
    next hm =>
      have ht := ih (width/2) (by omega) lo
        (fun i j hij hj => hmono i j hij (by omega)) hlo hm
      exact ⟨ht.1.trans (by omega),ht.2⟩
    next hm =>
      have he : lo+width/2+1+(width-width/2-1) = lo+width := by omega
      have hlo' : ∀ i < lo+width/2+1, test i = false := by
        intro i hi
        apply Bool.eq_false_iff.mpr
        exact fun ht => hm (hmono i _ (by omega) (by omega) ht)
      have ht := ih (width-width/2-1) (by omega) (lo+width/2+1)
        (fun i j hij hj => hmono i j hij (by omega)) hlo' (by rw [he]; exact hhi)
      exact ⟨ht.1.trans he.le,ht.2⟩

theorem bisect_spec (test : ℕ → Bool) (width : ℕ)
    (hmono : ∀ i j, i ≤ j → j ≤ width → test i = true → test j = true)
    (hhi : test width = true) :
    let v := (bisect test 0 width).1
    v ≤ width ∧ test v = true ∧ ∀ i < v, test i = false := by
  simpa only [Nat.zero_add] using bisect_aux test 0 width
    (by simpa only [Nat.zero_add]) (by simp) (by simpa only [Nat.zero_add])

/-- The initial affine bound becomes strict at the first exceptional step. -/
def firstDrop (m : ℕ → ℕ) (r Q : ℕ) : ℕ :=
  (bisect (fun i => decide (m i < m 0 + r*i)) 0 Q).1

private theorem slope {m : ℕ → ℕ} {r Q : ℕ}
    (hstep : ∀ i < Q, m (i+1) ≤ m i+r) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ Q) :
    m j + r*i ≤ m i + r*j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have ht := hstep j (by omega)
    have hh := ih (by omega)
    rw [Nat.mul_succ]
    omega

structure Drop (m : ℕ → ℕ) (r Q v : ℕ) : Prop where
  pos : 0 < v
  le : v ≤ Q
  lt : m v < m (v-1) + r
  before : ∀ i < v, m i = m 0 + r*i

theorem firstDrop_spec {m : ℕ → ℕ} {r Q : ℕ}
    (hstep : ∀ i < Q, m (i+1) ≤ m i+r)
    (hend : m Q ≤ m 0 + 1) (hbig : 1 < r*Q) :
    Drop m r Q (firstDrop m r Q) := by
  have ht := bisect_spec (fun i => decide (m i < m 0 + r*i)) Q
    (by
      intro i j hij hj
      simp only [decide_eq_true_eq]
      have := slope hstep hij hj
      omega)
    (by simp only [decide_eq_true_eq]; omega)
  let v := firstDrop m r Q
  change v ≤ Q ∧ decide (m v < m 0 + r*v) = true ∧
    ∀ i < v, decide (m i < m 0 + r*i) = false at ht
  have hd := of_decide_eq_true ht.2.1
  have hpos : 0 < v := by
    by_contra hn
    have h : v ≤ 0 := by omega
    rw [Nat.eq_zero_of_le_zero h,mul_zero,add_zero] at hd
    exact lt_irrefl _ hd
  have hb (i : ℕ) (hi : i < v) : m i = m 0 + r*i := by
    have hn := of_decide_eq_false (ht.2.2 i hi)
    have hu := slope hstep (Nat.zero_le i) (hi.le.trans ht.1)
    rw [mul_zero,add_zero] at hu
    omega
  refine ⟨hpos,ht.1,?_,hb⟩
  change m v < m (v-1) + r
  rw [hb (v-1) (by omega),Nat.add_assoc,← Nat.mul_succ,show (v-1).succ = v by omega]
  exact hd

end BinaryHermite
