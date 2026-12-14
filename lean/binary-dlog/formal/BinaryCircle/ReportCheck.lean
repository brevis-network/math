import BinaryCircle.FastEngine

/-!
# Independent power checks and the complete class of exponents

Testing a claimed period against the two inputs suffices to prove a
negative answer, without factoring the period or assuming its minimality.
For a positive answer the check verifies a witness below the claimed
period. Its minimality follows when the period is the actual base order.
-/

namespace BinaryCircle.ReportCheck

open BinaryHermite (Report)
open BinaryTwo.Fast (power power_eq multiplications multiplications_le)

variable {G : Type*} [Field G] {n k : ℕ} {x y : G} {r : Report}

/-- What the power checks establish for an untrusted report. -/
def Statement (n : ℕ) (x y : G) (r : Report) : Prop :=
  0 < r.period ∧ r.period < 2^n ∧ x^r.period=1 ∧
  match r.answer with
  | none => y^r.period ≠ 1
  | some k => k < r.period ∧ x^k=y

theorem Statement.negative (h : Statement n x y r) (ha : r.answer=none) :
    ¬ ∃ j : ℕ, x^j=y := by
  have hy := h.2.2.2
  rw [ha] at hy
  exact Report.certificate h.2.2.1 hy

theorem Statement.positive (h : Statement n x y r) (ha : r.answer=some k) :
    k < r.period ∧ x^k=y := by
  have hy := h.2.2.2
  rw [ha] at hy
  exact hy

/-- A period certificate for the true order determines all solutions. -/
theorem solution_class (hv : Report.Valid x y r) (hp : 0 < r.period)
    (ha : r.answer=some k) :
    k < r.period ∧ ∀ j : ℕ, x^j=y ↔ j % r.period=k := by
  have h := hv.correct
  rw [ha] at h
  have hfin := orderOf_pos_iff.mp (hv.order ▸ hp)
  have he : x^(k%r.period)=y := by
    rw [hv.order]
    exact (pow_eq_pow_of_modEq (Nat.mod_modEq k _) (pow_orderOf_eq_one x)).trans h.1
  have hk := (h.2 _ he).trans_lt (Nat.mod_lt _ hp)
  refine ⟨hk,?_⟩
  intro j
  rw [← h.1,hfin.pow_eq_pow_iff_modEq,Nat.ModEq,← hv.order,Nat.mod_eq_of_lt hk]

theorem Statement.valid_of_order (h : Statement n x y r) (ho : r.period=orderOf x) :
    Report.Valid x y r := by
  refine Report.of_correct h.1 ho ?_
  cases ha : r.answer with
  | none => exact h.negative ha
  | some j =>
    obtain ⟨hj,he⟩ := h.positive ha
    refine ⟨he,?_⟩
    intro i hi
    have hfin := orderOf_pos_iff.mp (ho ▸ h.1)
    have ht := hfin.pow_eq_pow_iff_modEq.mp (he.trans hi.symm)
    rw [Nat.ModEq,← ho,Nat.mod_eq_of_lt hj] at ht
    exact ht.trans_le (Nat.mod_le _ _)

theorem statement_of_valid [Fintype G] (hG : Fintype.card G=2^n) (hx : x ≠ 0)
    (hv : Report.Valid x y r) : Statement n x y r := by
  have hs : 0 < Fintype.card G-1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hd := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _ hx)
  have hp : 0 < r.period := hv.order.symm ▸ Nat.pos_of_dvd_of_pos hd hs
  refine ⟨hp,?_,by rw [hv.order,pow_orderOf_eq_one],?_⟩
  · rw [hv.order,← hG]
    exact (Nat.le_of_dvd hs hd).trans_lt (Nat.sub_lt (by omega) Nat.one_pos)
  · cases ha : r.answer with
    | none => exact (hv.negative ha).2
    | some j =>
      have h := hv.correct
      rw [ha] at h
      exact ⟨(solution_class hv hp ha).1,h.1⟩

variable [DecidableEq G]

/-- Oversized input exponents are rejected before any power using them.
The second coordinate records the number of field multiplications. -/
def inspect (n : ℕ) (x y : G) (r : Report) : Bool × ℕ :=
  if 0 < r.period ∧ r.period < 2^n then
    let c := multiplications r.period
    if power x r.period = 1 then
      match r.answer with
      | none => (decide (power y r.period ≠ 1),c+c)
      | some j =>
        if j < r.period then (decide (power x j = y),c+multiplications j) else (false,c)
    else (false,c)
  else (false,0)

def check (n : ℕ) (x y : G) (r : Report) := (inspect n x y r).1

theorem check_iff : check n x y r = true ↔ Statement n x y r := by
  unfold check inspect Statement
  cases ha : r.answer <;> simp only [power_eq] <;> split_ifs <;> simp_all

theorem cost (n : ℕ) (x y : G) (r : Report) : (inspect n x y r).2 ≤ 4*n := by
  unfold inspect
  split
  next hp =>
    have hc := multiplications_le hp.2
    dsimp only
    split
    · cases r.answer with
      | none => dsimp only; omega
      | some j =>
        dsimp only
        split
        next hj => have := multiplications_le (hj.trans hp.2); dsimp only; omega
        next => dsimp only; omega
    · dsimp only; omega
  next => exact Nat.zero_le _

theorem no_solution (h : check n x y r=true) (ha : r.answer=none) :
    ¬ ∃ j : ℕ, x^j=y :=
  (check_iff.mp h).negative ha

theorem check_result [Fintype G] (build : Build n G) (hG : Fintype.card G=2^n)
    (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) (r : Report)
    (hr : FastEngine.solve n build x y = some r) :
    check n x y r = true ∧
      ∀ k, r.answer = some k → k < r.period ∧ ∀ j : ℕ, x^j=y ↔ j % r.period=k := by
  have hv := FastEngine.sound build hG x y hx hy r hr
  have hs := statement_of_valid hG hx hv
  exact ⟨check_iff.mpr hs,fun _ ha => solution_class hv hs.1 ha⟩

end BinaryCircle.ReportCheck
