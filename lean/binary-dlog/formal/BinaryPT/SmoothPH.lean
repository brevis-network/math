import BinaryPT.SmoothPrime

/-!
# Pohlig–Hellman over the recorded factorization

Each prime power can use the full order divided by that power to
obtain its projected inputs. Folding those components from the right
therefore reproduces the recursive solver. Every partial period is
bounded by the order, as is every CRT answer.
-/

namespace BinaryPT

open BinaryHermite (Report)
open BinaryLog.PrimePower (Factors)
open SmoothSplit (factors)

namespace SmoothPH

variable {F : Type} [Field F] [DecidableEq F] {m : ℕ}

private def unitReport : Report := ⟨1, some 0⟩

private def step (M : ℕ) (x y : F) (pe : ℕ × ℕ) (t : Report) : Report :=
  let a := M / pe.1 ^ pe.2
  Report.merge (Report.prime pe.1 pe.2 (x ^ a) (y ^ a)) t

private theorem fold_eq (f : Factors m) (M a : ℕ) (hm : M = a*m) (x y : F) :
    (factors f).foldr (step M x y) unitReport = Report.ph m f (x^a) (y^a) := by
  induction f generalizing a with
  | nil => rfl
  | @cons p e n hp he hc f ih =>
    have hmul : M = (a*p^e)*n := by rw [Nat.mul_assoc,← hm]
    have hd : M / p^e = a*n := by
      rw [hm,Nat.mul_left_comm,Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
    rw [factors,List.foldr_cons,ih _ hmul,Report.ph]
    simp only [step,hd,pow_mul]

private theorem mem {z : ℕ × ℕ} (f : Factors m) (hz : z ∈ factors f) :
    z.1.Prime ∧ z.1 ∣ m ∧ z.2 ≤ m.size := by
  induction f with
  | nil => cases hz
  | @cons p e n hp he hc f ih =>
    have hn : n ∣ p^e*n := dvd_mul_left _ _
    have hpos := Nat.mul_pos (Nat.pow_pos hp.pos : 0 < p^e) f.pos
    rw [factors,List.mem_cons] at hz
    rcases hz with rfl | hz
    · refine ⟨hp,(dvd_pow_self p he.ne').trans (dvd_mul_right _ _),?_⟩
      exact (Nat.lt_size.mpr ((Nat.pow_le_pow_left hp.two_le e).trans
        (Nat.le_of_dvd hpos (dvd_mul_right _ _)))).le
    · obtain ⟨h₁,h₂,h₃⟩ := ih hz
      exact ⟨h₁,h₂.trans hn,h₃.trans (Nat.size_le_size (Nat.le_of_dvd hpos hn))⟩

private def Fits (m : ℕ) (r : Report) : Prop :=
  0 < r.period ∧ r.period ≤ m ∧ ∀ a, r.answer = some a → a < r.period

private theorem fits_merge {u v : ℕ} {r t : Report} (hr : Fits u r) (ht : Fits v t) :
    Fits (u*v) (Report.merge r t) := by
  refine ⟨Nat.mul_pos hr.1 ht.1,Nat.mul_le_mul hr.2.1 ht.2.1,?_⟩
  intro a ha
  simp only [Report.merge] at ha
  split at ha
  next hc =>
    split at ha
    · exact (Option.some.inj ha) ▸ Nat.chineseRemainder_lt_mul hc _ _ hr.1.ne' ht.1.ne'
    · contradiction
  next => contradiction

private theorem fits_prime {p : ℕ} (hp : p.Prime) (e : ℕ) (x y : F) :
    Fits (p^e) (Report.prime p e x y) := by
  have hl : Report.height p e x ≤ e :=
    (BinaryTwo.ReportCost.height_eq p e x).symm.trans_le (BinaryTwo.ReportCost.height_le _ _ _)
  refine ⟨Nat.pow_pos hp.pos,Nat.pow_le_pow_right hp.pos hl,?_⟩
  intro a ha
  simp only [Report.prime] at ha
  split at ha
  · exact (Option.some.inj ha) ▸ BinaryTwo.ReportCost.solve_lt hp _ _ _
  · contradiction

private theorem fold_fits (f : Factors m) (M : ℕ) (x y : F) (j : ℕ) :
    Fits m (((factors f).drop j).foldr (step M x y) unitReport) := by
  induction f generalizing j with
  | nil =>
    simp only [factors,List.drop_nil,List.foldr_nil]
    exact ⟨Nat.one_pos,le_rfl,fun _ ha => (Option.some.inj ha) ▸ Nat.one_pos⟩
  | @cons p e n hp he hc f ih =>
    cases j with
    | zero =>
      rw [List.drop_zero,factors,List.foldr_cons]
      have ht := ih 0
      rw [List.drop_zero] at ht
      exact fits_merge (fits_prime hp _ _ _) ht
    | succ j =>
      rw [factors,List.drop_succ_cons]
      have h := ih j
      exact ⟨h.1,h.2.1.trans (Nat.le_mul_of_pos_left n (Nat.pow_pos hp.pos)),h.2.2⟩

private theorem width {r : Report} (h : Fits m r) : (encode r).width ≤ m.size + m.size + 5 := by
  have hp := Nat.size_le_size h.2.1
  simp only [encode_report,Tree.width]
  cases ha : r.answer with
  | none =>
    rw [width_encode_none]
    omega
  | some a =>
    have hu := Nat.size_le_size ((h.2.2 a ha).le.trans h.2.1)
    rw [width_encode_some,width_encode_nat]
    omega

end SmoothPH

open SmoothPH

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    [∀ i, DecidableEq (K i)] {m B : I → ℕ} {x y : ∀ i, K i}

/-- The list is ordinary binary data. No encoding of a factorization
certificate or of the ambient finite field is needed. -/
theorem PField.phFactors (hK : PField X K) (f : ∀ i, Factors (m i)) (hm : P X m)
    (hf : P X (fun i => factors (f i))) (hs : Small X B)
    (hB : ∀ i p, Nat.Prime p → p ∣ m i → p ≤ B i) (hx : P X x) (hy : P X y) :
    P X (fun i => Report.ph (m i) (f i) (x i) (y i)) := by
  refine (hf.foldr_of_mem (f := fun i => step (m i) (x i) (y i))
    (P.const X unitReport) ?_ ?_).congr ?_
  · intro J Y σ h pe t hz ht hz'
    have hmem := fun j => SmoothPH.mem (f (σ j)) (hz' j)
    have hpr := fun j => (hmem j).1
    have hps : Small Y (fun j => (pe j).1) := (hs.pull h).mono fun j =>
      hB _ _ (hpr j) (hmem j).2.1
    have he : Small Y (fun j => (pe j).2) := (hm.bitSize.pull h).mono fun j =>
      (hmem j).2.2
    have ha := (hm.pull h).ndiv (hz.fst.npow hz.snd he)
    have F := hK.pull h
    exact (F.primeReport hz.fst hps hpr hz.snd he
      (F.pow (hx.pull h) ha) (F.pow (hy.pull h) ha)).reportMerge ht
  · obtain ⟨k,hk⟩ := (hm.bitSize.add hm.bitSize).add (Small.const X 5)
    exact ⟨k,fun i j _ => (width (fold_fits (f i) (m i) (x i) (y i) j)).trans (hk i)⟩
  · intro i
    simpa only [pow_one] using fold_eq (f i) (m i) 1 (one_mul _).symm (x i) (y i)

end BinaryPT
