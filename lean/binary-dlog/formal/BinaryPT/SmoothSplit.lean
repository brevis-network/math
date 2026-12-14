import BinaryPT.ListMap
import BinaryPT.Parameters
import BinaryTwo.TrialSplit

/-!
# The small prime powers and the two complementary orders

We run the trial-division scan from left to right. Each division is
itself a bounded loop, with at most one iteration per input bit.
The list on the loop state records just the prime and its exponent,
in reverse discovery order. The proof identifies it with the exact
factorization found by the scan.
-/

namespace BinaryPT

open BinaryHermite (Square)
open BinaryLog.PrimePower (Factors)

variable {I : Type} {X : I → Tree}

theorem P.ndvd {a b : I → ℕ} (ha : P X a) (hb : P X b) :
    P X (fun i => decide (a i ∣ b i)) :=
  ((hb.nmod ha).eq (P.const X 0)).congr fun _ => by simp [Nat.dvd_iff_mod_eq_zero]

namespace SmoothSplit

open BinaryTwo.TrialSplit (divide scan split split_eq Clean)

def factors : {m : ℕ} → Factors m → List (ℕ × ℕ)
  | _, .nil => []
  | _, .cons (p := p) (e := e) _ _ _ f => (p,e) :: factors f

private def advance (p : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if p ∣ s.2 then (s.1+1,s.2/p) else s

private theorem divide_next (p n m : ℕ) :
    divide p (n+1) m = advance p (divide p n m) := by
  induction n generalizing m with
  | zero => simp [advance, divide]
  | succ n ih =>
    by_cases h : p ∣ m
    · rw [divide, if_pos h, ih]
      conv => rhs; rw [divide, if_pos h]
      simp only [advance]
      split <;> rfl
    · simp [divide,h,advance]

private theorem divide_le (p n m : ℕ) :
    (divide p n m).1 ≤ n ∧ (divide p n m).2 ≤ m := by
  induction n generalizing m with
  | zero => simp [divide]
  | succ n ih =>
    rw [divide]
    split
    · exact ⟨Nat.succ_le_succ (ih _).1,(ih _).2.trans (Nat.div_le_self _ _)⟩
    · exact ⟨Nat.zero_le _,le_rfl⟩

variable {p n m B : I → ℕ}

theorem divideP (hp : P X p) (hn : P X n) (hs : Small X n) (hm : P X m) :
    P X (fun i => divide (p i) (n i) (m i)) := by
  refine hn.loop (A := fun _ _ => ℕ × ℕ) hs
    (fun i j => divide (p i) j (m i)) ?_ ((P.const X 0).pair hm) ?_
  · obtain ⟨k,hk⟩ := (hn.width.add hm.width).succ
    refine ⟨k,fun i j hj => le_trans ?_ (hk i)⟩
    obtain ⟨he,ht⟩ := divide_le (p i) j (m i)
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ (Nat.size_le_size (he.trans hj)))
      (Nat.succ_le_succ (Nat.size_le_size ht)))
  · intro J Y σ h j _ _ hu
    have ht := hp.pull h
    exact ((ht.ndvd hu.snd).ite (hu.fst.succ.pair (hu.snd.ndiv ht)) hu).congr fun _ =>
      (divide_next _ _ _).symm

private abbrev State := ℕ × List (ℕ × ℕ)

private def step (n p : ℕ) (s : State) : State :=
  if p ∣ s.1 then
    let z := divide p n (s.1/p)
    (z.2,(p,z.1+1) :: s.2)
  else s

private def sweep (n p : ℕ) (s : State) : ℕ → State
  | 0 => s
  | j+1 => step n (p+j) (sweep n p s j)

private theorem sweep_first (n p : ℕ) (s : State) (r : ℕ) :
    sweep n p s (r+1) = sweep n (p+1) (step n p s) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [sweep, ih]
    conv => rhs; rw [sweep]
    rw [show p+(r+1) = p+1+r by omega]

private theorem sweep_scan {n B r m : ℕ} (hr : r < B) (hm : 0 < m) (hw : m < 2^n)
    (hc : Clean (B-r) m) (v : List (ℕ × ℕ)) :
    let t := scan n B r m hr hm hw hc
    sweep n (B-r+1) (m,v) r = (t.L,(factors t.factors).reverse ++ v) := by
  induction r generalizing m v with
  | zero => rfl
  | succ r ih =>
    dsimp only
    rw [sweep_first, show B-(r+1)+1 = B-r by omega, scan]
    dsimp only [step]
    by_cases hd : B-r ∣ m
    · rw [if_pos hd, dif_pos hd]
      generalize_proofs k₁ k₂ k₃ k₄ k₅ h₁ h₂ h₃ h₄
      rw [ih h₁ h₂ h₃ h₄]
      change _ = (_,(((_,_) :: _).reverse ++ v))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl
    · rw [if_neg hd, dif_neg hd]
      exact ih _ _ _ _ _

private theorem step_width (n p : ℕ) (s : State) :
    (encode (step n p s)).width ≤ (encode s).width + (p+n+5) := by
  unfold step
  split
  · obtain ⟨he,ht⟩ := divide_le p n (s.1/p)
    have hm := Nat.size_le_size (ht.trans (Nat.div_le_self _ _))
    have hp : p.size ≤ p := Nat.size_le.mpr Nat.lt_two_pow_self
    have hz : ((divide p n (s.1/p)).1+1).size ≤ (divide p n (s.1/p)).1+1 :=
      Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [width_encode_prod,width_encode_cons,width_encode_nat]
    omega
  · exact Nat.le_add_right _ _

private theorem sweep_width (n p : ℕ) (s : State) (r j : ℕ) (hj : j ≤ r) :
    (encode (sweep n p s j)).width ≤ (encode s).width + j * (p+r+n+5) := by
  induction j with
  | zero => simp [sweep]
  | succ j ih =>
    rw [sweep,Nat.succ_mul,← Nat.add_assoc]
    exact (step_width _ _ _).trans (Nat.add_le_add (ih (by omega)) (by omega))

private theorem sweepP {v : I → State} {r : I → ℕ} (hn : P X n) (hs : Small X n)
    (hp : P X p) (hps : Small X p) (hv : P X v) (hr : P X r) (hrs : Small X r) :
    P X (fun i => sweep (n i) (p i) (v i) (r i)) := by
  refine hr.loop (A := fun _ _ => State) hrs (fun i => sweep (n i) (p i) (v i)) ?_ hv ?_
  · obtain ⟨k,hk⟩ := hv.width.add (hrs.mul (((hps.add hrs).add hs).add (Small.const X 5)))
    refine ⟨k,fun i j hj => (sweep_width _ _ _ _ _ hj).trans (le_trans ?_ (hk i))⟩
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
  · intro J Y σ h j _ hj hu
    have ht := (hp.pull h).nadd hj
    have hz := divideP ht (hn.pull h) (hs.pull h) (hu.fst.ndiv ht)
    exact (ht.ndvd hu.fst).ite (hz.snd.pair ((ht.pair hz.fst.succ).cons hu.snd)) hu

theorem runP (hn : P X n) (hs : Small X n) (hb : P X B) (hbs : Small X B)
    (hm : P X m) (hB : ∀ i, 0 < B i) (hM : ∀ i, 0 < m i) (hw : ∀ i, m i < 2^n i) :
    P X (fun i =>
      let z := BinaryTwo.TrialSplit.run (n i) (B i) (m i) (hB i) (hM i) (hw i)
      (z.L,factors z.factors)) := by
  have ht := sweepP hn hs (hb.nsub hb.pred).succ
    (hbs.sub (fun i => (B i).pred)).succ (hm.pair (P.const X ([] : List (ℕ × ℕ))))
    hb.pred hbs.pred
  have he : P X (fun i =>
      let z := BinaryTwo.TrialSplit.run (n i) (B i) (m i) (hB i) (hM i) (hw i)
      (z.L,(factors z.factors).reverse)) := by
    apply ht.congr
    intro i
    have h := hB i
    have hc : Clean (B i - (B i - 1)) (m i) := by
      intro p hp _
      have := hp.one_lt
      omega
    simpa only [List.append_nil,Nat.pred_eq_sub_one,BinaryTwo.TrialSplit.run] using
      sweep_scan (by omega : B i-1 < B i) (hM i) (hw i) hc []
  exact (he.fst.pair he.snd.reverse).congr fun _ => by simp only [List.reverse_reverse]

variable {a q d : I → ℕ}

theorem splitP (sq : ∀ i, Square (n i) (a i) (q i) (d i))
    (hn : P X n) (hs : Small X n) (hq : P X q) (hqs : Small X q) :
    P X (fun i => ((split (sq i)).L,factors (split (sq i)).factors)) :=
  runP hn hs ((P.const X 2).nmul hq) ((Small.const X 2).mul hqs)
    (((P.const X 2).npow hn hs).nsub (P.const X 1))
    (fun i => Nat.mul_pos (by decide) (sq i).q_pos) (fun i => (sq i).M_pos)
    (fun _ => BinaryHecke.Parameters.Good.M_lt _)

theorem remaining (sq : ∀ i, Square (n i) (a i) (q i) (d i))
    (hn : P X n) (hs : Small X n) (hq : P X q) (hqs : Small X q) :
    P X (fun i => Square.remaining (n i) (q i)) :=
  (splitP sq hn hs hq hqs).fst.congr fun i => (split_eq (sq i)).2

theorem smooth (sq : ∀ i, Square (n i) (a i) (q i) (d i))
    (hn : P X n) (hs : Small X n) (hq : P X q) (hqs : Small X q) :
    P X (fun i => Square.smooth (n i) (q i)) :=
  (((P.const X 2).npow hn hs).nsub (P.const X 1)).ndiv (remaining sq hn hs hq hqs)

end SmoothSplit

namespace Params

open BinaryTwo.Parameters (q square)

variable {n : I → ℕ} (p : Params X n)
include p

theorem remaining : P X (fun i => Square.remaining (n i) (q (2*n i))) :=
  SmoothSplit.remaining (fun i => square (by have := p.four i; omega : 2 ≤ n i))
    p.degree p.small p.cardinal p.qsmall

theorem smooth : P X (fun i => Square.smooth (n i) (q (2*n i))) :=
  p.input_order.ndiv p.remaining

end Params
end BinaryPT
