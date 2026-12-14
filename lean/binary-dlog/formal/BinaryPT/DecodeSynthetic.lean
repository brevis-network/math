import BinaryPT.Field
import BinaryPT.Fold
import BinaryPT.Range
import BinaryTwo.Synthetic

/-!
# Reading multiplicities in polynomial time

Synthetic division scans a coefficient list from the right. Repeated
division stops changing the state at the first nonzero remainder, so a
loop of the specified length suffices even for the zero polynomial.
-/

namespace BinaryPT.Decode

open BinaryTwo

section Identity

variable {F : Type} [Field F]

private def push (ξ c : F) (z : F × List F) : F × List F :=
  (c + ξ * z.1, z.1 :: z.2)

private theorem fold_divide (ξ : F) (cs : List F) :
    cs.foldr (push ξ) (0, []) = Synthetic.divide ξ cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.foldr_cons, ih]; rfl

variable [DecidableEq F]

private def step (ξ : F) (p : ℕ × List F) : ℕ × List F :=
  let z := Synthetic.divide ξ p.2
  if z.1 = 0 then (p.1 + 1, z.2) else p

private theorem step_length (ξ : F) (p : ℕ × List F) :
    (step ξ p).2.length = p.2.length := by
  dsimp only [step]
  split
  · exact Synthetic.length_divide _ _
  · rfl

private theorem iterate_bound (ξ : F) (cs : List F) (j : ℕ) :
    ((step ξ)^[j] (0, cs)).1 ≤ j ∧ ((step ξ)^[j] (0, cs)).2.length = cs.length := by
  induction j with
  | zero => exact ⟨le_rfl, rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_, (step_length _ _).trans ih.2⟩
    unfold step
    dsimp only
    split
    · exact Nat.succ_le_succ ih.1
    · exact Nat.le_succ_of_le ih.1

private theorem iterate_count (ξ : F) (n a : ℕ) (cs : List F) :
    ((step ξ)^[n] (a, cs)).1 = a + Synthetic.count ξ n cs := by
  induction n generalizing a cs with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Synthetic.count]
    by_cases hz : (Synthetic.divide ξ cs).1 = 0
    · have hs : step ξ (a, cs) = (a + 1, (Synthetic.divide ξ cs).2) := if_pos hz
      rw [hs, ih, if_pos hz, Nat.add_assoc]
    · have hs : step ξ (a, cs) = (a, cs) := if_neg hz
      rw [hs, Function.iterate_fixed hs, if_neg hz, Nat.add_zero]

end Identity

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {ξ : ∀ i, K i} {cs : ∀ i, List (K i)} {n : I → ℕ}

/-- A right fold with a quotient no longer than its input suffix. -/
theorem divide (hK : PField X K) (hξ : P X ξ) (hcs : P X cs) :
    P X (fun i => Synthetic.divide (ξ i) (cs i)) := by
  refine (hcs.foldr (f := fun i => push (ξ i)) (hK.zero.pair P.nil) ?_ ?_).congr
    fun i => fold_divide _ _
  · intro J Y σ h c z hc hz
    have k := hK.pull h
    exact (k.add hc (k.mul (hξ.pull h) hz.fst)).pair (hz.fst.cons hz.snd)
  · obtain ⟨k, hk⟩ := hK.bounded.prod (hK.bounded.list hcs.length_small)
    refine ⟨k, fun i j _ => ?_⟩
    rw [fold_divide]
    let z := Synthetic.divide (ξ i) ((cs i).drop j)
    have hl : z.2.length ≤ (cs i).length := by
      rw [show z.2.length = _ from Synthetic.length_divide _ _, List.length_drop]
      exact Nat.sub_le _ _
    exact hk i (z.1, ⟨z.2, hl⟩)

variable [∀ i, DecidableEq (K i)]

/-- Count zero remainders up to any polynomial numerical cap. -/
theorem count (hK : PField X K) (hξ : P X ξ) (hn : P X n) (hn' : Small X n)
    (hcs : P X cs) : P X (fun i => Synthetic.count (ξ i) (n i) (cs i)) := by
  let st (i : I) (j : ℕ) := (step (ξ i))^[j] (0, cs i)
  refine (hn.loop hn' st ?_ ((P.const X (0 : ℕ)).pair hcs) ?_).fst.congr ?_
  · obtain ⟨k, hk⟩ := (Bounded.fin hn.succ).prod (hK.bounded.list hcs.length_small)
    refine ⟨k, fun i j hj => ?_⟩
    obtain ⟨hb, hl⟩ := iterate_bound (ξ i) (cs i) j
    exact hk i (⟨(st i j).1, Nat.lt_succ_of_le (hb.trans hj)⟩, ⟨(st i j).2, hl.le⟩)
  · intro J Y σ h j _ _ hp
    have k := hK.pull h
    have hz := divide k (hξ.pull h) hp.snd
    refine ((k.isZero hz.fst).ite (hp.fst.succ.pair hz.snd) hp).congr ?_
    intro t
    unfold st
    rw [Function.iterate_succ_apply']
    rfl
  · intro i
    exact (iterate_count (ξ i) (n i) 0 (cs i)).trans (Nat.zero_add _)

/-- A coefficient query program suffices to materialize the input vector. -/
theorem read {v : ∀ i, Fin (n i + 1) → K i} (hK : PField X K) (hn : P X n)
    (hn' : Small X n) (hv : PF X v) (hξ : P X ξ) :
    P X (fun i => Synthetic.read (v i) (ξ i)) :=
  count hK hξ hn hn' (hn.succ.ofFn hn'.succ hv)

end BinaryPT.Decode
