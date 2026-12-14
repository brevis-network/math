import BinaryPT.Field
import BinaryPT.ListBasic
import BinaryCircle.RabinCost

/-!
# Repeated squaring and Rabin's comparisons

Each loop carries one polynomial residue. The outer loop also carries the
conjunction of the comparisons seen so far. The positive degree hypothesis
is used only for the size bound on the residues.
-/

namespace BinaryPT.RabinLoop

open BinaryCircle.Rabin BinaryTwo BinaryTwo.Synthetic

section Identities

variable {K : Type} [Field K] [DecidableEq K]

private theorem square_add (f : List K) (a b : ℕ) (v : List K) :
    square f (a + b) v = square f b (square f a v) := by
  induction a generalizing v with
  | zero => rw [zero_add, square]
  | succ a ih => rw [Nat.succ_add, square, ih, square]

private theorem visit_succ (m : ℕ) (f : List K) (n : ℕ) (v : List K) :
    visit m f (n + 1) v =
      (visit m f n v && compareX f (square f ((n + 1) * m) v)) := by
  induction n generalizing v with
  | zero => simp [visit]
  | succ n ih =>
    rw [visit, ih (square f m v), ← square_add]
    conv_rhs => rw [visit]
    rw [Nat.succ_mul (n + 1), Nat.add_comm m, Bool.and_assoc]

end Identities

variable {I : Type} {X : I → Tree}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)]
  {m n : I → ℕ} {f v : ∀ i, List (K i)}

/-- Repeated modular squaring, with a uniform bound also for the initial residue. -/
theorem squares (hK : PField X K) (hf : P X f) (hp : ∀ i, 0 < (poly (f i)).natDegree)
    (step : PF X (fun i (w : List (K i)) => Dense.rem (Dense.mul w w) (f i)))
    (hm : P X m) (hs : Small X m) (hv : P X v) :
    P X (fun i => square (f i) (m i) (v i)) := by
  refine hm.loop hs (fun i j => square (f i) j (v i)) ?_ hv ?_
  · obtain ⟨k, hk⟩ := hK.bounded.list (hf.length_small.max hv.length_small)
    refine ⟨k, fun i j _ => hk i ⟨_, ?_⟩⟩
    exact (Cost.squarings_bound (f i) j (v i) (le_max_left _ _) (le_max_right _ _) (hp i)).1
  · intro J Y σ h j _ _ hw
    exact (step h hw).congr fun t => (square_add (f (σ t)) (j t) 1 (v (σ t))).symm

/-- The two loops compute exactly the Boolean function from the dense test.
The value of the accumulated conjunction never affects the residue bound. -/
theorem visits (hK : PField X K) (hf : P X f) (hp : ∀ i, 0 < (poly (f i)).natDegree)
    (step : PF X (fun i (w : List (K i)) => Dense.rem (Dense.mul w w) (f i)))
    (test : PF X (fun i => compareX (f i)))
    (hm : P X m) (hs : Small X m) (hn : P X n) (ht : Small X n) (hv : P X v) :
    P X (fun i => visit (m i) (f i) (n i) (v i)) := by
  let st (i : I) (j : ℕ) :=
    (square (f i) (j * m i) (v i), visit (m i) (f i) j (v i))
  suffices P X (fun i => st i (n i)) from this.snd
  refine hn.loop ht st ?_ ?_ ?_
  · have hb := hK.bounded.list (hf.length_small.max hv.length_small)
    obtain ⟨k, hk⟩ := hb.prod (Bounded.bool X)
    refine ⟨k, fun i j _ => hk i (⟨_, ?_⟩, (st i j).2)⟩
    exact (Cost.squarings_bound (f i) (j * m i) (v i) (le_max_left _ _)
      (le_max_right _ _) (hp i)).1
  · simpa only [st, zero_mul, square, visit] using hv.pair (P.const X true)
  · intro J Y σ h j _ _ hw
    have hnext := squares (hK.pull h) (hf.pull h) (fun t => hp (σ t)) (step.pull h)
      (hm.pull h) (hs.pull h) hw.fst
    refine (hnext.pair (hw.snd.band (test h hnext))).congr ?_
    intro t
    simp only [st, visit_succ, Nat.succ_mul, square_add]

end BinaryPT.RabinLoop
