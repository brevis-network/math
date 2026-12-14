import BinaryPT.Dense
import BinaryPT.RabinLoop

/-!
# Uniform computation of the dense irreducibility test

The degree comes from the coefficient list itself. In particular a zero
polynomial is rejected before any iterated squaring modulo zero.
-/

namespace BinaryPT

open BinaryCircle BinaryTwo BinaryTwo.Synthetic

variable {I : Type} {X : I → Tree}

namespace PField

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)]
  {m : I → ℕ} {f v : ∀ i, List (K i)}

theorem rabinCompare (hK : PField X K) (hf : P X f) (hv : P X v) :
    P X (fun i => Rabin.compareX (f i) (v i)) := by
  have hx := hK.denseMon (P.const X 1) (Small.const X 1) (hK.neg hK.one)
  exact (hK.denseTop (hK.denseGcd hf (hK.denseAdd hv hx))).fst.eq (P.const X 0)

theorem rabinCheck (hK : PField X K) (hm : P X m) (hs : Small X m) (hf : P X f) :
    P X (fun i => Rabin.check (m i) (f i)) := by
  have hd := (hK.denseTop hf).fst
  apply ((P.const X 0).nlt hd).boolCases
  · intro J Y σ h hpos
    have hp (t : J) : 0 < (poly (f (σ t))).natDegree := by
      simpa only [Dense.top_spec] using of_decide_eq_true (hpos t)
    have hv := hK.zero.cons hK.one.singleton
    have hn := hd.ndiv (P.const X 2)
    have ht := (hK.smallDenseTop hf).div (fun _ => 2)
    refine (RabinLoop.visits (hK.pull h) (hf.pull h) hp ?_ ?_
      (hm.pull h) (hs.pull h) (hn.pull h) (ht.pull h) (hv.pull h)).congr ?_
    · intro L Z τ g w hw
      have hF := hK.pull (h.trans g)
      exact hF.denseRem (hF.denseMul hw hw) (hf.pull (h.trans g))
    · intro L Z τ g w hw
      exact (hK.pull (h.trans g)).rabinCompare (hf.pull (h.trans g)) hw
    · intro t
      simp only [Rabin.check, hpos t, Bool.true_and]
  · intro J Y σ _ hz
    exact (P.const Y false).congr fun t => by simp only [Rabin.check, hz t, Bool.false_and]

end PField

theorem P.binaryRabin {f : I → List (ZMod 2)} (hf : P X f) :
    P X (fun i => Rabin.check 1 (f i)) :=
  (PField.zmodTwo X).rabinCheck (P.const X 1) (Small.const X 1) hf

end BinaryPT
