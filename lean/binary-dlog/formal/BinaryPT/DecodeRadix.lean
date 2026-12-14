import BinaryPT.FoldArithmetic
import BinaryPT.Range
import BinaryTwo.Recover

/-!
# Radix arithmetic for the two interpolation passes

The length of a vector bounds the exponent of each radix power. The
digits themselves may have arbitrarily large values, as may the packed
number. Only their binary representations enter the arithmetic.
-/

namespace BinaryPT.Decode

variable {I : Type} {X : I → Tree} {d q s : I → ℕ}
  {ν μ : ∀ i, Fin (d i) → ℕ}

theorem radix (hd : P X d) (hd' : Small X d) (hq : P X q) (hν : PF X ν) :
    P X (fun i => BinaryLog.Radix.pack (q i) (ν i)) := by
  let term (i : I) (a : Fin (d i)) := q i ^ a.val * ν i a
  have ht : PF X term := by
    intro J Y σ h a ha
    have hv : Small Y (fun j => (a j).val) :=
      (hd'.pull h).mono fun j => (a j).isLt.le
    exact ((hq.pull h).npow ha.finVal hv).nmul (hν h ha)
  exact (hd.ofFn hd' ht).nsum.congr fun i => Fin.sum_ofFn (term i)

/-- The digit-wise centering offset for the second interpolation. -/
theorem movement (hd : P X d) (hd' : Small X d) (hs : P X s)
    (hν : PF X ν) (hμ : PF X μ) :
    P X (fun i => BinaryTwo.movement (s i) (ν i) (μ i)) := by
  unfold BinaryTwo.movement
  apply radix hd hd' (hs.nmul hs)
  intro J Y σ h a ha
  have hs₁ := hs.pull h
  have half := hs₁.ndiv (P.const Y 2)
  have high := ((half.nadd hs₁).nsub ((hν h ha).nmod hs₁)).nmod hs₁
  have low := (half.nadd (hμ h ha)).succ.nmod hs₁
  exact (hs₁.nmul high).nadd low

/-- Read the centered digits obtained by the second interpolation. -/
theorem reassemble {v : ∀ i, (Fin (d i) → ℕ) × (Fin (d i) → ℕ)}
    (hd : P X d) (hd' : Small X d) (hs : P X s)
    (hν : PF X (fun i => (v i).1)) (hμ : PF X (fun i => (v i).2)) :
    P X (fun i => BinaryTwo.reassemble (s i) (v i)) := by
  unfold BinaryTwo.reassemble
  apply radix hd hd' (hs.nmul hs)
  intro J Y σ h a ha
  have hs₁ := hs.pull h
  exact (hs₁.nmul ((hν h ha).nsub (P.const Y 1))).nadd (hs₁.nsub (hμ h ha))

end BinaryPT.Decode
