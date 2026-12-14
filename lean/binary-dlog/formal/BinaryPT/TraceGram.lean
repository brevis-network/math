import BinaryPT.Field
import BinaryPT.Container
import BinaryPT.Loop
import BinaryHecke.TraceCoordinates

/-!
# Binary traces and their Gram matrix

The trace loop carries a partial sum and the next power of the argument.
Both entries have the field's uniform width bound throughout the loop.
-/

namespace BinaryPT

open BinaryHecke

variable {I : Type} {X : I → Tree}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)] {m : I → ℕ}

/-- Evaluate the binary trace polynomial by successive squaring. -/
theorem PField.binaryTrace (hK : PField X K) (hm : P X m) (hs : Small X m)
    {x : ∀ i, K i} (hx : P X x) :
    P X (fun i => Orbit.tr (m i) (x i)) := by
  let st (i : I) (j : ℕ) := (Orbit.tr j (x i), (x i) ^ (2 ^ j : ℕ))
  refine (hm.loop hs st ?_ ?_ ?_).fst
  · obtain ⟨k, hk⟩ := hK.bounded.prod hK.bounded
    exact ⟨k, fun i j _ => hk i (st i j)⟩
  · exact (hK.zero.pair hx).congr fun i => by simp [st, Orbit.tr]
  · intro J Y σ h j _ _ hst
    have hF := hK.pull h
    refine ((hF.add hst.fst hst.snd).pair (hF.mul hst.snd hst.snd)).congr ?_
    intro t
    simp only [st, Orbit.tr, Finset.sum_range_succ, pow_succ (2 : ℕ), pow_mul, sq]

/-- Uniform access to a trace pairing on a queryable list of vectors. -/
theorem PField.traceGram (hK : PField X K) (hm : P X m) (hs : Small X m)
    {b : ∀ i, Fin (m i) → K i} (hb : PF X b) :
    PF₂ X (fun i u v => BinaryRoots.gram (b i) u v) := by
  intro J Y σ h u v hu hv
  have hF := hK.pull h
  exact hF.binaryTrace (hm.pull h) (hs.pull h) (hF.mul (hb h hv) (hb h hu))

end BinaryPT
