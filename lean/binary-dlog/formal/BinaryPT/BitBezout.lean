import BinaryPT.BitBezoutState
import BinaryPT.BitDivision
import BinaryPT.BitSigned

/-!
# Verified extended Euclidean division

One bounded loop computes the gcd and both coefficients chosen by
`Nat.xgcdAux`. A division in the loop body produces a quotient shared by
both signed updates together with the new remainder.
-/

namespace BinaryPT.BP

open BitBezout

variable {I : Type} {B X : I → Tree} {x y : I → ℕ}

private theorem bezout_step {u : I → State} (h : BP B X u) :
    BP B X (fun i => step (u i)) := by
  let v := fun i => (u i, (u i).2.1 / (u i).1.1, (u i).2.1 % (u i).1.1)
  have hp : BP B X v := h.pair (h.snd.fst.ndivMod h.fst.fst)
  let Y := fun i => encode (v i)
  have hv : BP B Y v := BP.of_raw (BP.input hp.width)
  have hu : BP B Y u := hv.fst
  have hq : BP B Y (fun i => ((u i).2.1 : ℤ) / (u i).1.1) :=
    hv.snd.fst.icast.congr fun _ => Int.natCast_ediv _ _
  have ha := hu.snd.snd.fst.isub (hq.imul hu.fst.snd.fst)
  have hb := hu.snd.snd.snd.isub (hq.imul hu.fst.snd.snd)
  have hr := hv.snd.snd.pair (ha.pair hb)
  have hz := h.fst.fst.eq (BP.const h.base (0 : ℕ))
  exact hz.ite h ((hr.pair hu.fst).pull (σ := id) hp.raw)

/-- A single verified program computes the complete Bézout triple. -/
theorem bezout (hx : BP B X x) (hy : BP B X y) :
    BP B X (fun i => ((x i).gcd (y i), (x i).gcdA (y i), (x i).gcdB (y i))) := by
  let st := fun i j => trace (x i) (y i) j
  have hn : BP B X (fun i => 2 * (x i).size) :=
    (hx.size.nadd hx.size).congr fun _ => (Nat.two_mul _).symm
  have hs := (Small.const B 2).mul hx.bitSize
  have h0 : BP B X (fun i => st i 0) :=
    (hx.pair (BP.const hx.base ((1, 0) : ℤ × ℤ))).pair
      (hy.pair (BP.const hx.base ((0, 1) : ℤ × ℤ)))
  obtain ⟨k, hk⟩ := ((Small.const B 6).mul (hx.bitSize.add hy.bitSize)).add (Small.const B 29)
  have hf : BP B X (fun i => st i (2 * (x i).size)) := by
    refine hn.loop (A := fun _ _ => State) hs st
      ⟨k, fun i j _ => (trace_width (x i) (y i) j).trans (hk i)⟩ h0 ?_
    intro J Y σ _ j _ _ hu
    exact (bezout_step hu).congr fun _ => (trace_succ _ _ _).symm
  exact hf.snd.congr fun _ => correct _ _

theorem gcd (hx : BP B X x) (hy : BP B X y) :
    BP B X (fun i => (x i).gcd (y i)) :=
  (hx.bezout hy).fst

theorem gcdA (hx : BP B X x) (hy : BP B X y) :
    BP B X (fun i => (x i).gcdA (y i)) :=
  (hx.bezout hy).snd.fst

theorem gcdB (hx : BP B X x) (hy : BP B X y) :
    BP B X (fun i => (x i).gcdB (y i)) :=
  (hx.bezout hy).snd.snd

end BinaryPT.BP
