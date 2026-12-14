import BinaryPT.FinishPoints
import BinaryPT.FinishRatio
import BinaryPT.Decode
import BinaryPT.Smooth

/-!
# Composing the two decodings and the two factors of the order

The matrix supplies a queryable scalar function on the ambient field.
The finite list of relative labels is shared by the two instances of
the decoder. The retained component uses the full binary order quotient,
and the smooth component uses the complementary projection.
-/

namespace BinaryPT.Finish

open BinaryHermite BinaryHecke BinarySecant BinaryLog
open BinaryHermite.Square (remaining)
open BinaryTwo.Parameters (s q)
open BinarySecant.RatioReport (decoder lookup)

variable {I : Type} {X : I → Tree} {n a : I → ℕ}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, Pack (K i)]
  {x y α δ A c : ∀ i, K i} {zs : ∀ i, List (K i)}
  {table : ∀ i, List (K i × ZMod (remaining (n i) (q (2*n i))))}

/-- Compute one retained logarithm on the original positions. The
rescaling is applied only to the argument of the powered sample query. -/
private theorem retained (p : Params X n)
    (sq : ∀ i, Square (n i) (a i) (q (2*n i)) (2*n i))
    (hK : PField X K) (hα : P X α) (hzs : P X zs) (hδ : P X δ)
    (ht : P X table) (hx : P X x) :
    P X (fun i => (sq i).retainedLog ((table i).map Prod.fst).toFinset
      (decoder (δ i) (BinaryTwo.Fast.direct (2*n i) (s (2*n i)) (zs i) (α i)⁻¹))
      (Normalize.large _ id (lookup (table i))) (x i)) := by
  unfold Square.retainedLog Normalize.relativeLog RatioReport.decoder
  refine P.ndiv ?_ (p.ambient_order.ndiv p.remaining)
  apply (hK.pow hx p.smooth).withValue
  intro Y hY hbase
  have pp := p.pull hY
  have hF := hK.pull hY
  refine Decode.direct hF pp.d pp.dsmall pp.radix pp.ssmall (hzs.pull hY)
    (hF.inv (hα.pull hY)) ?_
  intro J Z σ hs z hz
  exact powered hF (ht.pull hY) hbase hs ((hF.pull hs).mul hz (hδ.pull (hY.trans hs)))

variable {F E : I → Type} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)]
  [∀ i, Pack (F i)] [∀ i, AddCommGroup (E i)]
  {log : ∀ i, K i → ZMod (remaining (n i) (q (2*n i)))}

/-- The projection and geometric correctness proof give acceptance.
The program computes the precise option returned by the public routine. -/
theorem report (p : Params X n)
    (sq : ∀ i, Square (n i) (a i) (q (2*n i)) (2*n i))
    (sz : ∀ i, BinaryTwo.Size (2*n i) (s (2*n i)))
    (D : ∀ i, Elliptic.Data (q (2*n i)) (2*n i) (E i) (K i))
    (e : ∀ i, F i →+* K i) (idx : ∀ i, F i ≃ Fin (q (2*n i)))
    (hK : PField X K) (hα : P X (fun i => (D i).alpha))
    (hA : P X A) (hc : P X c) (he : PF X (fun i u => e i u))
    (hidx : P X (fun i => Search.elements (idx i))) (hlog : PF X log)
    (hx : P X x) (hy : P X y)
    (hxM : ∀ i, x i ^ (2^n i-1) = 1) (hyM : ∀ i, y i ^ (2^n i-1) = 1)
    (hok : ∀ i, (RatioReport.report (sz i) (sq i) (D i) (A i) (c i)
      (e i) (idx i) (log i) (x i) (y i)).1.isSome = true) :
    P X (fun i => (RatioReport.report (sz i) (sq i) (D i) (A i) (c i)
      (e i) (idx i) (log i) (x i) (y i)).1) := by
  have : ∀ i, NeZero (remaining (n i) (q (2*n i))) :=
    fun i => ⟨(sq i).remaining_pos.ne'⟩
  have hzs := points e idx hK p.cardinal hA hc @he hidx
  have hsmall := hK.ph sq p.degree p.small p.cardinal p.qsmall hx hy hxM hyM
  -- Keep the original positions and their scale available to both decodings.
  apply (hα.pair hzs).withValue
  intro Y hY hydata
  have hF := hK.pull hY
  apply (anchorScale hF hydata.fst hydata.snd).withValue
  intro Z hZ hzδ
  have h := hY.trans hZ
  have ht := rows (hK.pull h) (p.remaining.pull h) hzδ (hydata.snd.pull hZ) (hlog.pull h)
  apply ht.withValue
  intro W hW htable
  have htow := h.trans hW
  have hdata := hydata.pull (hZ.trans hW)
  have read {u : ∀ i, K i} (hu : P X u) :=
    retained (p.pull htow) sq (hK.pull htow) hdata.fst hdata.snd
      (hzδ.pull hW) htable (hu.pull htow)
  -- The linear congruence uses both logarithms, and CRT reads both
  -- fields of each report. Evaluate the expensive inputs once.
  apply ((read hx).pair (read hy)).withValue
  intro V hV hlogs
  have hv := htow.trans hV
  have hbig := (p.remaining.pull hv).fromLogs hlogs.fst hlogs.snd
  apply ((hsmall.pull hv).pair hbig).withValue
  intro T _ hr
  refine (hr.fst.reportMerge hr.snd).some.congr ?_
  intro i
  exact checked_eq (sq i) _ _ _ _ _ _ (hok i)

end BinaryPT.Finish
