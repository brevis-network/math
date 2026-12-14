import BinaryPT.Field
import BinaryPT.FitLookup
import BinaryPT.ListMap
import BinaryPT.WithValue
import BinarySecant.RatioReport

/-!
# Computation of relative labels and powered samples

The anchor is the first point in the public order. Its label is subtracted
in the residue ring. Each decoder query is answered by consulting the
resulting list of pairs and using binary exponentiation. In particular,
the function on the ambient field is never materialized.
-/

namespace BinaryPT.Finish

open BinaryHermite BinarySecant
open BinaryHermite.Square (remaining)
open BinarySecant.RatioReport (scale entries lookup checked)

section Query

variable {I : Type} {X : I → Tree} {L : I → ℕ}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {α δ x : ∀ i, K i} {zs : ∀ i, List (K i)}
  {log : ∀ i, K i → ZMod (L i)}

theorem anchorScale (hK : PField X K) (hα : P X α) (hzs : P X zs) :
    P X (fun i => scale (α i) (zs i)) :=
  hK.inv (hK.add hα (hzs.head?.getD hK.zero))

theorem rows [∀ i, NeZero (L i)] (hK : PField X K) (hL : P X L)
    (hδ : P X δ) (hzs : P X zs) (hlog : PF X log) :
    P X (fun i => entries (δ i) (zs i) (log i)) := by
  have hb := hlog.apply (hzs.head?.getD hK.zero)
  unfold RatioReport.entries
  apply hb.withValue
  intro Z hZ hbZ
  apply (hzs.pull hZ).map
  intro J Y σ hs z _ hz
  have h := hZ.trans hs
  have : ∀ j, NeZero (L (σ j)) := fun _ => inferInstance
  exact ((hK.pull h).mul hz (hδ.pull h)).pair
    ((hL.pull h).zsub (hlog h hz) (hbZ.pull hs))

variable [∀ i, DecidableEq (K i)]
  {table : ∀ i, List (K i × ZMod (L i))}

private theorem input_eq {M : Type} [Field M] [DecidableEq M] {m : ℕ}
    (t : List (M × ZMod m)) (x z : M) :
    (t.lookup z).elim 0 (fun v => x ^ v.val) =
      Normalize.input (t.map Prod.fst).toFinset
        (Normalize.large _ id (lookup t)) x z := by
  have h : z ∈ (t.map Prod.fst).toFinset ↔ (t.lookup z).isSome = true := by
    simp only [List.mem_toFinset, List.mem_map, List.lookup_isSome_iff, beq_iff_eq]
    exact exists_congr fun _ => and_congr_right' eq_comm
  simp only [Normalize.input, Normalize.large, id_eq, RatioReport.lookup, dite_eq_ite, h]
  cases t.lookup z <;> rfl

/-- One search supplies both the membership test and the exponent.
A missing entry gives zero, exactly as in the public total function. -/
theorem powered (hK : PField X K) (ht : P X table) (hx : P X x) :
    PF X (fun i => Normalize.input ((table i).map Prod.fst).toFinset
      (Normalize.large _ id (lookup (table i))) (x i)) := by
  intro J Y σ hs z hz
  have := (hK.pull hs).faithful
  apply ((ht.pull hs).lookup hz).withValue
  intro Z hZ hu
  have h := hs.trans hZ
  refine (hu.optionElim (hK.zero.pull h) (f := fun j v => x (σ j) ^ v.val) ?_).congr
    (fun _ => input_eq _ _ _)
  intro J' Y' τ h' v hv
  exact (hK.pull (h.trans h')).pow (hx.pull (h.trans h')) hv.zval

end Query

/-- Once acceptance is proved, the result is the ordinary pair report.
No runtime verification or encoding of a finite set is required. -/
theorem checked_eq {K : Type} [Field K] [DecidableEq K] {n a q d : ℕ}
    (sq : Square n a q d) (α : K) (recover : (K → K) → ℕ) (zs : List K)
    (log : K → ZMod (remaining n q)) (x y : K)
    (hok : (checked sq zs.toFinset α recover zs log x y).1.isSome = true) :
    some (sq.pairReport zs.toFinset recover (Normalize.large _ id log) x y) =
      (checked sq zs.toFinset α recover zs log x y).1 := by
  dsimp only [RatioReport.checked] at hok ⊢
  split
  · rw [BinaryTwo.ReportCost.pair_eq sq zs.toFinset zs (fun _ => List.mem_toFinset.mp)]
  next hv => simp [hv] at hok

end BinaryPT.Finish
