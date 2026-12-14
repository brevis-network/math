import BinaryTwo.CurveSearch
import BinaryTwo.Log

/-!
# From the explicit curve search to the two-polynomial decoder

The table builder is indexed by the actual prepared curve. Its output
may be checked without assuming that the construction is correct.
The trace realization statement is needed only for nonfailure.
-/

namespace BinaryTwo.PreparedLog

open BinaryHermite (PointDecoder Square)
open BinaryHecke BinaryHecke.BinaryRoots BinaryKummer BinaryLog

variable {n a s d : ℕ} {k K J G : Type*}
  [Field k] [CharP k 2] [Fintype k] [DecidableEq k]
  [Field K] [CharP K 2] [DecidableEq K] [Algebra k K] [Field J]

abbrev Bundle (k K : Type*) [Field k] [CharP k 2] [Fintype k] [DecidableEq k]
    [Field K] [DecidableEq K] [Algebra k K] (s d : ℕ) :=
  CurveSearch.Prepared k K (s*s) d (Parameters.curveOrder d (s*s))

abbrev Table (n : ℕ) (B : Bundle k K s d) :=
  Model.Point K B.A B.c → ZMod (Square.remaining n (s*s))

theorem large (P : Square n a (s*s) d) : 2 < d := by
  have := P.hn
  rw [P.N_eq]
  omega

/-- Use a prepared curve in a computation with arbitrary output type. -/
def withCurve {T : Type*} (P : Square n a (s*s) d) (enc : k ≃ Fin (s*s))
    (basis : Coordinates K ((s*s).log2*d)) (f : Bundle k K s d → Option T) : Option T :=
  (prepareCurve enc basis (large P)).bind f

theorem withCurve_iff {T : Type*} (P : Square n a (s*s) d) (enc : k ≃ Fin (s*s))
    (basis : Coordinates K ((s*s).log2*d)) (f : Bundle k K s d → Option T) (y : T) :
    withCurve P enc basis f = some y ↔
      ∃ B, prepareCurve enc basis (large P) = some B ∧ f B = some y := by
  unfold withCurve
  cases prepareCurve enc basis (large P) <;> simp

def accepts (P : Square n a (s*s) d) (enc : k ≃ Fin (s*s))
    (ι : J →+* K) (labels : J ≃ Fin ((s*s)^2)) (B : Bundle k K s d)
    (log : Table n B) : Bool :=
  PointDecoder.accepts P B.D (algebraMap k K B.A) (algebraMap k K B.c)
    (Model.mk B.A B.hc) (algebraMap k K) ι enc labels log

/-- The base field serves as its own index set. Only the quadratic
extension still needs a separate labelling. -/
def run (p : Size d s) (P : Square n a (s*s) d)
    (enc : k ≃ Fin (s*s)) (basis : Coordinates K ((s*s).log2*d))
    (ι : J →+* K) (labels : J ≃ Fin ((s*s)^2))
    (build : (B : Bundle k K s d) → Table n B) (x y : K) : Option (Option ℕ) :=
  withCurve P enc basis fun B =>
    BinaryTwo.run p P B.D (algebraMap k K B.A) (algebraMap k K B.c) (Model.mk B.A B.hc)
      (algebraMap k K) ι enc labels (build B) x y

variable [Fintype K] [Field G] [Fintype G]

/-- An arbitrary table cannot produce an incorrect accepted result. -/
theorem run_iff (p : Size d s) (P : Square n a (s*s) d)
    (enc : k ≃ Fin (s*s)) (basis : Coordinates K ((s*s).log2*d))
    (ι : J →+* K) (labels : J ≃ Fin ((s*s)^2))
    (build : (B : Bundle k K s d) → Table n B)
    (hK : Fintype.card K = (s*s)^d) (hG : Fintype.card G=2^n)
    (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) (answer : Option ℕ) :
    run p P enc basis ι labels build (f x) (f y) = some answer ↔
      ∃ B, prepareCurve enc basis (large P) = some B ∧
        accepts P enc ι labels B (build B) = true ∧ Correct x y answer := by
  rw [run,withCurve_iff]
  refine exists_congr fun B => and_congr_right fun _ => ?_
  exact BinaryTwo.run_iff p P B.D B.hA B.hC (algebraMap k K) ι enc labels
    (build B) hK hG f x y hx hy answer

/-- Only the table for the successful branch is required to be correct.
Its common normalization and the ambient logarithm can both be unknown. -/
theorem run_complete [Fintype J] (p : Size d s) (P : Square n a (s*s) d)
    (R : Model.RealizesCyclicTraces k)
    (enc : k ≃ Fin (s*s)) (basis : Coordinates K ((s*s).log2*d))
    (ι : J →+* K) (labels : J ≃ Fin ((s*s)^2))
    (build : (B : Bundle k K s d) → Table n B)
    (ht : ∀ B, prepareCurve enc basis (large P) = some B →
      ∃ W : Projection K ((s*s)^d-1) (Square.remaining n (s*s)),
        Finish.Relative B.D W (build B))
    (hK : Fintype.card K = (s*s)^d) (hG : Fintype.card G=2^n)
    (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ answer, run p P enc basis ι labels build (f x) (f y) = some answer ∧ Correct x y answer := by
  obtain ⟨B,hB⟩ := p.prepare_success (large P) P.N_even R enc basis hK
  obtain ⟨W,hW⟩ := ht B hB
  obtain ⟨u,hu,hc⟩ := BinaryTwo.run_complete p P B.D B.model hK B.hA B.hC
    B.hmk (algebraMap k K) ι enc labels W (build B) hW hG f x y hx hy
  exact ⟨u,(withCurve_iff _ _ _ _ _).mpr ⟨B,hB,hu⟩,hc⟩

end BinaryTwo.PreparedLog
