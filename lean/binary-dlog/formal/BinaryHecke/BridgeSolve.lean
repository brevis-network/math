import BinaryHecke.Bridge
import BinaryHecke.LinearSolve

/-!
# The two matrix eliminations and their use by the binary decoder

Rows and columns can be supplied in any order. The component hypothesis
is a correctness condition, with a separate proof from local arithmetic.
No prime factorization or projected logarithm enters the algorithm.
-/

namespace BinaryHecke.Bridge

open CRT BinaryKummer Parameters

variable {F X Y I E K : Type*} [Fintype F] [Fintype I] [DecidableEq I] [DecidableEq F]
  [AddCommGroup E] [DecidableEq E] [Field K]
  {q N L : ℕ} {D : Elliptic.Data q N E K}

/-- Exactly the linear readout used at the points in the affine line. -/
def pointTable (B : Sparse.System (ZMod L) F X Y I)
    (rows : List (Sparse.Row X Y I)) (cols : List F) (ops : List I)
    (D : Elliptic.Data q N E K) (φ : D.twist → I) : E → ZMod L :=
  let z := B.run rows cols ops
  extract D φ (z.2.1 ∘ Sum.inr)

/-- Correctness of the sparser linear problem at every twist point.
In particular the same multiplicative unit works on the entire line. -/
theorem pointTable_correct [NeZero L]
    (B : Sparse.System (ZMod L) F X Y I) (φ : D.twist → I) (W : Projection K (q^N-1) L)
    (h : ∀ p : L.primeFactors, Component (B.map (red p)) φ (red p ∘ target D W))
    (rows : List (Sparse.Row X Y I)) (cols : List F) (ops : List I)
    (hr : ∀ r, r ∈ rows) (hc : ∀ c, c ∈ cols) (hi : ∀ i, i ∈ ops) :
    Finish.Relative D W (pointTable B rows cols ops D φ) := by
  have hs := B.run_correct (fun p => (h p).input) rows cols ops hr hc hi
  exact readout B φ W h _ hs.eigen hs.generator hs.generates

variable {Base Index G : Type*} [Field Base] [Field Index] [Field G]
  [Fintype Base] [Fintype Index] [DecidableEq Index] [DecidableEq K]
  {n a s C : ℕ}

/-- Compute the local coordinates and complete the smooth part before
calling the binary decoder. -/
noncomputable def solve (P : Good n a s q N C) (D : Elliptic.Data q N E K)
    (T : Finish.Plan a N Base Index E K)
    (B : Sparse.System (ZMod (remaining n q C)) F X Y I) (φ : D.twist → I)
    (rows : List (Sparse.Row X Y I)) (cols : List F) (ops : List I) (x y : K) : Option ℕ :=
  Finish.solve P T (pointTable B rows cols ops D φ) x y

variable [Fintype G] [Fintype K] [CharP K 2] {H : K}
  {T : Finish.Plan a N Base Index E K}

/-- Every valid public model and every choice of enumerations give the
least nonnegative logarithm or a correct nonmembership answer. -/
theorem solve_correct (P : Good n a s q N C)
    (hT : Finish.Valid s D H T)
    (B : Sparse.System (ZMod (remaining n q C)) F X Y I) (φ : D.twist → I)
    (W : Projection K (q^N-1) (remaining n q C))
    (h : ∀ p : (remaining n q C).primeFactors,
      Component (B.map (red p)) φ (red p ∘ target D W))
    (rows : List (Sparse.Row X Y I)) (cols : List F) (ops : List I)
    (hr : ∀ r, r ∈ rows) (hc : ∀ c, c ∈ cols) (hi : ∀ i, i ∈ ops)
    (hG : Fintype.card G = 2^n) (ι : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    BinaryLog.Correct x y (solve P D T B φ rows cols ops (ι x) (ι y)) := by
  have : NeZero (remaining n q C) := ⟨P.remaining_pos.ne'⟩
  exact Finish.solve_correct P hT W _ (pointTable_correct B φ W h rows cols ops hr hc hi)
    hG ι x y hx hy

end BinaryHecke.Bridge
