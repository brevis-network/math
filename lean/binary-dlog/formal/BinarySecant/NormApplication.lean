import BinarySecant.NormPencil
import BinarySecant.Rows

/-!
# Comparing all scalar projections in one pencil

The input hypotheses concern the points, multiplicities and shapes
of the columns, and their finite weighted intersections. The proof
constructs the square-modulus character and its common vector before
considering any solution of the single-chart equations.
-/

namespace BinarySecant.Norm

open BinaryCircle BinaryHecke BinaryHermite BinaryHermite.Square
open _root_.Matrix

variable {T Γ X I : Type*} [AddCommGroup T] [AddCommGroup Γ] [Fintype T]
  [Fintype Γ] [Fintype X] [Fintype I] [DecidableEq I]
  {n a q d : ℕ} {D : Data T Γ X I (ZMod (remaining n q))}
  [Fintype (Trace D)] {u : (ZMod (remaining n q))ˣ}

local notation "Z" => ZMod ((remaining n q)^2)

/-- The weighted mixed products suffice for every nonzero doubled index.
The unused scalar positions are not included in this conclusion. -/
theorem controls (s : Square n a q d) (hL : 1 < remaining n q)
    (P : Pencil D) (H : D.Valid q u)
    (hT : Fintype.card T ≤ 2*q) (hG : Nat.card D.tr.ker ≤ 2*q)
    (onto : Function.Surjective D.tr) (card : Fintype.card I = q+1)
    (h : Zˣ) (hh : h.val = (q:Z)+1)
    (M : Active T → Matrix (I × I) X Z)
    (rows : ∀ r, Rows.GeometryRows P r (special P) h (M r))
    (columns : ∀ r x, (∃ π, ∀ a, M r a x = plot Z π a) ∨
      ∃ i j, ∀ a, M r a x = edge h i j a)
    (swap : ∀ r t, r ≠ t → r ≠ -t → ∀ x y,
      Gram.entry (weight h (special P)) (M r) (M t) x y =
      Gram.entry (weight h (special P)) (M t) (M r) x y) :
    ∀ v p w z, Single D v p → Single D w z →
      OddPairing.Cross (v ∘ index) (w ∘ index) := by
  let _ : NeZero (remaining n q) := ⟨s.remaining_pos.ne'⟩
  obtain ⟨C⟩ := lifted s P H hT hG
  obtain ⟨norm,zero⟩ := exact_pencil s P C h hh card onto hG
  have hc : (Fintype.card I : Z) = h.val := by rw [hh,card,Nat.cast_add,Nat.cast_one]
  have ortho (r) := orthogonal h (special P) (push P C.χ) (M r) zero hc (columns r)
  have eqn {v p} (sol : Single D v p) (r : Active T) :
      (M r).map (reduce (remaining n q)) *ᵥ p =
        (v ∘ index) r • (reduce (remaining n q) ∘ height h (special P) (push P C.χ)) :=
    Rows.eqn_canonical sol P H (reduce (remaining n q)) C.χ C.red r h (M r) hh (rows r)
  intro v p w z hv hw
  exact Gram.compare hL norm ortho swap
    (fun r => by simp only [Function.comp_apply,index_neg,hv.even])
    (fun r => by simp only [Function.comp_apply,index_neg,hw.even])
    (eqn hv) (eqn hw)

end BinarySecant.Norm
