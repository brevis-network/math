import DLog.ExactBall
import DLog.SplitGeometry

/-!
# From integer lists to the two indices in the partial Poisson sum

The first block is the dual of the prefix, with two reversals cancelling.
The remaining block is the suffix, visited in reverse triangular order.
-/

namespace DLog.RationalSum

open DLog.Triangular DLog.SplitGeometry
open DLog.ExactBall (coordinates)
open DLog.Enumeration (Coeff)

variable {k l : ℕ}

/-- Decode the suffix and the dual prefix from a list in traversal order.
The default for a missing entry is never used on full assignments. -/
def unpack (k l : ℕ) (xs : List ℤ) : Z l × Z k :=
  (fun i => xs[k + i.rev.val]?.getD 0, fun i => xs[i.val]?.getD 0)

theorem coordinates_cast {s t : List ℝ} (h : s = t) (p : Coeff s) :
    coordinates s p = coordinates t (castCoeff h p) := by
  subst t
  rfl

private theorem lengths_cons (R : Mat (k + 1)) (s : List ℝ) :
    (lengths R).reverse ++ s =
      R (Fin.last k) (Fin.last k) :: ((lengths (cut R)).reverse ++ s) := by
  rw [lengths, List.ofFn_succ', List.concat_eq_append, List.reverse_concat, List.cons_append]
  rfl

private theorem step (R : Mat (k + 1)) (s : List ℝ) (p : Coeff ((lengths R).reverse ++ s)) :
    triangularEquiv R s p =
      let q := castCoeff (lengths_cons R s) p
      let z := triangularEquiv (cut R) s q.2
      ((Fin.snocEquiv (fun _ : Fin (k + 1) => ℤ)) (q.1, z.1), z.2) := by
  rw [triangularEquiv]
  rfl

/-- One triangular block contributes the reversal of its integer vector,
followed by the coordinates of the untouched tail. -/
theorem triangular_coordinates (R : Mat k) (s : List ℝ) (p : Coeff ((lengths R).reverse ++ s)) :
    coordinates _ p = (List.ofFn (triangularEquiv R s p).1).reverse ++
      coordinates s (triangularEquiv R s p).2 := by
  induction k with
  | zero =>
    have he : (lengths R).reverse ++ s = s := by simp [lengths]
    rw [coordinates_cast he p, triangularEquiv, List.ofFn_zero, List.reverse_nil, List.nil_append]
    rfl
  | succ k ih =>
    rw [coordinates_cast (lengths_cons R s) p, step]
    generalize castCoeff (lengths_cons R s) p = q
    obtain ⟨i, q⟩ := q
    dsimp only [coordinates]
    rw [ih (cut R) q, List.ofFn_succ']
    simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append,
      List.reverse_concat, List.cons_append]

theorem block_coordinates (B : Mat l) (p : Coeff (lengths B).reverse) :
    coordinates _ p = (List.ofFn (blockEquiv B p)).reverse := by
  rw [coordinates_cast (List.append_nil (lengths B).reverse).symm p, triangular_coordinates,
    coordinates, List.append_nil]
  rfl

private theorem reversed_get (f : Z k) (i : Fin k) :
    ((List.ofFn f).reverse[i.val]?).getD 0 = f i.rev := by
  rw [List.getElem?_reverse (by simp), List.length_ofFn,
    List.getElem?_ofFn, dif_pos (by omega)]
  change f ⟨k - 1 - i.val, _⟩ = f i.rev
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

theorem unpack_append (x : Z k) (y : Z l) :
    unpack k l ((List.ofFn x).reverse ++ (List.ofFn y).reverse) = (y, fun i => x i.rev) := by
  apply Prod.ext
  · funext i
    change (((List.ofFn x).reverse ++ (List.ofFn y).reverse)[k + i.rev.val]?).getD 0 = y i
    rw [List.getElem?_append_right (by simp), List.length_reverse, List.length_ofFn,
      Nat.add_sub_cancel_left, reversed_get y i.rev, Fin.rev_rev]
  · funext i
    change (((List.ofFn x).reverse ++ (List.ofFn y).reverse)[i.val]?).getD 0 = x i.rev
    rw [List.getElem?_append_left (by simp), reversed_get]

theorem unpack_split {A : Mat k} (ha : Positive A) (B : Mat l)
    (p : Coeff (lengths B ++ Enumeration.dual (lengths A)).reverse) :
    unpack k l (coordinates _ p) = splitEquiv ha B p := by
  have he : (lengths B ++ Enumeration.dual (lengths A)).reverse =
      (lengths (dualR A)).reverse ++ (lengths B).reverse := by
    rw [dualR_lengths ha, List.reverse_append]
  rw [coordinates_cast he p, triangular_coordinates, block_coordinates, unpack_append]
  rfl

/-- The executable list projection recovers precisely the two integer
indices used by the energy and the phase of the geometric split. -/
theorem unpack_coordinates (k l : ℕ) {F U : Mat (k + l)} (hr : Positive (U * F))
    (p : Coeff (order k l (U * F))) :
    unpack k l (coordinates _ p) = thetaEquiv k l hr p :=
  unpack_split hr.front_pos (back k l (U * F)) p

end DLog.RationalSum
