import BinaryHermite.OddFlags
import BinaryHecke.OddRows

/-!
# The odd rectangular identities

Let Mᵢ go from odd support columns to even rows and let Nᵢ count
reverse modifications on those rows. Entrywise balance, annihilation
of the old vector by Nᵢ, and the identity NᵢMⱼ=NⱼMᵢ imply the mixed
pairing identities. No square operator on a finite truncation is used.
-/

namespace BinaryHermite.OddHecke

open Matrix BinaryHecke BinaryHecke.Old

variable {R Γ X E H F I : Type*} [CommRing R] [AddCommGroup Γ]
  [Fintype Γ] [DecidableEq Γ] [DecidableEq X]
  [Fintype E] [DecidableEq E] [Fintype H] [Fintype F] {q : ℕ} {u : Rˣ}

omit [DecidableEq E] in
theorem symmetric (w x y : E → R) : weighted w x y = weighted w y x := by
  rw [weighted_apply,weighted_apply]
  exact Fintype.sum_congr _ _ fun e => by ring

omit [DecidableEq E] in
/-- Entrywise balance of the two incidence matrices with the central
sign included gives adjointness for the finite sums. -/
theorem balance_adjoint (w : E → R) (b : F → R)
    (M : Matrix E F R) (N : Matrix F E R)
    (h : ∀ e f, w e * M e f = b f * N f e) (x : F → R) (y : E → R) :
    weighted w (M *ᵥ x) y = weighted b x (N *ᵥ y) := by
  rw [weighted_apply,weighted_apply]
  simp only [mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro f
  apply Fintype.sum_congr
  intro e
  rw [← mul_assoc,h]
  ring

/-- The reverse direction is computed on the finite set of rows
containing all neighbors of the unknown support. -/
structure Rows (P : Flags Γ X E H q u) (M : I → Matrix E F R) where
  b : F → R
  back : I → Matrix F E R
  balance : ∀ i e f, P.w e * M i e f = b f * back i f e
  kill : ∀ i, back i *ᵥ P.old = 0
  commute : ∀ i j, back i * M j = back j * M i

namespace Rows

variable {P : Flags Γ X E H q u} {M : I → Matrix E F R} (D : Rows P M)

include D

theorem adjoint (i : I) (x : F → R) (y : E → R) :
    weighted P.w (M i *ᵥ x) y = weighted D.b x (D.back i *ᵥ y) :=
  balance_adjoint _ _ _ _ (D.balance i) x y

theorem left (i : I) (x : F → R) :
    weighted P.w (M i *ᵥ x) P.old = 0 := by
  rw [D.adjoint,D.kill,map_zero]

theorem mixed (i j : I) (x y : F → R) :
    weighted P.w (M i *ᵥ x) (M j *ᵥ y) =
      weighted P.w (M j *ᵥ x) (M i *ᵥ y) := by
  rw [D.adjoint,D.adjoint,mulVec_mulVec,mulVec_mulVec,D.commute]

/-- The sole remaining arithmetic input is the precise norm of h. -/
theorem hyp_of_norm {m : R} (hm : m ≠ 0)
    (hn : ∃ a : R, IsUnit a ∧ weighted P.w P.old P.old = m * a) :
    OddRows.Hyp (weighted P.w) (fun i => (M i).mulVecLin) P.old m := by
  refine ⟨D.left,?_,D.mixed,hm,hn⟩
  intro i x
  rw [symmetric]
  exact D.left i x

end Rows

end BinaryHermite.OddHecke
