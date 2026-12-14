import BinarySecant.RulingPairs
import BinarySecant.RowGeometry

/-!
# Plane sections on the single translated grid

A section uses the same two projective charts at every entry of the
grid. The cofactor plane is computed from the first three points.
The vanishing and support statements refer to the entire divisor.
-/

noncomputable section

namespace BinarySecant.Tangent

open BinaryCircle Plane

variable {T Γ K I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [Field K] [CommRing R]
  {D : Data T Γ (Option K) I R} {q : ℕ} [DecidableEq Γ] [DecidableEq K]

structure Section (D : Data T Γ (Option K) I R) (q : ℕ) (U : Covers Γ K) : Prop where
  left : ∀ t, U.left.mate t = D.ι (D.b true) + D.A - t
  right : ∀ t, U.right.mate t = D.ι (D.b true) - D.A - t
  first : ∀ t, direction (U.left.jet t).value = D.label true t
  second : ∀ t, direction (U.right.jet t).value = frob q (D.label true (D.σ t))
  computed : ∀ e i j,
    let p := D.pair (D.b true-e) i
    let p' := D.pair (D.b true+e) j
    D.mult true e i j = (U.through p.1 p.2 p'.1).mult q
  vanish : ∀ e i j,
    let p := D.pair (D.b true-e) i
    let p' := D.pair (D.b true+e) j
    U.Vanishes (U.through p.1 p.2 p'.1) (four p.1 p.2 p'.1 p'.2)
  support : ∀ {x y z w : Γ} {B : Raw K}, B.Nonzero →
    U.Vanishes B (four x y z w) → ∀ t, hit B (U.row t 0) = 0 →
      t=x ∨ t=y ∨ t=z ∨ t=w

/-- The two translated divisors, in the order selected by the finite enumeration. -/
def pair (P : Pencil D) (r : T) (i : I) :=
  D.pair (D.b true-2 • r) (P.τ r i)

def form (P : Pencil D) (U : Covers Γ K) (r : Active T) (a : I × I) : Raw K :=
  U.through (pair P r.val a.1).1 (pair P r.val a.1).2 (pair P (-r.val) a.2).1

omit [DecidableEq Γ] [DecidableEq K] [Field K] in
theorem pair_sum (P : Pencil D) (r : T) (i : I) :
    (pair P r i).1 + (pair P r i).2 = D.ι (D.b true) - (D.ι r + D.ι r) := by
  rw [pair,P.sum,two_nsmul,map_sub,map_add]

omit [DecidableEq Γ] [DecidableEq K] [Field K] in
theorem pair_neg_sum (P : Pencil D) (r : T) (i : I) :
    (pair P (-r) i).1 + (pair P (-r) i).2 = D.ι (D.b true) + (D.ι r + D.ι r) := by
  rw [pair_sum,map_neg,← neg_add_rev,sub_neg_eq_add]

omit [DecidableEq K] in
theorem form_ne (P : Pencil D) (U : Covers Γ K) (r : Active T) (a : I × I) :
    (form P U r a).Nonzero :=
  U.through_ne _ _ _

variable {U : Covers Γ K} (S : Section D q U) (P : Pencil D) (r : Active T) (a : I × I)

namespace Section
include S

theorem vanishes :
    let p := pair P r.val a.1
    let p' := pair P (-r.val) a.2
    U.Vanishes (form P U r a) (four p.1 p.2 p'.1 p'.2) := by
  simpa only [pair,form,smul_neg,sub_neg_eq_add,index]
    using S.vanish (index r) (P.τ r.val a.1) (P.τ (-r.val) a.2)

theorem multiplicity (x : Option K) :
    Rows.mult P r a x = (form P U r a).mult q x := by
  rw [Rows.mult,S.computed]
  simp only [pair,form,smul_neg,sub_neg_eq_add,index]

/-- On the whole quartic the cofactor equation has no extra support. -/
theorem on_curve (t : Γ) :
    let p := pair P r.val a.1
    let p' := pair P (-r.val) a.2
    (form P U r a).eval (D.label true t) (frob q (D.label true (D.σ t))) = 0 ↔
      (t=p.1 ∨ t=p.2) ∨ (t=p'.1 ∨ t=p'.2) := by
  rw [← S.first t,← S.second t,← U.row_zero]
  constructor
  · exact fun h => (or_assoc).mpr (S.support (form_ne P U r a) (S.vanishes P r a) t h)
  intro he
  apply S.vanishes P r a
  rw [Multiset.count_pos]
  simpa only [four,Multiset.mem_cons,Multiset.mem_singleton,or_assoc] using he

end Section
end BinarySecant.Tangent

end
