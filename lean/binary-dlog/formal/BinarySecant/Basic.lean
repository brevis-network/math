import BinaryCircle.Basic

/-!
# One pencil of secants

The scalar columns are compared at twice the nonzero elements of the
doubling image. The single set of circle rows uses b true.
-/

namespace BinarySecant

variable {T Γ X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]

def active (r : T) : Prop := r ≠ 0 ∧ ∃ t : T, (2:ℕ) • t = r

abbrev Active (T : Type*) [AddCommGroup T] := {r : T // active r}

instance : Neg (Active T) where
  neg r := ⟨-r.val, neg_ne_zero.mpr r.property.1, by
    obtain ⟨t,ht⟩ := r.property.2
    exact ⟨-t, by rw [← ht,two_nsmul,two_nsmul,neg_add_rev]⟩⟩

@[simp] theorem neg_val (r : Active T) : (-r).val = -r.val := rfl

def index (r : Active T) : T := (2:ℕ) • r.val

@[simp] theorem index_neg (r : Active T) : index (-r) = -index r := by
  simp only [index,neg_val,two_nsmul,neg_add_rev]

structure Single (D : BinaryCircle.Data T Γ X I R) [Fintype X]
    (d : T → R) (p : X → R) : Prop where
  even : ∀ a, d (-a) = d a
  fiber : ∀ t, p (D.label true t) = D.theta d true t + D.theta d true (D.partner true t)
  circle : ∀ a i k, (∑ x : X, (D.mult true a i k x : R) * p x) =
    D.total d true (D.b true - a) i + D.total d true (D.b true + a) k

theorem single {D : BinaryCircle.Data T Γ X I R} [Fintype X]
    {d : T → R} {p : Bool → X → R} (h : D.Solves d p) : Single D d (p true) :=
  ⟨h.even,h.fiber true,h.circle true⟩

end BinarySecant
