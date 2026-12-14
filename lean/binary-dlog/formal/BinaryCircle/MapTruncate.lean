import BinaryCircle.Incidence
import BinaryCircle.FlagTruncate

/-!
# The finite comparison from unrestricted bundle classes

Take all classes of even flags and vertices, possibly infinite, in the
geometric witness. The restriction contains every direction starting
at an active vertex, all lower neighbors needed by the reverse rows
and their reversals. Each directional chain set on this finite witness
is exactly the original one.
-/

noncomputable section

namespace BinaryCircle

open BinaryHermite BinaryHermite.Square BinaryHermite.OddHecke
open scoped Classical

variable {q n d : ℕ} {T Γ I K : Type*} {k : Type}
  [AddCommGroup T] [AddCommGroup Γ] [Fintype T] [Fintype Γ] [DecidableEq Γ]
  [Field K] [Fintype K] [DecidableEq K] [Field k] [Fintype k]
  {V U W O J F : Type} [DecidableEq V] [DecidableEq U] [AddAction T W]
  [AddAction T O] [DecidableEq O] [Field F] {ι : k →+* K}

namespace MapData

variable {D : Data T Γ (Option K) I (ZMod (remaining n q))}
  (H : MapData q n D ι V U W O J F)

/-- Finitely many rows from the entire odd support, before reversal. -/
def neighbors : Set U :=
  Set.range (fun p : T × Twist.Seen T H.support × Fin (q+1) =>
    H.lower p.1 p.2.1 p.2.2)

theorem neighbors_finite [Finite J] : H.neighbors.Finite := Set.finite_range _

def lowerOn (t : T) (y : Twist.Seen T H.support) (i : Fin (q+1)) :
    H.flags.kept H.neighbors :=
  ⟨H.lower t y i,H.flags.keep H.neighbors ⟨(t,y,i),rfl⟩⟩

/-- Equality retains the full set of reverse directions with all
stabilizer multiplicities. -/
theorem downward_eq (a : T) (e : H.flags.kept H.neighbors) (g : Twist.Label T H.support) :
    downward (Twist.present T H.support) (fun t y i => some (H.lowerOn t y i)) a e g =
    downward (Twist.present T H.support) (fun t y i => some (H.lower t y i)) a e.val g := by
  ext i
  simp only [downward,Finset.mem_filter,Option.some.injEq,Subtype.ext_iff]
  rfl

/-- Pass the geometric data to the smaller witness. -/
def restrict : MapData q n D ι (H.flags.vertices H.neighbors)
    (H.flags.kept H.neighbors) W O J F where
  flags := H.flags.restrict H.neighbors
  M := H.M
  support := H.support
  supported := H.supported
  source e := H.source e
  m := H.m
  m' := H.m'
  plane := H.plane
  aligned e := H.aligned e
  lower := H.lowerOn
  rational := H.rational
  swap := H.swap
  aut := H.aut
  chains a e g := by
    rw [H.downward_eq]
    exact H.chains a e g

end MapData

namespace Plan.MapWitness

open BinaryHecke

variable {E L : Type*} [AddCommGroup E] [Field L] {D : Elliptic.Data q d E L}
  {B : Plan n D T Γ (Option K) I} [Finite J] [IsAlgClosed F] [CharP F 2]

/-- The original flag and vertex types can be the full sets of
isomorphism classes. Only the chosen odd support is assumed finite. -/
theorem of_all (H : MapData q n B.data ι V U W O J F) : B.MapWitness := by
  have hq : 1 < q := by rw [← H.plane.base]; exact Fintype.one_lt_card
  let : Fintype (H.flags.vertices H.neighbors) :=
    (H.flags.vertices_finite H.neighbors hq H.neighbors_finite).fintype
  let : Fintype (H.flags.kept H.neighbors) :=
    (H.flags.kept_finite H.neighbors hq H.neighbors_finite).fintype
  exact charts H.restrict

end Plan.MapWitness
end BinaryCircle
