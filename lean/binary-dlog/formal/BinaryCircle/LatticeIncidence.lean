import BinaryCircle.Incidence
import BinaryCircle.RationalLattices
import BinaryCircle.Endomorphisms

/-!
# Assembling the incidence witness from lattice charts

The stabilizers for the rational operations are those of the same
flagged lattices as in the flag atlas. A chart at each rational place
suffices. The restrictions to individual columns, the two-step
bijections and the integral chain counts follow from these charts.
-/

noncomputable section
namespace BinaryCircle

open BinaryHermite BinaryHermite.OddHecke BinaryHermite.Square
open scoped Classical

variable {q n : ℕ} {T Γ I K k : Type*} [AddCommGroup T] [AddCommGroup Γ]
  [Fintype T] [Fintype Γ] [DecidableEq Γ] [DecidableEq T]
  [Field K] [Fintype K] [DecidableEq K] [Field k] [Fintype k]
  {V U W O J F : Type} [DecidableEq V] [DecidableEq U] [AddAction T W]
  [AddAction T O] [DecidableEq O] [Field F]
  {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]

omit [Fintype T] [DecidableEq T] [DecidableEq V] [DecidableEq U] [AddAction T W]
  [DecidableEq O] in
/-- For a common choice of framed even objects it is enough to
identify their isomorphism classes. -/
theorem RationalFrames.even_stabilizer {Z : Type} [MulAction G Z]
    {ι : J ↪ O} {source : U → W} {upper : T → W → Fin (q+1) → O}
    {lower : T → Twist.Seen T ι → Fin (q+1) → U}
    (P : RationalFrames q G X Y ι source upper lower) (B : FlagFrames G X Z U V)
    (h : ∀ e, B.label (P.repE e) = e) (e : U) :
    B.stab e = P.evenOrder e :=
  (congrArg B.stab (h e).symm).trans (B.stab_label (P.repE e))

namespace MapData

variable {D : Data T Γ (Option K) I (ZMod (remaining n q))} {f : k →+* K}

/-- This constructor uses a single framed incidence relation for
each place. It requires no pair of matrices or comparison identities. -/
def of_frames (flags : FlagAtlas q D.σ D.A V U F)
    (M : Modifications q T (Option K) W O) (support : J ↪ O) (hs : M.Supported support)
    (source : U → W) (m m' : W → Γ → ℕ)
    (plane : M.PlaneData D f m m')
    (aligned : ∀ e,
      flags.shape.det (flags.src e) = D.ι (M.detEven (source e)) ∧
      flags.shape.det (flags.src (flags.flip e)) = D.ι (M.detEven (source e)) ∧
      flags.shape.m (flags.src e) = m (source e) ∧
      flags.shape.m (flags.src (flags.flip e)) = m' (source e))
    (lower : T → Twist.Seen T support → Fin (q+1) → U)
    (rational : ∀ t y, flags.Rational (lower t y))
    (P : RationalFrames q G X Y support source M.upper lower)
    (order : ∀ e, flags.stabilizer e = P.evenOrder e)
    (H : P.Patches) : MapData q n D f V U W O J F where
  flags := flags
  M := M
  support := support
  supported := hs
  source := source
  m := m
  m' := m'
  plane := plane
  aligned := aligned
  lower := lower
  rational := rational
  swap := H.swap
  aut := P.oddOrder
  chains a e g := by
    rw [order e]
    exact ⟨P.atlas a e g⟩

end MapData
end BinaryCircle
