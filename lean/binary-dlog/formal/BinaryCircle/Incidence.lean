import BinaryCircle.Evidence
import BinaryCircle.BoundaryData
import BinaryCircle.ChainAtlas
import BinaryCircle.LiftCharacter
import BinaryHermite.OddSwitch
import BinaryHermite.OddCatalog

/-!
# The incidence witness from geometric evaluation spaces

The same two dimension profiles describe the old vector and the upper
modification targets. Orbit labels are constructed on the finite support.
All chain data are integral. The lifted character, weights, rank sums,
spherical equations, reverse-row identities and boundary corrections are
consequences of the hypotheses below.
-/

noncomputable section

namespace BinaryCircle

open BinaryHermite BinaryHermite.Square BinaryHermite.OddHecke
open scoped Classical

variable {q n a d : ℕ} {T Γ I K k : Type*}
  [AddCommGroup T] [AddCommGroup Γ] [Fintype T] [Fintype Γ] [DecidableEq Γ]
  [Field K] [Fintype K] [DecidableEq K] [Field k] [Fintype k]

/-- The full geometric input for incidence. Here k and K are the base
and quadratic fields, and F is the geometric field for evaluations.
A vertex v forgets the flag, and a row e retains it. The odd labels in
the lower direction are all actual twists of the finite support. -/
structure MapData (q n : ℕ) (D : Data T Γ (Option K) I (ZMod (remaining n q)))
    (ι : k →+* K) (V U W O J F : Type) [DecidableEq V] [DecidableEq U]
    [AddAction T W] [AddAction T O] [DecidableEq O] [Field F] where
  flags : FlagAtlas q D.σ D.A V U F
  M : Modifications q T (Option K) W O
  support : J ↪ O
  supported : M.Supported support
  source : U → W
  m : W → Γ → ℕ
  m' : W → Γ → ℕ
  plane : M.PlaneData D ι m m'
  aligned : ∀ e,
    flags.shape.det (flags.src e) = D.ι (M.detEven (source e)) ∧
    flags.shape.det (flags.src (flags.flip e)) = D.ι (M.detEven (source e)) ∧
    flags.shape.m (flags.src e) = m (source e) ∧
    flags.shape.m (flags.src (flags.flip e)) = m' (source e)
  lower : T → Twist.Seen T support → Fin (q+1) → U
  rational : ∀ t y, flags.Rational (lower t y)
  swap : ∀ a b, a ≠ b → ∀ y, ∃ π : Equiv.Perm (Fin (q+1) × Fin (q+1)),
    ∀ i, ∃ t : T, M.upper b (source (lower a y i.1)) i.2 =
      t +ᵥ M.upper a (source (lower b y (π i).1)) (π i).2
  aut : Twist.Seen T support → ℕ
  chains : ∀ a e g, Nonempty (ChainAtlas q
    (fun _ : upward (Twist.catalog T support).tag source M.upper a e g =>
      flags.stabilizer e)
    (fun z : downward (Twist.present T support)
      (fun t y i => some (lower t y i)) a e g => aut z.val.1))

variable {V U W O J F : Type} [DecidableEq V] [DecidableEq U] [AddAction T W]
  [AddAction T O] [DecidableEq O] [Field F] [IsAlgClosed F] [CharP F 2]
  {ι : k →+* K}

namespace MapData

variable {D : Data T Γ (Option K) I (ZMod (remaining n q))}
  (H : MapData q n D ι V U W O J F)
  (s : Square n a q d) (C : FlagAtlas.Character D.σ D.A s.lift.u)

/-- Agreement holds on every even row before applying any upper operator. -/
theorem agrees (e : U) :
    H.M.rhs D (Square.reduce (remaining n q)) C.χ H.m H.m' (H.source e) =
      Square.reduce (remaining n q) ((H.flags.flags s C).old e) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := H.aligned e
  rw [H.flags.old,h₀,h₁,h₂,h₃]
  rfl

variable [Fintype U]

/-- No matrix entries or identities are required as input. -/
def rows : BinaryHermite.OddHecke.Rows (H.flags.flags s C)
    (upperMatrix (remaining n q) (Twist.catalog T H.support).tag H.source H.M.upper) := by
  let c := fun y => ((H.aut y) : ZMod ((remaining n q)^2))⁻¹
  refine (H.flags.flags s C).rowsOfChains.{0,0} D.σ D.A C.anti (Or.inl C.marked)
    s.lift.two (Twist.catalog T H.support).tag H.source H.M.upper (Twist.present T H.support)
    c (fun t y i => some (H.lower t y i)) ?_ ?_ H.flags.ρ H.flags.injective
    H.flags.rational ?_
  · intro t e g
    obtain ⟨A⟩ := H.chains t e g
    exact ⟨A.reversal s⟩
  · exact switch_of_twist _ _ _ H.lower (Twist.invariant T H.support) H.swap
  · intro t _ y _
    exact H.flags.geometric s C (H.rational t y)

end MapData

namespace Plan.Incidence

open BinaryHecke

variable {E L : Type*} [AddCommGroup E] [Field L] {D : Elliptic.Data q d E L}
  {B : Plan n D T Γ (Option K) I} [CharP K 2] [Finite J] [Fintype V] [Fintype U]

/-- The two point-group bounds are shared with the comparison theorem.
No auxiliary lift or square-modulus equations are imposed on the map data. -/
theorem of_maps (s : Square n a q d)
    {v : (ZMod (remaining n q))ˣ} (hv : B.data.Valid q v)
    (hT : Fintype.card T ≤ 2*q) (hG : Nat.card B.data.tr.ker ≤ 2*q)
    (H : MapData q n B.data ι V U W O J F) :
    B.Incidence s := by
  obtain ⟨C,hC⟩ := FlagAtlas.exists_character s hv hT hG
  let : Fintype (Twist.Label T H.support) := Fintype.ofFinite _
  exact Plan.Incidence.charts (H.flags.flags s C) (Twist.catalog T H.support)
    H.source H.M H.supported (H.rows s C) _ (H.agrees s C)
    (H.plane.counts hv s.sub_unit_reduced (Square.reduce (remaining n q)) C.χ hC)

end Plan.Incidence

namespace Plan

open BinaryHecke

variable {E L : Type*} [AddCommGroup E] [Field L] {D : Elliptic.Data q d E L}

/-- A geometric witness for the comparison, independent of the choice
of square-modulus character and of the integer a in the square size. -/
inductive MapWitness (B : Plan n D T Γ (Option K) I) : Prop where
  | charts {k V U W O J F : Type} [Field k] [Fintype k] [DecidableEq V]
      [DecidableEq U] [AddAction T W] [AddAction T O] [DecidableEq O]
      [Field F] [IsAlgClosed F] [CharP F 2] [Finite J] [Fintype V] [Fintype U]
      {ι : k →+* K} (H : MapData q n B.data ι V U W O J F) :
      B.MapWitness

variable {B : Plan n D T Γ (Option K) I} [CharP K 2]

theorem MapWitness.incidence (P : B.MapWitness) (s : Square n a q d)
    {v : (ZMod (remaining n q))ˣ} (hv : B.data.Valid q v)
    (hT : Fintype.card T ≤ 2*q) (hG : Nat.card B.data.tr.ker ≤ 2*q) :
    B.Incidence s := by
  cases P with
  | charts H => exact Incidence.of_maps s hv hT hG H

/-- Combine the section evidence with the evaluation and incidence data. -/
theorem MapWitness.geometry (P : B.MapWitness) (s : Square n a q d)
    {v : (ZMod (remaining n q))ˣ} (hv : B.data.Valid q v)
    (hT : Fintype.card T ≤ 2*q) (hG : Nat.card B.data.tr.ker ≤ 2*q)
    (hs : B.Sections v) : Nonempty (B.GeometryInput s) :=
  ⟨⟨v,hv,hT,hG,hs,P.incidence s hv hT hG⟩⟩

end Plan
end BinaryCircle
