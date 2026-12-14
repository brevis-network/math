import BinaryCircle.FlagFrames

/-!
# Reversing a sandwich of lattices

Use degree-zero normalization at both ends. The ambient order records
inclusion of lattices. The two shifts are tensor products by [O]−D
and [O]. Their compositions in both orders are multiplication by a
fixed principal function. A flag at x is a strict intermediate lattice
between the two shifts of x.

Only the selected degree-zero objects X need be retained. The shifts
act on the ambient lattice space Y, which may have arbitrary degree.
-/

noncomputable section

namespace BinaryCircle

structure FlagLattices (G X Y : Type*) [Group G] [MulAction G X]
    [PartialOrder Y] [MulAction G Y] where
  lattice : X ↪ Y
  transport : ∀ (g : G) (x : X), lattice (g • x) = g • lattice x
  preserve : ∀ g : G, StrictMono (fun L : Y => g • L)
  low : Y ≃o Y
  high : Y ≃o Y
  low_equivariant : ∀ (g : G) L, low (g • L) = g • low L
  high_equivariant : ∀ (g : G) L, high (g • L) = g • high L
  principal : G
  low_high : ∀ L, low (high L) = principal • L
  high_low : ∀ L, high (low L) = principal • L

namespace FlagLattices

variable {G X Y U V : Type*} [Group G] [MulAction G X] [PartialOrder Y] [MulAction G Y]
  (P : FlagLattices G X Y)

/-- The second endpoint lies strictly between the two shifts
of the first endpoint. -/
def Between (x y : X) : Prop :=
  P.low (P.lattice x) < P.lattice y ∧ P.lattice y < P.high (P.lattice x)

theorem transport_between {x y : X} (h : P.Between x y) (g : G) :
    P.Between (g • x) (g • y) := by
  rw [Between,P.transport,P.transport,P.low_equivariant,P.high_equivariant]
  exact ⟨P.preserve g h.1,P.preserve g h.2⟩

def pairs : SubMulAction G (X × X) where
  carrier := {p | P.Between p.1 p.2}
  smul_mem' g _ h := P.transport_between h g

theorem reverse_between {x y : X} (h : P.Between x y) :
    P.Between y (P.principal • x) := by
  rw [Between,P.transport]
  constructor
  · rw [← P.low_high]
    exact P.low.strictMono h.2
  · rw [← P.high_low]
    exact P.high.strictMono h.1

theorem central (g : G) (x : X) :
    P.principal • g • x = g • P.principal • x := by
  apply P.lattice.injective
  simp only [P.transport,← P.low_high,P.high_equivariant,P.low_equivariant]

def turn (z : P.pairs) : P.pairs :=
  ⟨(z.val.2,P.principal • z.val.1),P.reverse_between z.property⟩

theorem turn_equivariant (g : G) (z : P.pairs) : P.turn (g • z) = g • P.turn z := by
  exact Subtype.ext (Prod.ext rfl (P.central g z.val.1))

theorem turn_twice (z : P.pairs) : P.turn (P.turn z) = P.principal • z := rfl

open ChainFrames (Label)

def frames (flags : Label G P.pairs ≃ U) (vertices : Label G X ≃ V) :
    FlagFrames G P.pairs X U V where
  flags := flags
  vertices := vertices
  forget z := z.val.1
  forget_equivariant _ _ := rfl
  turn := P.turn
  turn_equivariant := P.turn_equivariant
  normalize := ⟨P.principal,P.turn_twice⟩

/-- It suffices to enumerate the intermediate lattices at x. -/
def directions (x : X) : {y : X // P.Between x y} ≃ {z : P.pairs // z.val.1 = x} where
  toFun y := ⟨⟨(x,y.val),y.property⟩,rfl⟩
  invFun z := ⟨z.val.val.2,Eq.mp
    (congrArg (fun y => P.Between y z.val.val.2) z.property) z.val.property⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Subtype.ext (Prod.ext z.property.symm rfl))

end FlagLattices
end BinaryCircle
