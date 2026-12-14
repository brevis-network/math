import BinaryCircle.ChainAtlas

/-!
# Chain reversal from changes of generic frame

Let Z be the space of adjacent lattice pairs with the prescribed ends
before choosing a generic frame. Its two endpoint maps are equivariant
for the same group G. For each orientation we choose representatives
for the initial endpoints and enumerate all incident chains there.

This gives the integral atlas, including all orbit-size equalities and
the common chain stabilizer. The group G can be infinite. Any fixed
normalizing line at either endpoint is included in the endpoint map.
-/

noncomputable section
namespace BinaryCircle

open MulAction

variable {q : ℕ} {G Z X X' U V : Type*} [Group G] [MulAction G Z]
  [MulAction G X] [MulAction G X']

/-- One orientation. Representatives are chosen in each orbit of the
initial endpoint. The directions at those representatives enumerate
actual lattices before taking any quotient by their automorphisms. -/
structure ChainFrames (q : ℕ) (G Z X : Type*) [Group G] [MulAction G Z] [MulAction G X]
    (aut : U → ℕ) where
  endpoint : Z → X
  transport : ∀ (g : G) z, endpoint (g • z) = g • endpoint z
  chosen : X → Prop
  exists_rep : ∀ z, ∃ g : G, chosen (g • endpoint z)
  unique : ∀ (g : G) x, chosen x → chosen (g • x) → g • x = x
  enumerate : U ≃ {z : Z // chosen (endpoint z)}
  weight : ∀ i, Nat.card (stabilizer G (endpoint (enumerate i).val)) = aut i
  bound : ∀ i, AutOrder q (aut i)

namespace ChainFrames

variable {aut : U → ℕ} {back : V → ℕ} (P : ChainFrames q G Z X aut)

abbrev Label (G Z : Type*) [Group G] [MulAction G Z] := Quotient (orbitRel G Z)

def label (i : U) : Label G Z := Quotient.mk _ (P.enumerate i).val

theorem onto : Function.Surjective P.label := by
  intro c
  induction c using Quotient.inductionOn with
  | _ z =>
    obtain ⟨g,hg⟩ := P.exists_rep z
    rw [← P.transport] at hg
    refine ⟨P.enumerate.symm ⟨g • z,hg⟩,?_⟩
    rw [label,Equiv.apply_symm_apply,Quotient.eq,orbitRel_apply,mem_orbit_iff]
    exact ⟨g,rfl⟩

/-- The chain stabilizer order is independent of the representative. -/
def stabilizerOrder (c : Label G Z) : ℕ :=
  Nat.card (stabilizer G c.out)

theorem stabilizerOrder_mk (z : Z) :
    stabilizerOrder (Quotient.mk (orbitRel G Z) z) = Nat.card (stabilizer G z) := by
  let c := Quotient.mk (orbitRel G Z) z
  have h : orbitRel G Z c.out z := Quotient.exact c.out_eq
  exact Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel h).toEquiv

theorem same_endpoint {i j : U} (h : P.label j = P.label i) :
    P.endpoint (P.enumerate j).val = P.endpoint (P.enumerate i).val := by
  rw [label,label,Quotient.eq,orbitRel_apply,mem_orbit_iff] at h
  obtain ⟨g,hg⟩ := h
  rw [← hg,P.transport]
  apply P.unique g _ (P.enumerate i).property
  rw [← P.transport,hg]
  exact (P.enumerate j).property

theorem same_weight {i j : U} (h : P.label j = P.label i) : aut j = aut i := by
  rw [← P.weight,← P.weight,P.same_endpoint h]

/-- The directions carrying any given label form precisely the orbit
of one chain under its initial endpoint stabilizer. -/
def fiber (i : U) :
    {j : U // P.label j = P.label i} ≃
      orbit (stabilizer G (P.endpoint (P.enumerate i).val)) (P.enumerate i).val where
  toFun j := ⟨(P.enumerate j.val).val,by
    have he := P.same_endpoint j.property
    have h : P.label j.val = P.label i := j.property
    unfold label at h
    rw [Quotient.eq,orbitRel_apply,mem_orbit_iff] at h
    obtain ⟨g,hg⟩ := h
    refine ⟨⟨g,?_⟩,hg⟩
    rw [mem_stabilizer_iff,← P.transport,hg,he]⟩
  invFun z := by
    have he : P.chosen (P.endpoint z.val) := by
      obtain ⟨g,hg⟩ := mem_orbit_iff.mp z.property
      rw [← hg]
      change P.chosen (P.endpoint (g.val • (P.enumerate i).val))
      rw [P.transport,mem_stabilizer_iff.mp g.property]
      exact (P.enumerate i).property
    refine ⟨P.enumerate.symm ⟨z.val,he⟩,?_⟩
    rw [label,Equiv.apply_symm_apply,label,Quotient.eq,orbitRel_apply,mem_orbit_iff]
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp z.property
    exact ⟨g.val,hg⟩
  left_inv j := by
    apply Subtype.ext
    exact P.enumerate.symm_apply_apply _
  right_inv z := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]

/-- Stabilizing a point already stabilizes its image under any
equivariant map. -/
def pointStabilizerEquiv (p : Z → X) (hp : ∀ (g : G) z, p (g • z) = g • p z) (z : Z) :
    stabilizer (stabilizer G (p z)) z ≃ stabilizer G z where
  toFun g := ⟨g.val.val,g.property⟩
  invFun g := ⟨⟨g.val,by rw [mem_stabilizer_iff,← hp,mem_stabilizer_iff.mp g.property]⟩,
    g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Fixing the chain already fixes each of its endpoints. -/
def stabilizerEquiv (P : ChainFrames q G Z X aut) (z : Z) :
    stabilizer (stabilizer G (P.endpoint z)) z ≃ stabilizer G z :=
  pointStabilizerEquiv P.endpoint P.transport z

theorem count [Fintype U] [DecidableEq (Label G Z)] (i : U) :
    (Finset.univ.filter fun j => P.label j = P.label i).card *
      stabilizerOrder (P.label i) = aut i := by
  rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card,Nat.card_congr (P.fiber i),
    label,stabilizerOrder_mk,← Nat.card_congr (P.stabilizerEquiv _),← Nat.card_prod,
    Nat.card_congr (orbitProdStabilizerEquivGroup _ _),P.weight]

def side [Fintype U] [DecidableEq (Label G Z)] :
    ChainSide q aut (stabilizerOrder (G:=G) (Z:=Z)) where
  orbit := P.label
  size c := aut (P.onto c).choose
  order _ := P.bound _
  base i := P.same_weight (P.onto _).choose_spec
  count c := by
    let j := (P.onto c).choose
    have hj : P.label j = c := (P.onto c).choose_spec
    simpa only [hj] using P.count j

/-- The two sets of representatives may differ. Both sides count
orbits of the same lattice chains. -/
def atlas {Z : Type} [MulAction G Z] [Fintype U] [Fintype V]
    (P : ChainFrames q G Z X aut) (Q : ChainFrames q G Z X' back) :
    ChainAtlas q aut back := by
  classical
  let _ : Finite (Label G Z) := Finite.of_surjective _ P.onto
  let _ : Fintype (Label G Z) := Fintype.ofFinite _
  exact {
    Label := Label G Z
    stab := stabilizerOrder
    forward := P.side
    backward := Q.side }

end ChainFrames
end BinaryCircle
