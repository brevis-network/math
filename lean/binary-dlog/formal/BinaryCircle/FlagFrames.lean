import BinaryCircle.ChainFrames
import BinaryCircle.FlagAtlas

/-!
# Forgetting and reversing a flag in a generic frame

Before taking isomorphism classes, forgetting a flag and reversing a
lattice chain are equivariant. Twice reversing and normalizing may
multiply all lattices by one fixed principal function. This is enough
both for the involution on classes and for equality of stabilizer orders.
The orbit sizes in the flag atlas follow from enumerating the actual
directions over a fixed representative of each relevant vertex.
-/

noncomputable section

namespace BinaryCircle

open MulAction
open ChainFrames (Label stabilizerOrder stabilizerOrder_mk pointStabilizerEquiv)

/-- Z and X carry the flagged and underlying objects with a generic
frame. U and V index their respective isomorphism classes. -/
structure FlagFrames (G Z X U V : Type*) [Group G] [MulAction G Z] [MulAction G X] where
  flags : Label G Z ≃ U
  vertices : Label G X ≃ V
  forget : Z → X
  forget_equivariant : ∀ (g : G) z, forget (g • z) = g • forget z
  turn : Z → Z
  turn_equivariant : ∀ (g : G) z, turn (g • z) = g • turn z
  normalize : ∃ g : G, ∀ z, turn (turn z) = g • z

namespace FlagFrames

variable {G Z X U V I : Type*} [Group G] [MulAction G Z] [MulAction G X]
  (P : FlagFrames G Z X U V)

def label (z : Z) : U := P.flags (Quotient.mk _ z)
def vertex (x : X) : V := P.vertices (Quotient.mk _ x)
def src (e : U) : V := P.vertex (P.forget (P.flags.symm e).out)
def other (e : U) : U := P.label (P.turn (P.flags.symm e).out)
def stab (e : U) : ℕ := stabilizerOrder (P.flags.symm e)
def aut (v : V) : ℕ := stabilizerOrder (P.vertices.symm v)

theorem label_out (e : U) : P.label (P.flags.symm e).out = e := by
  rw [label,Quotient.out_eq,Equiv.apply_symm_apply]

theorem label_eq {z w : Z} : P.label z = P.label w ↔ ∃ g : G, g • w = z := by
  rw [label,label,P.flags.injective.eq_iff,Quotient.eq,orbitRel_apply,mem_orbit_iff]

theorem vertex_eq {x y : X} : P.vertex x = P.vertex y ↔ ∃ g : G, g • y = x := by
  rw [vertex,vertex,P.vertices.injective.eq_iff,Quotient.eq,orbitRel_apply,mem_orbit_iff]

theorem src_label (z : Z) : P.src (P.label z) = P.vertex (P.forget z) := by
  obtain ⟨g,hg⟩ := P.label_eq.mp (P.label_out (P.label z))
  unfold src
  rw [← hg,P.forget_equivariant]
  exact P.vertex_eq.mpr ⟨g,rfl⟩

theorem other_label (z : Z) : P.other (P.label z) = P.label (P.turn z) := by
  obtain ⟨g,hg⟩ := P.label_eq.mp (P.label_out (P.label z))
  unfold other
  rw [← hg,P.turn_equivariant]
  exact P.label_eq.mpr ⟨g,rfl⟩

theorem stab_label (z : Z) : P.stab (P.label z) = Nat.card (stabilizer G z) := by
  rw [stab,label,Equiv.symm_apply_apply,stabilizerOrder_mk]

theorem aut_vertex (x : X) : P.aut (P.vertex x) = Nat.card (stabilizer G x) := by
  rw [aut,vertex,Equiv.symm_apply_apply,stabilizerOrder_mk]

theorem invol : Function.Involutive P.other := by
  intro e
  obtain ⟨g,hg⟩ := P.normalize
  change P.other (P.label (P.turn _)) = _
  rw [P.other_label,hg]
  exact (P.label_eq.mpr ⟨g,rfl⟩).trans (P.label_out e)

def flip : U ≃ U := P.invol.toPerm

theorem turn_injective : Function.Injective P.turn := by
  intro z w h
  obtain ⟨g,hg⟩ := P.normalize
  have he := congrArg P.turn h
  rw [hg,hg] at he
  exact (MulAction.injective g) he

theorem turn_stabilizer (z : Z) : stabilizer G (P.turn z) = stabilizer G z := by
  ext g
  rw [mem_stabilizer_iff,mem_stabilizer_iff,← P.turn_equivariant,
    P.turn_injective.eq_iff]

theorem reverse (e : U) : P.stab (P.flip e) = P.stab e := by
  change P.stab (P.label (P.turn _)) = _
  rw [P.stab_label,P.turn_stabilizer,← P.stab_label,P.label_out]

section Directions

variable {x : X} (ρ : I ≃ {z : Z // P.forget z = x})

theorem reaches {e : U} (h : P.src e = P.vertex x) :
    ∃ i, P.label (ρ i).val = e := by
  obtain ⟨g,hg⟩ := P.vertex_eq.mp h.symm
  have he : P.forget (g • (P.flags.symm e).out) = x := by
    rw [P.forget_equivariant,hg]
  refine ⟨ρ.symm ⟨_,he⟩,?_⟩
  rw [Equiv.apply_symm_apply]
  exact (P.label_eq.mpr ⟨g,rfl⟩).trans (P.label_out e)

/-- Restrict to a fiber of the map to flag classes. This is exactly
one orbit under the automorphisms of the underlying object. -/
def fiber (z : Z) (hz : P.forget z = x) :
    {i : I // P.label (ρ i).val = P.label z} ≃ orbit (stabilizer G x) z where
  toFun i := ⟨(ρ i.val).val,by
    obtain ⟨g,hg⟩ := P.label_eq.mp i.property
    refine ⟨⟨g,?_⟩,hg⟩
    rw [mem_stabilizer_iff,← hz,← P.forget_equivariant,hg,(ρ i.val).property,hz]⟩
  invFun w := by
    have he : P.forget w.val = x := by
      obtain ⟨g,hg⟩ := mem_orbit_iff.mp w.property
      rw [← hg]
      change P.forget (g.val • z) = x
      rw [P.forget_equivariant,hz,mem_stabilizer_iff.mp g.property]
    refine ⟨ρ.symm ⟨w.val,he⟩,?_⟩
    rw [Equiv.apply_symm_apply]
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp w.property
    exact P.label_eq.mpr ⟨g.val,hg⟩
  left_inv i := by
    apply Subtype.ext
    exact ρ.symm_apply_apply _
  right_inv w := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]

theorem count [Fintype I] [DecidableEq U] (e : U) (he : P.src e = P.vertex x) :
    (Finset.univ.filter fun i => P.label (ρ i).val = e).card * P.stab e =
      P.aut (P.vertex x) := by
  obtain ⟨i,rfl⟩ := P.reaches ρ he
  rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card,
    Nat.card_congr (P.fiber ρ _ (ρ i).property),P.stab_label,P.aut_vertex]
  have hc : Nat.card (stabilizer (stabilizer G x) (ρ i).val) =
      Nat.card (stabilizer G (ρ i).val) := by
    have h := Nat.card_congr (pointStabilizerEquiv P.forget P.forget_equivariant (ρ i).val)
    rw [(ρ i).property] at h
    exact h
  rw [← hc,← Nat.card_prod,Nat.card_congr (orbitProdStabilizerEquivGroup _ _)]

end Directions

section Atlas

open BinaryHermite.OddHecke

variable {q : ℕ} {Γ : Type*} {k : Type} [AddCommGroup Γ] [Fintype Γ]
  [DecidableEq Γ] [Field k] {σ : Γ →+ Γ} {A : Γ}

/-- With the raw flags enumerated over one representative per
relevant vertex, no equations for stabilizers, weights, or orbit
cardinalities are inputs to the flag atlas. -/
def atlas {U V : Type} [DecidableEq U] (P : FlagFrames G Z X U V)
    (shape : Shape σ V)
    (split : ∀ t, σ t = t → P.aut (shape.split t) = q * (q-1) * (q^2-1))
    (jordan : ∀ t, σ t = t → P.aut (shape.jordan t) = q * (q-1))
    (pair : ∀ t, σ t ≠ t → P.aut (shape.pair t) = q^2-1)
    (ρ : Fin (q+1) → Option k) (hρ : Function.Injective ρ)
    (hr : ∀ x, x ∈ Set.range ρ ↔ Rank.σ q x = x)
    (ρ₂ : Fin (q^2+1) → Option k) (hρ₂ : Function.Injective ρ₂)
    (hr₂ : ∀ x, x ∈ Set.range ρ₂ ↔ Rank.σ q (Rank.σ q x) = x)
    (hd : ∀ v, ¬(∃ r, ∀ t ∈ normFiber σ (shape.det v), shape.m v t = r) →
      ∃ (x : X) (dirs : Fin (q^2+1) ≃ {z : Z // P.forget z = x})
        (W : Option k → Option k → Γ → ℕ),
      P.vertex x = v ∧
      (∀ i, shape.det (P.vertex (P.forget (P.turn (dirs i).val))) = shape.det v ∧
        shape.m (P.vertex (P.forget (P.turn (dirs i).val))) = W (ρ₂ i) (Rank.σ q (ρ₂ i))) ∧
      DoubleModel.{0} q σ (shape.det v) A (shape.m v) W) :
    FlagAtlas q σ A V U k where
  shape := shape
  aut := P.aut
  split := split
  jordan := jordan
  pair := pair
  stabilizer := P.stab
  src := P.src
  flip := P.flip
  invol := P.invol
  reverse := P.reverse
  ρ := ρ
  injective := hρ
  rational := hr
  ρ₂ := ρ₂
  injective₂ := hρ₂
  quadratic := hr₂
  directions v hv := by
    obtain ⟨x,dirs,W,rfl,hW,hD⟩ := hd v hv
    refine ⟨fun i => P.label (dirs i).val,W,?_,P.count dirs,?_,hD⟩
    · intro i
      rw [P.src_label,(dirs i).property]
    · intro i
      have he : P.flip (P.label (dirs i).val) = P.label (P.turn (dirs i).val) :=
        P.other_label _
      rw [he,P.src_label]
      exact hW i

end Atlas

end FlagFrames
end BinaryCircle
