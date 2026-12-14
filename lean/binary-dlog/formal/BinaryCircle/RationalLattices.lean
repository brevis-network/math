import BinaryCircle.RationalPatches
import BinaryCircle.LatticePatch

/-!
# The rational-place model from one adjacency test

In a local trivialization let S denote tensoring with the ideal of
the place. A lower neighbor of M is a lattice N strictly between S M
and M. The same condition with N as source has S M as its other
endpoint. Over a residue field of cardinality q the open interval
has q+1 elements. Thus the q+1 distinct downward directions already
account for every intermediate lattice.
-/

noncomputable section
namespace BinaryCircle

open BinaryHermite.OddHecke

namespace Replacement

variable {T B : Type*} [DecidableEq T] {L : T → Type*} [∀ a, PartialOrder (L a)]

def sandwich (S : ∀ a, L a ≃o L a) (a : T) (x y : L a) : Prop :=
  S a x < y ∧ y < x

def shift (S : ∀ a, L a ≃o L a) (a : T) (x : System B L) : System B L :=
  (x.1,Function.update x.2 a (S a (x.2 a)))

theorem reverse (S : ∀ a, L a ≃o L a) (a : T) (x y : System B L) :
    At (sandwich S) a x y ↔ At (sandwich S) a y (shift S a x) := by
  constructor
  · rintro ⟨v,⟨h₁,h₂⟩,rfl⟩
    refine ⟨S a (x.2 a),?_,?_⟩
    · simpa only [sandwich,Function.update_self] using And.intro ((S a).strictMono h₂) h₁
    · simp only [shift,Function.update_idem]
  · rintro ⟨v,⟨h₁,h₂⟩,he⟩
    have hv := congrArg (fun p : System B L => p.2 a) he
    simp only [shift,Function.update_self] at hv
    subst v
    refine ⟨y.2 a,⟨h₂,(S a).lt_iff_lt.mp h₁⟩,?_⟩
    have hh := congrArg (fun p : System B L => (p.1,Function.update p.2 a (y.2 a))) he
    simpa only [shift,Function.update_idem,Function.update_eq_self,Prod.mk.eta] using hh.symm

def interval (S : ∀ a, L a ≃o L a) (a : T) (x : System B L) :
    Set.Ioo (S a (x.2 a)) (x.2 a) ≃ {y // At (sandwich S) a x y} where
  toFun v := ⟨(x.1,Function.update x.2 a v.val),v.val,v.property,rfl⟩
  invFun y := ⟨y.val.2 a,by
    obtain ⟨v,hv,he⟩ := y.property
    simp only [he,Function.update_self]
    exact hv⟩
  left_inv v := Subtype.ext (Function.update_self _ _ _)
  right_inv y := by
    obtain ⟨v,hv,he⟩ := y.property
    apply Subtype.ext
    change (x.1,Function.update x.2 a (y.val.2 a)) = y.val
    simp only [he,Function.update_self]

end Replacement

namespace RationalFrames

variable {T U W O J : Type*} [AddCommGroup T] [AddAction T O] [DecidableEq T]
  {q : ℕ} {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]
  {ι : J ↪ O} {source : U → W} {upper : T → W → Fin (q+1) → O}
  {lower : T → Twist.Seen T ι → Fin (q+1) → U}
  (P : RationalFrames q G X Y ι source upper lower)

/-- Use the same local strict interval to express both orientations.
The odd class of the normalized lower endpoint is recorded at the
degree-one reference line. -/
def latticePatches {B Z : Type} {L : T → Type} [∀ a, PartialOrder (L a)]
    (S : ∀ a, L a ≃o L a)
    (top : Y → Replacement.System B L) (mid : X ↪ Replacement.System B L)
    (bot : Z → Replacement.System B L) (shift : T → Y ≃ Z) (norm : Z → O)
    (localize : ∀ a y, bot (shift a y) = Replacement.shift S a (top y))
    (normalized : ∀ a y, P.odd y = a +ᵥ norm (shift a y))
    (adjacent : ∀ a x y, P.adjacent a x y ↔
      Replacement.At (Replacement.sandwich S) a (top y) (mid x))
    (directions : ∀ a z, Fin (q+1) ≃
      Set.Ioo (S a ((top (P.repO z)).2 a)) ((top (P.repO z)).2 a)) : P.Patches where
  B := B
  L := L
  Z := Z
  low := Replacement.sandwich S
  top := top
  mid := mid
  bot := bot
  shift := shift
  twist a b y := by
    rw [normalized b,normalized a ((shift a).symm _),Equiv.apply_symm_apply,
      ← add_vadd,sub_add_cancel]
  first := adjacent
  second a x y := by
    rw [adjacent,localize,Replacement.reverse]
  retain a z w hw := by
    let E := (directions a z).trans (Replacement.interval S a (top (P.repO z)))
    let f : Fin (q+1) → {y // Replacement.At (Replacement.sandwich S) a
        (top (P.repO z)) y} := fun i =>
      ⟨mid (P.down a z i).val,(adjacent _ _ _).mp (P.down a z i).property⟩
    have hi : Function.Injective f := by
      intro i j he
      have hm := congrArg Subtype.val he
      exact (P.down a z).injective (Subtype.ext (mid.injective hm))
    have hs := (Finite.injective_iff_bijective.mp (E.symm.injective.comp hi)).2
    obtain ⟨i,he⟩ := hs (E.symm ⟨w,hw⟩)
    exact ⟨(P.down a z i).val,congrArg Subtype.val (E.symm.injective he)⟩

end RationalFrames

namespace LatticeDirections

variable {R N k : Type*} [Ring R] [Field k] [Fintype k] [AddCommGroup N] [Module R N]
  {φ : R →+* k} [RingHomSurjective φ] {q : ℕ}

/-- The order condition on the lower directions follows from ordinary
semilinear reduction in a frame of the upper lattice. -/
def interval (M : Submodule R N) (π : M →ₛₗ[φ] k × k) (hπ : Function.Surjective π)
    (hk : Fintype.card k = q) {A : Submodule R N} (hA : A = π.ker.map M.subtype) :
    Fin (q+1) ≃ Set.Ioo A M := by
  subst A
  exact (finiteDirections π hπ hk).trans (ambient M π)

end LatticeDirections
end BinaryCircle
