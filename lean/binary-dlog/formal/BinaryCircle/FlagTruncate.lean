import BinaryCircle.FlagAtlas

/-!
# Finite restriction of an atlas of all geometric flag classes

A source can have a nonconstant Hom profile only in one of the three
listed families. Every flag above such a source occurs in its finite
direction list by orbit-stabilizer. Adjoining finitely many specified
flags and their reversals therefore suffices.
-/

noncomputable section

namespace BinaryCircle.FlagAtlas

open BinaryHermite.OddHecke

variable {q : ℕ} {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  {σ : Γ →+ Γ} {A : Γ} {V U k : Type} [DecidableEq U] [Field k]
  (P : FlagAtlas q σ A V U k)

/-- Every possible nonconstant vertex belongs to these finite families. -/
def core : Set V :=
  Set.range P.shape.split ∪ Set.range P.shape.jordan ∪ Set.range P.shape.pair

def Active (v : V) : Prop :=
  ¬∃ r, ∀ t ∈ normFiber σ (P.shape.det v), P.shape.m v t = r

theorem core_finite : P.core.Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)

theorem mem_core {v : V} (hv : P.Active v) : v ∈ P.core := by
  rcases P.shape.cover v with h|⟨t,_,ht⟩|⟨t,_,ht⟩|⟨t,_,ht⟩
  · exact (hv h).elim
  · exact Or.inl (Or.inl ⟨t,ht⟩)
  · exact Or.inl (Or.inr ⟨t,ht⟩)
  · exact Or.inr ⟨t,ht⟩

theorem active_finite : {v | P.Active v}.Finite :=
  P.core_finite.subset fun _ h => P.mem_core h

theorem aut_pos (hq : 1 < q) {v : V} (hv : P.Active v) : 0 < P.aut v := by
  have h₁ : 0 < q-1 := by omega
  have h₂ : 0 < q^2-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide) hq)
  rcases P.shape.cover v with h|⟨t,ht,rfl⟩|⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
  · exact (hv h).elim
  · rw [P.split _ ht]; positivity
  · rw [P.jordan _ ht]; positivity
  · rw [P.pair _ ht]; exact h₂

/-- Recover the full fiber from the finite direction list. -/
theorem fiber_finite (hq : 1 < q) {v : V} (hv : P.Active v) :
    {e | P.src e = v}.Finite := by
  obtain ⟨r,_,_,hc,_⟩ := P.directions v hv
  refine (Set.finite_range r).subset ?_
  intro e he
  have h := P.aut_pos hq hv
  rw [← hc e he] at h
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_right h)
  exact ⟨i,(Finset.mem_filter.mp hi).2⟩

def activeFlags : Set U := {e | P.Active (P.src e)}

theorem activeFlags_finite (hq : 1 < q) : P.activeFlags.Finite := by
  have hf := P.active_finite.biUnion (fun v hv => P.fiber_finite hq hv)
  exact hf.subset fun e he => Set.mem_biUnion he (show P.src e = P.src e from rfl)

variable (Z : Set U)

/-- An arbitrary extra list and its reversals include all requested
lower neighbors, whether their profile is constant or not. -/
def kept : Set U := (P.activeFlags ∪ Z) ∪ P.flip '' (P.activeFlags ∪ Z)

theorem kept_finite (hq : 1 < q) (hz : Z.Finite) : (P.kept Z).Finite := by
  have h := (P.activeFlags_finite hq).union hz
  exact h.union (h.image P.flip)

theorem keep {e : U} (he : e ∈ Z) : e ∈ P.kept Z := Or.inl (Or.inr he)

theorem keep_fiber {e : U} (he : P.Active (P.src e)) : e ∈ P.kept Z :=
  Or.inl (Or.inl he)

theorem keep_flip {e : U} (he : e ∈ P.kept Z) : P.flip e ∈ P.kept Z := by
  rcases he with h|⟨u,hu,rfl⟩
  · exact Or.inr ⟨e,h,rfl⟩
  · rw [P.invol]
    exact Or.inl hu

def vertices : Set V := P.core ∪ P.src '' P.kept Z

theorem vertices_finite (hq : 1 < q) (hz : Z.Finite) : (P.vertices Z).Finite :=
  P.core_finite.union ((P.kept_finite Z hq hz).image P.src)

def source (e : P.kept Z) : P.vertices Z := ⟨P.src e,Or.inr ⟨e,e.property,rfl⟩⟩

def restrictedFlip : P.kept Z ≃ P.kept Z where
  toFun e := ⟨P.flip e,P.keep_flip Z e.property⟩
  invFun e := ⟨P.flip e,P.keep_flip Z e.property⟩
  left_inv e := Subtype.ext (P.invol e)
  right_inv e := Subtype.ext (P.invol e)


def restrictedShape : Shape σ (P.vertices Z) where
  invol := P.shape.invol
  det v := P.shape.det v
  m v := P.shape.m v
  split t := ⟨P.shape.split t,Or.inl (Or.inl (Or.inl ⟨t,rfl⟩))⟩
  jordan t := ⟨P.shape.jordan t,Or.inl (Or.inl (Or.inr ⟨t,rfl⟩))⟩
  pair t := ⟨P.shape.pair t,Or.inl (Or.inr ⟨t,rfl⟩)⟩
  split_inj _ hx _ hy he := P.shape.split_inj hx hy (congrArg Subtype.val he)
  jordan_inj _ hx _ hy he := P.shape.jordan_inj hx hy (congrArg Subtype.val he)
  pair_iff x hx y hy := Subtype.ext_iff.trans (P.shape.pair_iff x hx y hy)
  distinct x hx y hy he := P.shape.distinct x hx y hy (congrArg Subtype.val he)
  separate x hx y hy :=
    ⟨fun he => (P.shape.separate x hx y hy).1 (congrArg Subtype.val he),
      fun he => (P.shape.separate x hx y hy).2 (congrArg Subtype.val he)⟩
  cover v := by
    rcases P.shape.cover v with h|⟨t,ht,he⟩|⟨t,ht,he⟩|⟨t,ht,he⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨t,ht,Subtype.ext he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨t,ht,Subtype.ext he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t,ht,Subtype.ext he⟩))
  split_dim := P.shape.split_dim
  jordan_dim := P.shape.jordan_dim
  pair_dim := P.shape.pair_dim

/-- Restriction does not alter a single local fiber needed in computing
the norm, or either endpoint of any retained flag. -/
def restrict : FlagAtlas q σ A (P.vertices Z) (P.kept Z) k where
  shape := P.restrictedShape Z
  aut v := P.aut v
  split := P.split
  jordan := P.jordan
  pair := P.pair
  stabilizer e := P.stabilizer e
  src := P.source Z
  flip := P.restrictedFlip Z
  invol e := Subtype.ext (P.invol e)
  reverse e := P.reverse e
  ρ := P.ρ
  injective := P.injective
  rational := P.rational
  ρ₂ := P.ρ₂
  injective₂ := P.injective₂
  quadratic := P.quadratic
  directions v hv := by
    obtain ⟨r,W,hs,hc,hf,hW⟩ := P.directions v hv
    let r' (i : Fin (q^2+1)) : P.kept Z :=
      ⟨r i,P.keep_fiber Z (by rw [hs]; exact hv)⟩
    refine ⟨r',W,fun i => Subtype.ext (hs i),?_,hf,hW⟩
    intro e he
    have he' : P.src e = v.val := congrArg Subtype.val he
    have h : (Finset.univ.filter fun i => r' i = e) =
        (Finset.univ.filter fun i => r i = e.val) := by
      ext i
      simp only [Finset.mem_filter,Subtype.ext_iff]
      rfl
    rw [h]
    exact hc _ he'

/-- A rational row recorded on the retained flags has its original
two evaluation models. -/
theorem restrict_rational (r : Fin (q+1) → P.kept Z)
    (hr : P.Rational (fun i => (r i).val)) : (P.restrict Z).Rational r := hr

end BinaryCircle.FlagAtlas
