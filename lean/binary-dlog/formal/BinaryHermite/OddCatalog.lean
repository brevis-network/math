import BinaryHermite.OddChains

/-!
# Orbit labels for the odd comparison

The odd columns can be taken to be precisely the twist orbits meeting
the prescribed finite support. The ambient type need not be finite.
The reverse row uses every class in such an orbit, with duplicates
removed. The final construction supplies the per-direction orbit
counts directly from finite group actions.
-/

namespace BinaryHermite.OddHecke

namespace Twist

variable (T : Type*) {O J : Type*} [AddCommGroup T] [AddAction T O]

def key (y : O) : Quotient (AddAction.orbitRel T O) :=
  Quotient.mk _ y

theorem key_eq {y z : O} : key T y = key T z ↔ ∃ t : T, y = t +ᵥ z := by
  rw [key,key,Quotient.eq,AddAction.orbitRel_apply,AddAction.mem_orbit_iff]
  exact exists_congr fun _ => eq_comm

/-- The occupied orbit labels of the finite support. -/
abbrev Label (ι : J ↪ O) := Set.range (fun i => key T (ι i))

variable (ι : J ↪ O)

theorem cardinal [Finite J] : Nat.card (Label T ι) ≤ Nat.card J :=
  Nat.card_le_card_of_surjective (Set.rangeFactorization (fun i => key T (ι i)))
    Set.rangeFactorization_surjective

private noncomputable def tagOf (k : Quotient (AddAction.orbitRel T O)) :
    Option (Label T ι) := by
  classical
  exact if h : k ∈ Label T ι then some ⟨k,h⟩ else none

/-- Return the label for an occupied orbit and the empty tag
for an orbit disjoint from the support. -/
noncomputable def tag (y : O) : Option (Label T ι) :=
  tagOf T ι (key T y)

theorem tag_iff {y : O} {g : Label T ι} :
    tag T ι y = some g ↔ key T y = g.val := by
  unfold tag tagOf
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun h' => congrArg Subtype.val h',fun h' => Subtype.ext h'⟩
  next h =>
    constructor
    · intro h'
      cases h'
    · intro he
      exact (h (he.symm ▸ g.property)).elim

noncomputable def catalog : Catalog T (Label T ι) ι where
  tag := tag T ι
  rep g := ι g.property.choose
  outside y h := by
    rintro ⟨j,rfl⟩
    have he : tag T ι (ι j) = some ⟨key T (ι j),j,rfl⟩ := (tag_iff T ι).mpr rfl
    rw [he] at h
    cases h
  orbit y g hg := by
    apply (key_eq T).mp
    exact ((tag_iff T ι).mp hg).trans g.property.choose_spec.symm

theorem invariant (t : T) (y : O) :
    (catalog T ι).tag (t +ᵥ y) = (catalog T ι).tag y := by
  change tag T ι (t +ᵥ y) = tag T ι y
  have he : key T (t +ᵥ y) = key T y := (key_eq T).mpr ⟨t,rfl⟩
  exact congrArg (tagOf T ι) he

/-- The union of the twist orbits that meet the finite support. -/
abbrev Seen := {y : O // ∃ g, (catalog T ι).tag y = some g}

noncomputable def cover (p : T × J) : Seen T ι :=
  ⟨p.1 +ᵥ ι p.2,⟨⟨key T (ι p.2),p.2,rfl⟩,by
    rw [invariant]
    exact (tag_iff T ι).mpr rfl⟩⟩

theorem cover_surjective : Function.Surjective (cover T ι) := by
  intro y
  obtain ⟨g,hg⟩ := y.property
  obtain ⟨t,ht⟩ := (catalog T ι).orbit _ g hg
  exact ⟨(t,g.property.choose),Subtype.ext ht.symm⟩

instance [Finite T] [Finite J] : Finite (Seen T ι) :=
  Finite.of_surjective _ (cover_surjective T ι)

theorem seen_cardinal [Finite T] [Finite J] :
    Nat.card (Seen T ι) ≤ Nat.card T * Nat.card J := by
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_surjective _ (cover_surjective T ι)

variable [Fintype T] [DecidableEq O]

/-- Each actual twist occurs once, even when its stabilizer is nontrivial. -/
noncomputable def members (g : Label T ι) : Finset O :=
  Finset.univ.image fun t : T => t +ᵥ (catalog T ι).rep g

theorem mem_members {g : Label T ι} {y : O} :
    y ∈ members T ι g ↔ (catalog T ι).tag y = some g := by
  constructor
  · intro hy
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy
    rw [invariant]
    exact (tag_iff T ι).mpr g.property.choose_spec
  · intro hy
    obtain ⟨t,ht⟩ := (catalog T ι).orbit y g hy
    exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,ht.symm⟩

/-- Reverse directions need only be indexed over the occupied orbits. -/
noncomputable def present (g : Label T ι) : Finset (Seen T ι) :=
  (members T ι g).attach.map
    ⟨fun y : members T ι g => ⟨y.val,⟨g,(mem_members T ι).mp y.property⟩⟩,
      by intro x y he; have heval := congrArg (fun z : Seen T ι => z.val) he; exact Subtype.ext heval⟩

theorem mem_present {g : Label T ι} {y : Seen T ι} :
    y ∈ present T ι g ↔ (catalog T ι).tag y.val = some g := by
  unfold present
  constructor
  · intro hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
    exact (mem_members T ι).mp z.property
  · intro hy
    exact Finset.mem_map.mpr ⟨⟨y.val,(mem_members T ι).mpr hy⟩,Finset.mem_attach _ _,rfl⟩

theorem exists_present {g : Label T ι} {y : O}
    (hy : (catalog T ι).tag y = some g) :
    ∃ z ∈ present T ι g, z.val = y :=
  ⟨⟨y,g,hy⟩,(mem_present T ι).mpr hy,rfl⟩

end Twist

section Actions

open MulAction

variable {U C R : Type*} [Fintype U] [DecidableEq C] [CommRing R]

/-- A finite action with specified orbit labels supplies exactly the
orbit-size requirement of one orientation of the reversal datum. -/
noncomputable def DirectionOrbits.of_action (G : Type*) [Group G] [Fintype G] [MulAction G U]
    (p : U → C) (hp : Function.Surjective p)
    (ho : ∀ x y, p y = p x ↔ y ∈ MulAction.orbit G x) (stab : C → ℕ)
    (hs : ∀ x, stab (p x) = Nat.card (stabilizer G x))
    (w : U → R) (hu : IsUnit (Fintype.card G:R))
    (hw : ∀ x, (Fintype.card G:R) * w x = 1) :
    DirectionOrbits C w stab where
  orbit := p
  aut _ := Fintype.card G
  unit _ := hu
  weight := hw
  count z := by
    classical
    obtain ⟨x,rfl⟩ := hp z
    have hc : (Finset.univ.filter fun y => p y = p x).card =
        Fintype.card (MulAction.orbit G x) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.setCongr (Set.ext (ho x)))
    rw [hs,hc,Nat.card_eq_fintype_card,card_orbit_mul_card_stabilizer_eq_card_group]

end Actions
end BinaryHermite.OddHecke
