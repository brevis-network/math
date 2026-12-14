import BinaryCircle.LatticeDirections

/-!
# Changing only the distinguished lattice

An ambient lattice system splits into its components away from the
chosen place and the submodule at that place. If the two bounding
systems agree away from the place, every intermediate system does too.
With the local reduction map this constructs the enumeration used in
the direction field of the flag atlas.
-/

noncomputable section

namespace BinaryCircle

namespace LatticeDirections

variable {A B : Type*} [PartialOrder A] [PartialOrder B]

/-- Intervals with a common component can be read in the other component. -/
def fixed (a : A) (b c : B) : Set.Ioo b c ≃ Set.Ioo (a,b) (a,c) where
  toFun y := ⟨(a,y.val),⟨⟨⟨le_rfl,y.property.1.le⟩,fun h => y.property.1.not_ge h.2⟩,
    ⟨⟨le_rfl,y.property.2.le⟩,fun h => y.property.2.not_ge h.2⟩⟩⟩
  invFun z := by
    have he : z.val.1 = a := le_antisymm z.property.2.le.1 z.property.1.le.1
    refine ⟨z.val.2,⟨lt_of_le_not_ge z.property.1.le.2 ?_,lt_of_le_not_ge z.property.2.le.2 ?_⟩⟩
    · exact fun h => z.property.1.not_ge ⟨he.le,h⟩
    · exact fun h => z.property.2.not_ge ⟨he.ge,h⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext
    (le_antisymm z.property.1.le.1 z.property.2.le.1) rfl)

variable {R N k : Type*} [Ring R] [Field k] [AddCommGroup N] [Module R N]
  {φ : R →+* k} [RingHomSurjective φ] (M : Submodule R N)
  (π : M →ₛₗ[φ] k × k)

/-- Return from submodules of the upper lattice to submodules of the
ambient vector space. -/
def ambient : Intermediate π ≃ Set.Ioo (π.ker.map M.subtype) M where
  toFun Q := ⟨Q.val.map M.subtype,by
    have hs := Submodule.map_strictMono_of_injective M.subtype_injective
    exact ⟨hs Q.property.1,by simpa only [Submodule.map_subtype_top] using hs Q.property.2⟩⟩
  invFun L := ⟨L.val.comap M.subtype,by
    rw [← Submodule.map_lt_map_iff_of_injective M.subtype_injective,
      ← Submodule.map_lt_map_iff_of_injective M.subtype_injective
        (p:=L.val.comap M.subtype) (q:=⊤),Submodule.map_subtype_top,
      Submodule.map_comap_subtype,inf_eq_right.mpr L.property.2.le]
    exact L.property⟩
  left_inv Q := Subtype.ext (Submodule.comap_map_eq_of_injective M.subtype_injective _)
  right_inv L := Subtype.ext ((Submodule.map_comap_subtype _ _).trans
    (inf_eq_right.mpr L.property.2.le))

def patched (a : A) (hπ : Function.Surjective π) :
    Option k ≃ Set.Ioo (a,π.ker.map M.subtype) (a,M) :=
  ((directions π hπ).trans (ambient M π)).trans (fixed a _ _)

theorem patched_apply (a : A) (hπ : Function.Surjective π) (x : Option k) :
    (patched M π a hπ x).val =
      (a,(((Rank.row x).ker.comap π).map M.subtype)) := rfl

end LatticeDirections

namespace FlagLattices

variable {G X Y A k R N : Type*} [Group G] [MulAction G X] [PartialOrder Y] [MulAction G Y]
  (P : FlagLattices G X Y) (x : X) [PartialOrder A]
  [Field k] [Ring R] [AddCommGroup N] [Module R N] {φ : R →+* k} [RingHomSurjective φ]

/-- It is enough that all strict intermediate lattices at this vertex
are among the objects selected for the atlas. -/
def occupied {B : Type*} [PartialOrder B] (e : Y ≃o B) (a b : B)
    (ha : e (P.low (P.lattice x)) = a) (hb : e (P.high (P.lattice x)) = b)
    (hc : ∀ y ∈ Set.Ioo (P.low (P.lattice x)) (P.high (P.lattice x)), y ∈ Set.range P.lattice) :
    {y : X // P.Between x y} ≃ Set.Ioo a b := by
  subst a b
  let f : {y : X // P.Between x y} → Set.Ioo (e (P.low (P.lattice x)))
      (e (P.high (P.lattice x))) :=
    fun y => ⟨e (P.lattice y.val),e.strictMono y.property.1,e.strictMono y.property.2⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro y z h
    exact Subtype.ext (P.lattice.injective (e.injective (congrArg Subtype.val h)))
  · intro w
    have hm : e.symm w.val ∈ Set.Ioo (P.low (P.lattice x)) (P.high (P.lattice x)) := by
      exact ⟨by simpa using e.symm.strictMono w.property.1,
        by simpa using e.symm.strictMono w.property.2⟩
    obtain ⟨y,hy⟩ := hc _ hm
    refine ⟨⟨y,by rw [Between,hy]; exact hm⟩,?_⟩
    apply Subtype.ext
    exact (congrArg e hy).trans (e.apply_symm_apply w.val)

theorem occupied_symm_apply {B : Type*} [PartialOrder B] (e : Y ≃o B) (a b : B)
    (ha : e (P.low (P.lattice x)) = a) (hb : e (P.high (P.lattice x)) = b)
    (hc : ∀ y ∈ Set.Ioo (P.low (P.lattice x)) (P.high (P.lattice x)), y ∈ Set.range P.lattice)
    (t : Set.Ioo a b) :
    e (P.lattice ((P.occupied x e a b ha hb hc).symm t).val) = t.val := by
  subst a b
  have h := congrArg Subtype.val ((P.occupied x e _ _ rfl rfl hc).apply_symm_apply t)
  exact h

/-- With local coordinates, the whole fiber of the forgetting map
is indexed by the residue field together with infinity. -/
def flagDirections (e : Y ≃o A × Submodule R N)
    (a : A) (M : Submodule R N) (π : M →ₛₗ[φ] k × k) (hπ : Function.Surjective π)
    (ha : e (P.low (P.lattice x)) = (a,π.ker.map M.subtype))
    (hb : e (P.high (P.lattice x)) = (a,M))
    (hc : ∀ y ∈ Set.Ioo (P.low (P.lattice x)) (P.high (P.lattice x)), y ∈ Set.range P.lattice) :
    Option k ≃ {z : P.pairs // z.val.1 = x} :=
  ((LatticeDirections.patched M π a hπ).trans
    (P.occupied x e _ _ ha hb hc).symm).trans (P.directions x)

theorem flagDirections_apply (e : Y ≃o A × Submodule R N)
    (a : A) (M : Submodule R N) (π : M →ₛₗ[φ] k × k) (hπ : Function.Surjective π)
    (ha : e (P.low (P.lattice x)) = (a,π.ker.map M.subtype))
    (hb : e (P.high (P.lattice x)) = (a,M))
    (hc : ∀ y ∈ Set.Ioo (P.low (P.lattice x)) (P.high (P.lattice x)), y ∈ Set.range P.lattice)
    (d : Option k) :
    e (P.lattice (P.flagDirections x e a M π hπ ha hb hc d).val.val.2) =
      (a,((Rank.row d).ker.comap π).map M.subtype) := by
  exact P.occupied_symm_apply x e _ _ ha hb hc (LatticeDirections.patched M π a hπ d)

/-- In the chosen trivialization the new lattice consists exactly of
the sections whose evaluation lies on the specified residue line. -/
theorem mem_flagDirection (e : Y ≃o A × Submodule R N)
    (a : A) (M : Submodule R N) (π : M →ₛₗ[φ] k × k) (hπ : Function.Surjective π)
    (ha : e (P.low (P.lattice x)) = (a,π.ker.map M.subtype))
    (hb : e (P.high (P.lattice x)) = (a,M))
    (hc : ∀ y ∈ Set.Ioo (P.low (P.lattice x)) (P.high (P.lattice x)), y ∈ Set.range P.lattice)
    (d : Option k) (v : M) :
    v.val ∈ (e (P.lattice (P.flagDirections x e a M π hπ ha hb hc d).val.val.2)).2 ↔
      Rank.row d (π v) = 0 := by
  rw [P.flagDirections_apply x e a M π hπ ha hb hc d]
  change v ∈ (((Rank.row d).ker.comap π).map M.subtype).comap M.subtype ↔ _
  rw [Submodule.comap_map_eq_of_injective M.subtype_injective]
  exact Iff.rfl

end FlagLattices
end BinaryCircle
