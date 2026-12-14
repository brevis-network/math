import BinaryCircle.FlagLattices

/-!
# Directions at a lattice of rank two

For a surjective semilinear reduction onto a two-dimensional residue
space, the strict intermediate submodules between its kernel and the
full lattice are indexed by the affine line and infinity. The coordinates
are those of the scalar row used for the geometric evaluations.
-/

noncomputable section

namespace BinaryCircle.LatticeDirections

open Module Rank

variable {k : Type*} [Field k]

abbrev Line (k : Type*) [Field k] :=
  {L : Submodule k (k × k) // ⊥ < L ∧ L < ⊤}

def line (x : Option k) : Line k := by
  refine ⟨(row x).ker,bot_lt_iff_ne_bot.mpr ?_,lt_top_iff_ne_top.mpr ?_⟩
  · exact (Submodule.ne_bot_iff _).mpr ⟨vec x,LinearMap.mem_ker.mpr (row_vec x),vec_ne x⟩
  · intro h
    have hv (v : k × k) : row x v = 0 := by
      apply LinearMap.mem_ker.mp
      rw [h]
      exact Submodule.mem_top
    cases x with
    | none => exact one_ne_zero (hv (0,1))
    | some a => simpa using hv (1,0)

theorem line_mem {x : Option k} {v : k × k} : v ∈ (line x).val ↔ row x v = 0 := Iff.rfl

theorem line_injective : Function.Injective (line (k:=k)) := by
  intro x y h
  apply row_unique (vec_ne x) (row_vec x)
  rw [← line_mem,← h,line_mem,row_vec]

theorem line_surjective : Function.Surjective (line (k:=k)) := by
  intro L
  obtain ⟨v,hv,hv'⟩ := (Submodule.ne_bot_iff _).mp L.property.1.ne.symm
  obtain ⟨x,hx⟩ := row_exists v
  have h : (line x).val ⊓ L.val ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨v,⟨line_mem.mpr hx,hv⟩,hv'⟩
  have hn := mt Submodule.finrank_eq_zero.mp h
  have h₁ := Submodule.finrank_lt (line x).property.2.ne
  have h₂ := Submodule.finrank_lt L.property.2.ne
  rw [plane_dim] at h₁ h₂
  exact ⟨x,Subtype.ext ((Submodule.eq_of_le_of_finrank_le inf_le_left
    (show finrank k (line x).val ≤ finrank k ↥((line x).val ⊓ L.val) by omega)).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)))⟩

def lines (k : Type*) [Field k] : Option k ≃ Line k :=
  Equiv.ofBijective line ⟨line_injective,line_surjective⟩

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {φ : R →+* k} [RingHomSurjective φ] (π : M →ₛₗ[φ] k × k)
  (hπ : Function.Surjective π)

abbrev Intermediate (π : M →ₛₗ[φ] k × k) :=
  {P : Submodule R M // π.ker < P ∧ P < ⊤}

/-- Submodule correspondence on the open interval. -/
def preimage (hπ : Function.Surjective π) : Line k ≃ Intermediate π where
  toFun L := ⟨L.val.comap π,by
    have hs := Submodule.comap_strictMono_of_surjective hπ
    exact ⟨by simpa only [Submodule.comap_bot] using hs L.property.1,
      by simpa only [Submodule.comap_top] using hs L.property.2⟩⟩
  invFun P := ⟨P.val.map π,by
    have he : (P.val.map π).comap π = P.val := by
      rw [Submodule.comap_map_eq,sup_eq_left.mpr P.property.1.le]
    refine ⟨bot_lt_iff_ne_bot.mpr ?_,lt_top_iff_ne_top.mpr ?_⟩
    · intro h
      rw [h,Submodule.comap_bot] at he
      exact P.property.1.ne he
    · intro h
      rw [h,Submodule.comap_top] at he
      exact P.property.2.ne he.symm⟩
  left_inv L := Subtype.ext (Submodule.map_comap_eq_of_surjective hπ _)
  right_inv P := Subtype.ext ((Submodule.comap_map_eq π P.val).trans
    (sup_eq_left.mpr P.property.1.le))

/-- The field can be infinite. No count is needed to prove bijectivity. -/
def directions (hπ : Function.Surjective π) : Option k ≃ Intermediate π :=
  (lines k).trans (preimage π hπ)

theorem mem_direction (x : Option k) (v : M) :
    v ∈ (directions π hπ x).val ↔ row x (π v) = 0 := Iff.rfl

def finiteDirections [Fintype k] {q : ℕ} (hπ : Function.Surjective π)
    (hk : Fintype.card k = q) : Fin (q+1) ≃ Intermediate π :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_option,hk] :
    Fintype.card (Option k) = q+1)).symm.trans (directions π hπ)

end BinaryCircle.LatticeDirections
