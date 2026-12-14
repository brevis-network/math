import BinaryCircle.BoundaryRank
import BinaryCircle.Rigid

/-!
# Rational directions as normalized column vectors

The same representatives are used by the determinant and the projective
kernel calculations. Restriction to any subspace gives a bijection, so
the count includes the zero subspace, a line, and the entire plane.
-/

noncomputable section

namespace BinaryCircle

open Projectivization

variable {F : Type*} [Field F]

/-- The finite representative is (a,1) and infinity is (1,0). -/
abbrev vec : Option F → F × F := Rank.vec

namespace Boundary

variable (P : Submodule F (F × F))

private def member (a : {x : Option F // vec x ∈ P}) : P := ⟨vec a.val,a.property⟩

private theorem member_ne (a : {x : Option F // vec x ∈ P}) : member P a ≠ 0 :=
  fun h => Rank.vec_ne a.val (congrArg Subtype.val h)

private def point (a : {x : Option F // vec x ∈ P}) : Projectivization F P :=
  Projectivization.mk F (member P a) (member_ne P a)

private theorem point_injective : Function.Injective (point P) := by
  intro x y he
  obtain ⟨t,ht⟩ := (mk_eq_mk_iff' F _ _ (member_ne P x) (member_ne P y)).mp he
  have hv : t • Rank.vec y.val = Rank.vec x.val := congrArg Subtype.val ht
  apply Subtype.ext
  apply Rank.row_unique (Rank.vec_ne x.val) (Rank.row_vec _)
  rw [← hv,map_smul,Rank.row_vec,smul_zero]

private theorem point_surjective : Function.Surjective (point P) := by
  intro p
  have hn : p.rep.val ≠ 0 := fun h => p.rep_nonzero (Subtype.ext h)
  obtain ⟨x,hx⟩ := Rank.row_exists p.rep.val
  obtain ⟨t,ht⟩ := Rank.row_zero x _ hx
  have ht₀ : t ≠ 0 := by
    intro hz
    exact hn (by rw [ht,hz,zero_smul])
  have hxP : vec x ∈ P := by
    have h := P.smul_mem t⁻¹ p.rep.property
    rwa [ht,inv_smul_smul₀ ht₀] at h
  let a : {x : Option F // vec x ∈ P} := ⟨x,hxP⟩
  refine ⟨a,?_⟩
  apply Eq.trans _ (mk_rep p)
  symm
  exact (mk_eq_mk_iff' F _ _ p.rep_nonzero (member_ne P a)).mpr ⟨t,Subtype.ext ht.symm⟩

/-- Normalized directions lying in P parametrize its projective space. -/
def directions : {x : Option F // vec x ∈ P} ≃ Projectivization F P :=
  Equiv.ofBijective (point P) ⟨point_injective P,point_surjective P⟩

/-- Count the projective kernel by enumerating the finite directions
and infinity. No assumption on the rank is required. -/
theorem lines_eq {V : Type*} [AddCommGroup V] [Module F V] [Fintype F] [DecidableEq V]
    (f : F × F →ₗ[F] V) :
    lines f = (Finset.univ.filter fun a : Option F => f (vec a) = 0).card := by
  rw [lines,← Nat.card_congr (directions f.ker)]
  change Nat.card {a : Option F // f (vec a)=0} = _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

end Boundary

end BinaryCircle
