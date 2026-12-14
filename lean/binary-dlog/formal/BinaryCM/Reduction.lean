import BinaryCM.ReduceGroup
import BinaryCM.Special
import BinaryCM.Frob

/-!
# The reduced cyclic subgroup in Frobenius-fixed coordinates

The identities are reduced as identities of normalized homogeneous
pairs. Constancy of the reduced denominator then determines the
Frobenius action on the translated x-coordinate.
-/

noncomputable section
namespace BinaryCM

open IsLocalRing

theorem reduction {R : ValuationSubring ℂ}
    [DecidableEq (ResidueField R)] [CharP (ResidueField R) 2]
    {e m : ℕ} {a μ ν : R} {F G : Pair ℂ}
    (he : 0 < e) (hm : 1 < m)
    (ha : (residue R a)^3 ≠ 1) (hμ : residue R μ = 0) (hν : residue R ν = 1)
    (hf : F.Good (2^e) ((μ:ℂ)^2)) (hg : G.Good (2^e) ((ν:ℂ)^2))
    (cf : F.Commutes (2^e) (a:ℂ)) (cg : G.Commutes (2^e) (a:ℂ))
    (cop : G.Composes F e (a:ℂ)) (hfix : FixedGroup (a:ℂ) m F) :
    let b := residue R a
    b ≠ 0 ∧ ∃ P : (model b).toAffine.Point, addOrderOf P = m ∧
       ((b^3 + 1) / b^12)^(2^e) = (b^3 + 1) / b^12 ∧
       ((xcoord P + 1/b) / b^2)^(2^e) = (xcoord P + 1/b) / b^2 := by
  have := residueField_infinite R
  obtain ⟨U,V,hU,hu,fu,gv,cu,cv⟩ := Transfer.maps_down ha hμ hν hf hg cf cg cop
  rw [← hU] at hfix
  have hμ' : residue R (μ^2) = 0 := by rw [map_pow, hμ, zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨P, hp, hx⟩ := fixed_group_reduces hm ha hu hμ' hfix
  obtain ⟨hb,c,hc,hd⟩ := Pair.special he fu gv cv
  obtain ⟨hB,hX⟩ := Pair.frob_fixed fu cu hd hc hb ha he
  exact ⟨hb,P,hp,hB,hX _ hx⟩

end BinaryCM

