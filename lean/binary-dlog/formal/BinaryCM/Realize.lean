import BinaryCM.Analytic
import BinaryCM.BadCycle
import BinaryCM.Chain
import BinaryCM.Descend
import BinaryCM.Lattice
import BinaryCM.Reduction
import BinaryCM.RootsChoice

/-!
# Cyclic ordinary curves in the interval used by the algorithm

We construct a complex lattice with a point of order m fixed by one of the
two conjugate multiplications of norm q. The cyclic chain of index-two
lattices gives good reduction at two. The reduced horizontal map fixes the
translated x-coordinate under q-power Frobenius. After an affine shear,
the resulting cyclic group descends to the given finite field.
-/
noncomputable section
namespace BinaryCM

open IsLocalRing BinarySecant

theorem point_at_above {k : Type*} [Field k] [Fintype k] [DecidableEq k] [CharP k 2]
    {m : ℕ} (hm : Nat.card k < m)
    (ht : Odd ((Nat.card k:ℤ)+1-(m:ℤ)))
    (hlt : ((Nat.card k:ℤ)+1-(m:ℤ))^2 < (Nat.card k:ℤ)) :
    PointAt k m m := by
  classical
  obtain ⟨e, _, hq⟩ := FiniteField.card k 2
  have hcard : Nat.card k = 2 ^ (e:ℕ) := Nat.card_eq_fintype_card.trans hq
  have hcard' : (Nat.card k:ℤ) = (2:ℤ)^(e:ℕ) := by exact_mod_cast hcard
  have hm1 : 1 < m := lt_trans (by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card) hm
  let t := (Nat.card k:ℤ)+1-(m:ℤ)
  have ht' : t^2 < (2:ℤ)^(e:ℕ) := hlt.trans_eq hcard'
  have hme : (m:ℤ) = (2:ℤ)^(e:ℕ)+1-t := by rw [← hcard']; unfold t; omega
  obtain ⟨R,hR⟩ := exists_place
  have := residueField_isAlgClosed R
  obtain ⟨μ,ν,hr,hμ,hν⟩ := exists_roots R e.pos ht ht'
  obtain ⟨L,z,⟨pμ⟩,⟨pν⟩,hz⟩ := hr.paths hme (by omega)
  have hj := (pμ.closed e.pos).mem_valuationSubring R
  obtain ⟨a,ha,ha3,haE,_,φ,l,b,hl,hφ⟩ := goodModel R L hj
  obtain ⟨F,G,hf,hg,cf,cg,cop,fix⟩ :=
    exists_analytic e.pos (by omega : 0 < m) hr.mul pμ pν hz ha φ l b hl hφ
  obtain ⟨hb,P,ho,hB,hX⟩ := reduction e.pos hm1 ha3 hμ hν hf hg cf cg cop fix
  rw [← hcard] at hB hX
  exact descend hm hb ha3 P ho hB hX

/-- No trace-realization hypothesis is present in this statement. -/
theorem ready (n : ℕ) : Ready n := by
  apply Ready.of_above
  intro k _ _ _ _ m hm _ ht hlt
  exact point_at_above hm ht hlt

end BinaryCM

