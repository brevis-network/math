import Standalone
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot

/-!
# Coverage and interpretation of the public arithmetic

Use Mathlib's finite fields and polynomial quotients to test the domain
without relying on the solver, its input validator or its report checker.
-/
namespace PublicAudit
open Polynomial BinaryDLP

/-- A power basis of the field with 2^n elements supplies an irreducible modulus. -/
theorem allDegrees (n : ℕ) (hn : 0 < n) : ∃ c x y, Valid n c x y := by
  let B := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 n)
  have hdeg := B.natDegree_minpoly.trans (B.finrank.symm.trans (GaloisField.finrank 2 hn.ne'))
  have hd : (1 : Poly).natDegree < n := by rw [natDegree_one]; exact hn
  obtain ⟨c,x,y,v,_⟩ := covers hn (minpoly.monic B.isIntegral_gen) hdeg
    (minpoly.irreducible B.isIntegral_gen) one_ne_zero hd one_ne_zero hd
  exact ⟨c,x,y,v⟩

theorem representative {f : Poly} (fm : f.Monic) (fi : Irreducible f)
    (x : AdjoinRoot f) (hx : x ≠ 0) :
    ∃ g : Poly, g ≠ 0 ∧ g.natDegree < f.natDegree ∧ AdjoinRoot.mk f g = x := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  have he : AdjoinRoot.mk f (p %ₘ f) = AdjoinRoot.mk f p :=
    AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub p f)
  refine ⟨p %ₘ f,?_,natDegree_modByMonic_lt p fm fi.ne_one,he⟩
  intro hz
  rw [hz,map_zero] at he
  exact hx he.symm

/-- No restriction is placed on the base subgroup or the target. -/
theorem allResidues {n : ℕ} (hn : 0 < n) {f : Poly} (fm : f.Monic)
    (fd : f.natDegree = n) (fi : Irreducible f) (x y : AdjoinRoot f)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ c u v, Valid n c u v ∧ poly c = f ∧
      AdjoinRoot.mk f (poly u) = x ∧ AdjoinRoot.mk f (poly v) = y := by
  obtain ⟨g,gne,gd,gx⟩ := representative fm fi x hx
  obtain ⟨h,hne,hd,hy⟩ := representative fm fi y hy
  obtain ⟨c,u,v,hv,hf,hg,hh⟩ := covers hn fm fd fi gne (gd.trans_eq fd) hne (hd.trans_eq fd)
  exact ⟨c,u,v,hv,hf,hg.symm ▸ gx,hh.symm ▸ hy⟩

/-- A permitted coordinate word cannot represent the zero residue. -/
theorem residueNonzero {f : Poly} (hf : f.Monic) {v : Word}
    (hl : v.length = f.natDegree) (hv : true ∈ v) : AdjoinRoot.mk f (poly v) ≠ 0 := by
  have hpos := List.length_pos_of_mem hv
  have hdeg : (poly v).natDegree ≤ v.length - 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeffPoly,List.getElem?_eq_none (by omega)]
    rfl
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hf (polyNe.mpr hv) (by omega)

/-- Interpret the divisibility clauses as a statement about powers in the quotient. -/
theorem answerMeaning {f g h : Poly} {out : Word} (a : Answer f g h out) :
    let x := AdjoinRoot.mk f g
    let y := AdjoinRoot.mk f h
    let e := orderOf x
    0 < e ∧ x^e = 1 ∧
    ((∃ j : ℕ, j < e ∧ x^j = y ∧ (∀ l : ℕ, x^l = y → j ≤ l) ∧
       out = [false,true,false,true] ++ number e ++ [false,true] ++
             number j ++ [false,false,false,false]) ∨
     ((¬∃ j : ℕ, x^j = y) ∧ y^e ≠ 1 ∧
       out = [false,true,false,true] ++ number e ++ [false,false,false,false])) := by
  have powEq (j : ℕ) : f ∣ g^j-h ↔ AdjoinRoot.mk f g ^ j = AdjoinRoot.mk f h := by
    rw [← AdjoinRoot.mk_eq_mk, map_pow]
  have oneEq (u : Poly) (j : ℕ) : f ∣ u^j-1 ↔ AdjoinRoot.mk f u ^ j = 1 := by
    rw [← AdjoinRoot.mk_eq_mk, map_pow, map_one]
  obtain ⟨d,hd,hp,hmin,ha⟩ := a
  have dvd := orderOf_dvd_of_pow_eq_one ((oneEq g d).mp hp)
  have positive := Nat.pos_of_dvd_of_pos dvd hd
  have eq : d = orderOf (AdjoinRoot.mk f g) :=
    Nat.le_antisymm (hmin _ positive ((oneEq g _).mpr (pow_orderOf_eq_one _))) (Nat.le_of_dvd hd dvd)
  rw [eq] at ha
  refine ⟨positive,pow_orderOf_eq_one _,?_⟩
  rcases ha with ⟨j,hj,he,hl,ho⟩ | ⟨hn,hc,ho⟩
  · exact Or.inl ⟨j,hj,(powEq j).mp he,fun l h => hl l ((powEq l).mpr h),ho⟩
  · exact Or.inr ⟨fun ⟨j,hj⟩ => hn j ((powEq j).mpr hj),fun h' => hc ((oneEq h _).mpr h'),ho⟩

#print axioms residueNonzero
#print axioms answerMeaning
#print axioms allDegrees
#print axioms allResidues
end PublicAudit
