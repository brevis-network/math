import BinaryCircle.PolynomialFields
import BinaryKummer.Realize

/-!
# Binary trace coordinates on a field given over the small base

A binary spanning list for k and d spanning elements for K over k
give md binary spanning elements for K. The prescribed k-algebra
structure on K is preserved. After embedding the quadratic field J
in K by trace splitting, the map k to J is recovered inside J by
searching its q² labels. This makes the tower commute on the nose.
-/

namespace BinaryCircle.TowerBasis

open BinaryHecke.BinaryRoots (Spans)
open BinaryTwo.Synthetic (poly)
open BinaryLog.Search (elements)
open Polynomial

variable {F J K : Type*} [Field F] [Field J] [Field K] [Algebra F K] {m d q : ℕ}

/-- The extension list need only span. No coordinate routine is
required for the ambient field. -/
def Over (F : Type*) [Field F] [Algebra F K] (v : Fin d → K) : Prop :=
  ∀ x : K, ∃ t : Fin d → F, ∑ i, algebraMap F K (t i) * v i = x

def product (b : Fin m → F) (v : Fin d → K) (j : Fin (m*d)) : K :=
  let ij : Fin m × Fin d := finProdFinEquiv.symm j
  algebraMap F K (b ij.1) * v ij.2

theorem spans {b : Fin m → F} {v : Fin d → K} (hb : Spans b) (hv : Over F v) :
    Spans (product b v) := by
  intro x
  obtain ⟨t,ht⟩ := hv x
  choose s hs using fun j => hb (t j)
  let mask := Finset.univ.filter fun ij : Fin m × Fin d => ij.1 ∈ s ij.2
  refine ⟨mask.image finProdFinEquiv,?_⟩
  rw [Finset.sum_image finProdFinEquiv.injective.injOn]
  unfold mask
  rw [Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm,← ht]
  apply Finset.sum_congr rfl
  intro j _
  simp only [product,Equiv.symm_apply_apply,Finset.sum_ite_mem,Finset.univ_inter]
  rw [← hs j,map_sum,Finset.sum_mul]

theorem of_basis (v : Module.Basis (Fin d) F K) : Over F (fun i => v i) := by
  intro x
  exact ⟨fun i => v.repr x i,by simp only [← Algebra.smul_def,v.sum_repr]⟩

theorem aeval_list (z : K) (c : Fin d → F) :
    aeval z (poly (List.ofFn c)) = ∑ i, algebraMap F K (c i)*z^i.val := by
  induction d with
  | zero => simp [poly]
  | succ d ih =>
    rw [List.ofFn_succ,poly,map_add,map_mul,aeval_C,aeval_X,ih,Fin.sum_univ_succ,
      Fin.val_zero,pow_zero,mul_one,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ,pow_succ']; ring

theorem of_powers (z : K) (coeffs : K → Fin d → F)
    (he : ∀ x, aeval z (poly (List.ofFn (coeffs x))) = x) :
    Over F (fun i : Fin d => z^i.val) := by
  intro x
  exact ⟨coeffs x,(aeval_list _ _).symm.trans (he x)⟩

variable [DecidableEq K]

/-- Search the quadratic labels, keeping the original base map into K. -/
def liftBase (labels : J ≃ Fin (q^2)) (ι : J →+* K) (x : F) : J :=
  ((elements labels).find? fun y => decide (ι y = algebraMap F K x)).getD 0

theorem liftBase_eq (enc : F ≃ Fin q) (labels : J ≃ Fin (q^2)) (ι : J →+* K) (x : F) :
    ι (liftBase labels ι x) = algebraMap F K x := by
  let _ : Fintype F := Fintype.ofEquiv _ enc.symm
  let _ : Fintype J := Fintype.ofEquiv _ labels.symm
  have hF := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  have hJ := (Fintype.card_congr labels).trans (Fintype.card_fin _)
  have hz : (algebraMap F K x) ^ q = algebraMap F K x := by
    rw [← map_pow,← hF,FiniteField.pow_card]
  obtain ⟨y,hy⟩ := (BinaryKummer.Realize.fixed_iff hJ ι _).mp
    (BinaryHecke.Orbit.fixed_iter hz 2)
  have hm : y ∈ elements labels := List.mem_map.mpr
    ⟨labels y,List.mem_finRange _,labels.symm_apply_apply _⟩
  have hs : ((elements labels).find? fun w => decide (ι w = algebraMap F K x)).isSome :=
    List.find?_isSome.mpr ⟨y,hm,decide_eq_true hy⟩
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp hs
  rw [liftBase,hu,Option.getD_some]
  have h := List.find?_some hu
  exact of_decide_eq_true h

def baseMap (enc : F ≃ Fin q) (labels : J ≃ Fin (q^2)) (ι : J →+* K) : F →+* J where
  toFun := liftBase labels ι
  map_one' := ι.injective (by rw [liftBase_eq enc,map_one,map_one])
  map_zero' := ι.injective (by rw [liftBase_eq enc,map_zero,map_zero])
  map_add' x y := ι.injective (by rw [map_add,liftBase_eq enc,liftBase_eq enc,liftBase_eq enc,map_add])
  map_mul' x y := ι.injective (by rw [map_mul,liftBase_eq enc,liftBase_eq enc,liftBase_eq enc,map_mul])

theorem tower (enc : F ≃ Fin q) (labels : J ≃ Fin (q^2)) (ι : J →+* K) :
    algebraMap F K = ι.comp (baseMap enc labels ι) :=
  RingHom.ext fun x => (liftBase_eq enc labels ι x).symm

end BinaryCircle.TowerBasis

namespace BinaryCircle.Fields

open BinaryTwo.Parameters (q q_pow q_log2)
open BinaryCircle.InputEmbedding (Input coordinates)

variable {G : Type*} [Field G] [CharP G 2] {n : ℕ}
  {F J K : Type} [Field F] [Field J] [Field K] [Algebra F K]
  [CharP F 2] [CharP J 2] [CharP K 2]
  [DecidableEq F] [DecidableEq J] [DecidableEq K]

/-- Use a degree-2n extension of the base with a known spanning list.
The original algebraMap F K remains the base map in the output. -/
def fromTower (D : Input n G) (B : Input (q (2*n)).log2 F)
    (U : Input (2*(q (2*n)).log2) J)
    (v : Fin (2*n) → K) (hv : TowerBasis.Over F v)
    (hG : Nat.card G = 2^n) (hF : Nat.card F = q (2*n))
    (hJ : Nat.card J = (q (2*n))^2) (hK : Nat.card K = (q (2*n))^(2*n)) :
    Fields n G := by
  let m := (q (2*n)).log2
  have hq : q (2*n) = 2^m := by unfold m; rw [q_log2,← q_pow]
  have hq₂ : (q (2*n))^2 = 2^(2*m) := by rw [Nat.mul_comm 2 m,pow_mul,← hq]
  have hqd : (q (2*n))^(2*n) = 2^(m*(2*n)) := by rw [pow_mul 2 m (2*n),← hq]
  let enc := B.index (hF.trans hq) hq
  let labels := U.index (hJ.trans hq₂) hq₂
  let _ : Fintype F := Fintype.ofEquiv _ enc.symm
  let _ : Fintype J := Fintype.ofEquiv _ labels.symm
  let b := coordinates (hK.trans hqd) (TowerBasis.product B.powers v) (TowerBasis.spans B.spans hv)
  let ι := U.inject b (show 2*m ∣ m*(2*n) from ⟨n,by ring⟩) (hJ.trans hq₂) (hK.trans hqd)
  let e := TowerBasis.baseMap enc labels ι
  let _ : Algebra F J := e.toAlgebra
  let _ : Algebra J K := ι.toAlgebra
  let _ : IsScalarTower F J K := IsScalarTower.of_algebraMap_eq' (TowerBasis.tower enc labels ι)
  exact { base := F
          quadratic := J
          ambient := K
          enc := enc
          labels := labels
          inject := D.inject b ((dvd_mul_left n 2).trans (dvd_mul_left _ _)) hG (hK.trans hqd)
          card := hK
          basis := b }

end BinaryCircle.Fields
