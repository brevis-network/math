import BinaryCircle.InputEmbedding
import BinaryLog.Radix

/-!
# Field maps and labels from binary polynomial coordinates

For each field, radix packing gives the ordinary binary enumeration
and the powers of the residue class form a spanning list. The two
smaller fields receive computable finite enumerations. Trace splitting
constructs all three embeddings. Neither the input nor the ambient
field is enumerated in the calculation.
-/

namespace BinaryCircle.InputEmbedding

open BinaryLog.Radix BinaryHecke.BinaryRoots BinaryTwo.Synthetic

variable {n m : ℕ} {K : Type*} [Field K]

theorem value_sum (x : K) (cs : List (ZMod 2)) (hw : cs.length ≤ n) :
    ∃ s : Finset (Fin n), ∑ i ∈ s, x^i.val = value x cs := by
  induction cs generalizing n with
  | nil => exact ⟨∅,by simp [value,divide]⟩
  | cons c cs ih =>
    cases n with
    | zero => simp at hw
    | succ n =>
      obtain ⟨s,hs⟩ := ih (n:=n) (by simpa using hw)
      let t := s.image Fin.succ
      have ht : ∑ i ∈ t, x^i.val = x * value x cs := by
        rw [Finset.sum_image (Fin.succ_injective n).injOn,← hs,Finset.mul_sum]
        simp only [Fin.val_succ,pow_succ']
      change ∃ s : Finset (Fin (n+1)), ∑ i ∈ s, x^i.val = bit c + x*value x cs
      by_cases hc : c = 0
      · exact ⟨t,by rw [ht,bit,if_pos hc,zero_add]⟩
      · refine ⟨insert 0 t,?_⟩
        have hn : (0 : Fin (n+1)) ∉ t := by simp [t]
        rw [Finset.sum_insert hn,Fin.val_zero,pow_zero,ht,bit,if_neg hc]

namespace Input

variable (D : Input n K)

def powers (i : Fin n) : K := D.gen^i.val

theorem spans : Spans D.powers := by
  intro x
  obtain ⟨s,hs⟩ := value_sum D.gen (D.coeffs x) (D.width x)
  exact ⟨s,hs.trans (D.repr x)⟩

/-- Coefficients padded on the high side by zeros. -/
def digits (x : K) (i : Fin n) := ((D.coeffs x)[i.val]?).getD 0

theorem padded (x : K) : poly (List.ofFn (D.digits x)) = poly (D.coeffs x) := by
  ext i
  rw [coeff_poly,coeff_poly,List.getElem?_ofFn]
  split
  · rfl
  next h => rw [List.getElem?_eq_none ((D.width x).trans (by omega))]

def encode (x : K) : Fin (2^n) :=
  ⟨pack 2 (fun i => (D.digits x i).val),pack_lt (by decide) _ (fun _ => ZMod.val_lt _)⟩

def decode (v : Fin (2^n)) : K :=
  value D.gen (List.ofFn fun i : Fin n => (unpack 2 n v.val i : ZMod 2))

variable [CharP K 2]

theorem decode_encode (x : K) : D.decode (D.encode x) = x := by
  let _ := ZMod.algebra K 2
  have h := unpack_pack (by decide : 0 < 2) (fun i => (D.digits x i).val)
    (fun _ => ZMod.val_lt _)
  simp only [decode,encode,h,ZMod.natCast_zmod_val]
  rw [value_eq,D.padded,← value_eq,D.repr]

/-- The inverse is an explicit evaluation routine. Finiteness serves
only to deduce the second inverse law from the first one. -/
def labels (hK : Nat.card K=2^n) : K ≃ Fin (2^n) where
  toFun := D.encode
  invFun := D.decode
  left_inv := D.decode_encode
  right_inv := by
    have : Finite K := Nat.finite_of_card_ne_zero (hK.symm ▸ (by positivity : (2:ℕ)^n ≠ 0))
    let _ := Fintype.ofFinite K
    have hi : Function.Injective D.encode :=
      Function.LeftInverse.injective D.decode_encode
    have hb := (Fintype.bijective_iff_injective_and_card D.encode).mpr
      ⟨hi,by rw [← Nat.card_eq_fintype_card,hK,Fintype.card_fin]⟩
    intro i
    obtain ⟨x,rfl⟩ := hb.2 i
    rw [D.decode_encode]

/-- Reindex by a stated cardinality without enumerating the field. -/
def index (hK : Nat.card K=2^n) (hm : m=2^n) : K ≃ Fin m :=
  (D.labels hK).trans (finCongr hm.symm)

/-- The unweighted powers give the trace coordinates by one binary
Gram system over the field. -/
def basis [DecidableEq K] (hK : Nat.card K=2^n) : Coordinates K n :=
  coordinates hK D.powers D.spans

/-- Number of trace divisions made when mapping this presentation. -/
def splits {L : Type*} [Field L] [DecidableEq L] (b : Coordinates L m) : ℕ :=
  (BinaryTwo.RootLists.split m b.pairs (D.modulus.map bit)).2

end Input
end BinaryCircle.InputEmbedding

namespace BinaryCircle.Fields

open BinaryTwo.Parameters (q q_log2 q_pow)
open BinaryCircle.InputEmbedding (Input)

variable {n : ℕ} {G : Type*} [Field G] [CharP G 2]
  {F J K : Type} [Field F] [Field J] [Field K]
  [CharP F 2] [CharP J 2] [CharP K 2]
  [DecidableEq F] [DecidableEq J] [DecidableEq K]

/-- The input, base, quadratic and ambient fields are given separately
by their polynomial presentations. The coefficient routines yield the
labels. All maps and the compatible scalar tower are then constructed. -/
def fromPolynomials (D : Input n G) (B : Input (q (2*n)).log2 F)
    (U : Input (2*(q (2*n)).log2) J) (A : Input ((q (2*n)).log2*(2*n)) K)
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
  let b := A.basis (hK.trans hqd)
  let e := B.inject (U.basis (hJ.trans hq₂)) (dvd_mul_left _ 2) (hF.trans hq) (hJ.trans hq₂)
  let ι := U.inject b (show 2*m ∣ m*(2*n) from ⟨n,by ring⟩) (hJ.trans hq₂) (hK.trans hqd)
  exact fromInput D hG enc labels e ι hK b

omit [CharP G 2] [CharP F 2] [DecidableEq F] in
/-- All three root computations together consume this many trace
splits at most. The two smaller enumerations are of sizes q and q². -/
theorem split_budget (D : Input n G)
    (B : Input (q (2*n)).log2 F)
    (U : Input (2*(q (2*n)).log2) J) (A : Input ((q (2*n)).log2*(2*n)) K)
    (hJ : Nat.card J = 2^(2*(q (2*n)).log2))
    (hK : Nat.card K = 2^((q (2*n)).log2*(2*n))) :
    let m := (q (2*n)).log2
    B.splits (U.basis hJ) + U.splits (A.basis hK) + D.splits (A.basis hK) ≤ 2*m^2 + (m*(2*n))*(2*m+n) := by
  have h₁ := (B.root_bounds (U.basis hJ)).2
  have h₂ := (U.root_bounds (A.basis hK)).2
  have h₃ := (D.root_bounds (A.basis hK)).2
  exact (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃).trans_eq (by ring)

end BinaryCircle.Fields
