import BinaryCircle.PolynomialModels
import BinaryCircle.Rabin

/-!
# Monic binary polynomial search for the two small auxiliary fields

The integer index gives the low coefficients in ascending binary order.
The top coefficient is fixed at one. A tail-recursive scan stops at the
first irreducible candidate, without storing the entire list of monic
polynomials. Only the small degrees log₂ q and 2 log₂ q use this search.
-/

namespace BinaryCircle.SmallField

open BinaryTwo.Synthetic (poly coeff_poly)
open BinaryLog.Radix (pack unpack pack_lt unpack_pack)
open Polynomial

variable {n d i j t : ℕ}

/-- The degree-d monic polynomial with low coefficients indexed by j. -/
def candidate (d j : ℕ) : List (ZMod 2) :=
  List.ofFn fun i : Fin (d+1) =>
    if h : i.val < d then (unpack 2 d j ⟨i.val,h⟩ : ZMod 2) else 1

theorem length (d j : ℕ) : (candidate d j).length = d+1 := List.length_ofFn

theorem low (hi : i < d) (j : ℕ) :
    (poly (candidate d j)).coeff i = (unpack 2 d j ⟨i,hi⟩ : ZMod 2) := by
  rw [candidate,coeff_poly,List.getElem?_ofFn,dif_pos (show i < d+1 by omega)]
  simp only [Option.getD_some,dif_pos hi]

theorem high (d j : ℕ) : (poly (candidate d j)).coeff d = 1 := by
  rw [candidate,coeff_poly,List.getElem?_ofFn,dif_pos (Nat.lt_succ_self d)]
  simp only [Option.getD_some,dif_neg (Nat.lt_irrefl _)]

theorem degree (d j : ℕ) : (poly (candidate d j)).natDegree = d := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_)
    (by rw [high]; exact one_ne_zero)
  intro i hi
  rw [coeff_poly,List.getElem?_eq_none (by rw [length]; omega)]
  rfl

theorem monic (d j : ℕ) : (poly (candidate d j)).Monic := by
  change (poly (candidate d j)).coeff (poly (candidate d j)).natDegree = 1
  rw [degree,high]

theorem covers {f : (ZMod 2)[X]} (hm : f.Monic) (hd : f.natDegree=d) :
    ∃ j < 2^d, poly (candidate d j)=f := by
  let u := fun i : Fin d => (f.coeff i.val).val
  have hu (i : Fin d) : u i < 2 := ZMod.val_lt _
  refine ⟨pack 2 u,pack_lt (by decide) u hu,?_⟩
  ext i
  rcases lt_trichotomy i d with hi|rfl|hi
  · rw [low hi,unpack_pack (by decide) u hu]
    exact ZMod.natCast_zmod_val _
  · rw [high,← hd]
    exact hm.coeff_natDegree.symm
  · rw [coeff_eq_zero_of_natDegree_lt ((degree d _).trans_lt hi),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]

theorem candidate_exists (hd : 0 < d) :
    ∃ j < 2^d, Irreducible (poly (candidate d j)) := by
  obtain ⟨D,hD⟩ := InputEmbedding.Input.exists_presentation (GaloisField.card 2 d hd.ne')
  obtain ⟨j,hj,he⟩ := covers D.monic hD
  exact ⟨j,hj,he.symm ▸ D.irreducible⟩

def accept (d j : ℕ) : Bool := Rabin.check 1 (candidate d j)

/-- The scan needs only a counter and the current polynomial. -/
def scan (d : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, t+1 => if accept d i then i else scan d (i+1) t

theorem scan_spec (h : ∃ j, i ≤ j ∧ j < i+t ∧ accept d j = true) :
    let k := scan d i t
    i ≤ k ∧ k < i+t ∧ accept d k=true ∧ ∀ l, i ≤ l → l < k → accept d l=false := by
  induction t generalizing i with
  | zero => obtain ⟨j,h₁,h₂,_⟩ := h; omega
  | succ t ih =>
    rw [scan]
    split
    next ha => exact ⟨le_rfl,by omega,ha,by intros; omega⟩
    next ha =>
      have ht : ∃ j, i+1 ≤ j ∧ j < i+1+t ∧ accept d j=true := by
        obtain ⟨j,hj,hj',he⟩ := h
        have hne : i ≠ j := by intro hij; exact ha (hij.symm ▸ he)
        exact ⟨j,by omega,by omega,he⟩
      obtain ⟨h₁,h₂,h₃,h₄⟩ := ih ht
      dsimp only
      refine ⟨by omega,by omega,h₃,?_⟩
      intro l hl hl'
      rcases hl.eq_or_lt with rfl|hlt
      · simpa using ha
      · exact h₄ l hlt hl'

def index (d : ℕ) := scan d 0 (2^d)

def first (d : ℕ) := candidate d (index d)

theorem first_length (d : ℕ) : (first d).length = d+1 := length _ _
theorem first_degree (d : ℕ) : (poly (first d)).natDegree=d := degree _ _
theorem first_monic (d : ℕ) : (poly (first d)).Monic := monic _ _

theorem selected_of (hd : 0 < d)
    (test : ∀ j, accept d j=true ↔ Irreducible (poly (candidate d j))) :
    index d < 2^d ∧ Irreducible (poly (first d)) ∧
      ∀ j < index d, ¬ Irreducible (poly (candidate d j)) := by
  obtain ⟨j,hj,h⟩ := candidate_exists hd
  have hs := scan_spec (d:=d) (i:=0) (t:=2^d) ⟨j,Nat.zero_le _,by omega,(test j).mpr h⟩
  refine ⟨by simpa only [index,zero_add] using hs.2.1,(test _).mp hs.2.2.1,?_⟩
  intro l hl hu
  exact Bool.false_ne_true ((hs.2.2.2 l (Nat.zero_le _) hl).symm.trans ((test l).mpr hu))

theorem selected (hd : 0 < d) :
    index d < 2^d ∧ Irreducible (poly (first d)) ∧
      ∀ j < index d, ¬ Irreducible (poly (candidate d j)) :=
  selected_of hd fun j => Rabin.check_iff (show Nat.card (ZMod 2)=2^1 by rw [Nat.card_zmod,pow_one])
    (candidate d j)

theorem first_irreducible (hd : 0 < d) : Irreducible (poly (first d)) := (selected hd).2.1

/-- Count the actual Rabin tests up to the first passing index. -/
def trials (d : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, t+1 => if accept d i then 1 else 1 + trials d (i+1) t

theorem trials_le (d i t : ℕ) : trials d i t ≤ t := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [trials]
    split
    · omega
    · have := ih (i+1); omega

def count (d : ℕ) := trials d 0 (2^d)

theorem count_eq (hd : 0 < d) : count d = index d + 1 := by
  have aux (i t : ℕ) (ht : i ≤ index d) (hb : index d < i+t) :
      trials d i t + i = index d + 1 := by
    induction t generalizing i with
    | zero => omega
    | succ t ih =>
      rw [trials]
      rcases ht.eq_or_lt with rfl|hl
      · have hu : accept d (index d) = true := (Rabin.check_iff (m:=1)
          (show Nat.card (ZMod 2)=2^1 by rw [Nat.card_zmod,pow_one]) _).mpr
            (first_irreducible hd)
        rw [if_pos hu]; omega
      · have hu : accept d i ≠ true := fun h => (selected hd).2.2 i hl
          ((Rabin.check_iff (m:=1) (show Nat.card (ZMod 2)=2^1 by rw [Nat.card_zmod,pow_one])
            _).mp h)
        rw [if_neg hu]
        have := ih (i+1) hl (by omega)
        omega
  exact aux _ _ (Nat.zero_le _) (by simpa using (selected hd).1)

open BinaryTwo.Parameters (q q_pow q_log2 q_bound_input)

theorem count_pair (n : ℕ) :
    let m := (q (2*n)).log2
    count m + count (2*m) ≤ q (2*n) + (q (2*n))^2 := by
  let m := (q (2*n)).log2
  have hq : 2^m = q (2*n) := by unfold m; rw [q_log2,← q_pow]
  have hq₂ : 2^(2*m) = (q (2*n))^2 := by rw [Nat.mul_comm 2 m,pow_mul,hq]
  exact Nat.add_le_add ((trials_le m 0 _).trans_eq hq) ((trials_le (2*m) 0 _).trans_eq hq₂)

theorem count_standard (hn : 4 ≤ n) :
    let m := (q (2*n)).log2
    count m + count (2*m) ≤ 2^29*n^4 := by
  have hq := q_bound_input hn
  have h₂ := (Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) (q (2*n)))
  have h₃ : (q (2*n))^2 ≤ 2^28*n^4 := (Nat.pow_le_pow_left hq 2).trans_eq (by ring)
  exact (count_pair n).trans (by omega)

end BinaryCircle.SmallField
