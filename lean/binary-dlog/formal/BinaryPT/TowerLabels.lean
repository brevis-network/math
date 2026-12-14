import BinaryPT.TowerBase
import BinaryPT.Parameters
import BinaryPT.VectorPack
import BinaryPT.FoldArithmetic
import BinaryPT.Residues
import BinaryPT.Range
import BinaryPT.ListMap

/-!
# Binary labels and the two small field enumerations

For a polynomial-basis field over the binary field the inverse label
already specifies all coordinates, including leading zeros. Thus
decoding a label requires neither field arithmetic nor a search.
Only the two final list computations run through whole fields.
-/

namespace BinaryPT

open BinaryCircle
open BinaryLog.Radix (pack unpack unpack_pack)
open BinaryLog.Search (elements)
open BinaryTwo.Parameters (q)

namespace Tower

section Digits

variable {d t : ℕ} (M : Rabin.Modulus (ZMod 2) d)
  (hc : Nat.card M.Extension = 2^d) (ht : t = 2^d)

theorem index_val (x : M.Extension) :
    ((SmallField.present M).index hc ht x).val =
      pack 2 (fun j => (x.coeffs j).val) := by
  change pack 2 (fun j => ((SmallField.present M).digits x j).val) = _
  congr 1
  funext j
  simp [InputEmbedding.Input.digits, SmallField.present, j.isLt]

theorem index_symm_coeffs (u : Fin t) :
    List.ofFn (fun j : Fin d => (unpack 2 d u.val j : ZMod 2)) =
      List.ofFn (((SmallField.present M).index hc ht).symm u).coeffs := by
  obtain ⟨x, rfl⟩ := ((SmallField.present M).index hc ht).surjective u
  rw [Equiv.symm_apply_apply, index_val, unpack_pack (by decide) _ (fun _ => ZMod.val_lt _)]
  simp only [ZMod.natCast_zmod_val]

end Digits

variable {I : Type} {X : I → Tree} {d t : I → ℕ}
  (M : ∀ i, Rabin.Modulus (ZMod 2) (d i))
  (hc : ∀ i, Nat.card (M i).Extension = 2^d i) (ht : ∀ i, t i = 2^d i)

theorem label (hd : P X d) (hs : Small X d) :
    PF X (fun i => ⇑((SmallField.present (M i)).index (hc i) (ht i))) := by
  intro J Y σ h x hx
  let digit (j : J) (k : Fin (d (σ j))) := 2 ^ k.val * ((x j).coeffs k).val
  have hp : PF Y digit := by
    intro U Z τ g k hk
    have hpow := (P.const Z 2).npow hk.finVal
      ((hs.pull (h.trans g)).mono fun u => (k u).isLt.le)
    exact hpow.nmul (((hx.pull g).vectorCoeff hk).zval)
  apply ((hd.pull h).ofFn (hs.pull h) hp).nsum.of_encode
  intro j
  rw [encode_nat, encode_fin, index_val, List.sum_ofFn]
  rfl

theorem unlabel (hd : P X d) (hs : Small X d) :
    PF X (fun i => ⇑((SmallField.present (M i)).index (hc i) (ht i)).symm) := by
  intro J Y σ h u hu
  apply P.of_vectorCoeffs
  refine ((hd.pull h).ofFn (hs.pull h)
    (f := fun j k => (unpack 2 (d (σ j)) (u j).val k : ZMod 2)) ?_).congr
    (fun j => index_symm_coeffs _ _ _ (u j))
  intro U Z τ g k hk
  have htwo := P.const Z 2
  have hpow := htwo.npow hk.finVal
    ((hs.pull (h.trans g)).mono fun v => (k v).isLt.le)
  exact htwo.znatCast ((((hu.pull g).finVal).ndiv hpow).nmod htwo)

end Tower

namespace Params

variable {I : Type} {X : I → Tree} {n : I → ℕ} (p : Params X n)

include p in
theorem quadraticBits : P X (fun i => 2*(q (2*n i)).log2) :=
  (P.const X 2).nmul p.cardinal.log2

include p in
theorem quadraticBitsSmall : Small X (fun i => 2*(q (2*n i)).log2) :=
  (Small.const X 2).mul p.cardinal.small_log2

theorem baseIndex : PF X (fun i => ⇑(SmallField.enc (n i) (p.four i))) :=
  Tower.label (fun i => SmallField.modulus _ (SmallField.degree_pos _ (p.four i)))
    (fun _ => SmallField.model_card _ _) (fun _ => SmallField.binary_order _)
    p.cardinal.log2 p.cardinal.small_log2

theorem baseDecode : PF X (fun i => ⇑(SmallField.enc (n i) (p.four i)).symm) :=
  Tower.unlabel (fun i => SmallField.modulus _ (SmallField.degree_pos _ (p.four i)))
    (fun _ => SmallField.model_card _ _) (fun _ => SmallField.binary_order _)
    p.cardinal.log2 p.cardinal.small_log2

theorem quadraticIndex : PF X (fun i => ⇑(SmallField.labels (n i) (p.four i))) :=
  Tower.label (fun i => SmallField.modulus _
    (Nat.mul_pos (by decide : 0 < 2) (SmallField.degree_pos _ (p.four i))))
    (fun _ => SmallField.model_card _ _) (fun _ => SmallField.quadratic_order _)
    p.quadraticBits p.quadraticBitsSmall

theorem quadraticDecode : PF X (fun i => ⇑(SmallField.labels (n i) (p.four i)).symm) :=
  Tower.unlabel (fun i => SmallField.modulus _
    (Nat.mul_pos (by decide : 0 < 2) (SmallField.degree_pos _ (p.four i))))
    (fun _ => SmallField.model_card _ _) (fun _ => SmallField.quadratic_order _)
    p.quadraticBits p.quadraticBitsSmall

theorem baseElements : P X (fun i => elements (SmallField.enc (n i) (p.four i))) :=
  (p.cardinal.finRange p.qsmall).map (fun {_ _ _} h {_} _ hu => p.baseDecode h hu)

theorem quadraticElements : P X (fun i => elements (SmallField.labels (n i) (p.four i))) :=
  ((p.cardinal.npow_const 2).finRange (p.qsmall.pow 2)).map
    (fun {_ _ _} h {_} _ hu => p.quadraticDecode h hu)

end Params
end BinaryPT
