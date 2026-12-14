import BinaryLog.Pipeline
import BinaryLog.TableMoment
import BinaryLog.Radix
import BinaryLog.Digits
import BinaryLog.Mask

/-!
# Deterministic recovery from a quadratic common-power table

A mask admits two possible half-digit corrections. Both are tried, and
on the good masks one of them provably returns the true exponent.
The group argument then isolates the exponent without assuming in advance
that the bases generate the multiplicative group.
-/

noncomputable section

namespace BinaryLog.Pipeline

open Finset Reconstruct Radix Digits

variable {K I F : Type*} [Field K] [Field I] [Fintype I] [DecidableEq I] [Field F]
variable {k q d : ℕ}

/-- Compute columns of the matrix of second moments. The first argument
indexes a column, so the two frequencies are supplied in reversed order. -/
def observed (A : Data k d F I K) (q : ℕ) (T : I → K) (c r s : ℕ)
    (i j : Samples q) : K :=
  Moment.inputGram q A.e A.α A.u T c r s j.val i.val

/-- Evaluate one proposed direction of the half-digit adjustment. -/
def candidate (A : Data k d F I K) (q : ℕ) (T : I → K) (c : ℕ) (b : Bool) :
    ZMod (q ^ d - 1) :=
  let Δ := q ^ A.p.val * (q / 2)
  let r := if b then 0 else Δ
  let s := if b then Δ else 0
  let G := observed A q T c r s
  let a := readPack (orbit q d A.e A.α A.u) q G
  ((a + r : ℕ) : ZMod (q ^ d - 1)) - c

/-- The list for a mask contains the outputs for the two possible directions. -/
def answers (A : Data k d F I K) (q : ℕ) (T : I → K) (m : F × F) :
    Finset (ZMod (q ^ d - 1)) :=
  univ.image (candidate A q T (pack q (Mask.mask A.enc A.ξ m)))

theorem short (A : Data k d F I K) (q : ℕ) (T : I → K) (m : F × F) :
    (answers A q T m).card ≤ 2 := by
  unfold answers
  exact card_image_le.trans (by simp)

/-- The true digit vector of the masked exponent. This expression is only
used to state and prove the correctness of `candidate`. -/
def masked (q d x c : ℕ) : Fin d → ℕ := unpack q d ((x + c) % (q ^ d - 1))

/-- The two integer offsets from a good digit vector meet the two
congruences required by the second-moment calculation. -/
theorem offset_congruences {x c : ℕ} (p : Fin d) (hq : Even q) (hp : 0 < q ^ d - 1)
    (t : Fin d → ℕ) (he : t = masked q d x c) (ht : ∀ i, t i < q) :
    let a := digits q t p
    let b := decide (t p < q / 2)
    let Δ := q ^ p.val * (q / 2)
    pack q (fun i => a (i,false)) + (if b then 0 else Δ) ≡
      x + c [MOD q ^ d - 1] ∧
    pack q (fun i => a (i,true)) + (x + (c + (if b then Δ else 0))) ≡
      0 [MOD q ^ d - 1] := by
  have hmod : pack q t ≡ x + c [MOD q ^ d - 1] := by
    have hlt := Nat.mod_lt (x+c) hp
    rw [he, masked, pack_unpacked (by omega)]
    exact Nat.mod_modEq _ _
  dsimp only
  constructor
  · rw [flip_first]
    exact hmod
  · rw [← Nat.add_assoc x c, Nat.add_comm (x + c), ← Nat.add_assoc]
    refine (hmod.symm.add_left _).trans ?_
    rw [flip_second hq t ht p]
    exact Nat.modulus_modEq_zero

variable {A : Data k d F I K}

section Algebra

variable [CharP K 2]

omit [DecidableEq I] in
theorem Sound.exponent (h : Sound q A) (i : I) :
    normBase q A.e A.α i ^ (q ^ d - 1) = 1 := by
  apply Moment.pairFactor_period A.α (A.e i) h.hq h.period h.large
  rw [← h.card, ← map_pow, FiniteField.pow_card]

theorem Sound.observed_eq (h : Sound q A)
    (a : Fin d × Bool → ℕ) (x c r s : ℕ)
    (ha : pack q (fun i => a (i,false)) + r ≡ x+c [MOD q ^ d - 1])
    (hb : pack q (fun i => a (i,true)) + (x+(c+s)) ≡ 0 [MOD q ^ d - 1])
    (htotal : (∑ i, a i) + q/2 = d*(q-1)) :
    observed A q (fun z => normBase q A.e A.α z ^ x) c r s =
      gram (sample (Gap.factors (orbit q d A.e A.α A.u) a).coeff q d) := by
  obtain ⟨hq,_,hd,_⟩ := size_bounds h.hd h.size
  funext i j
  exact Moment.inputGram_eq A.e h.card A.α A.u a x c r s h.hq
    (by omega) h.fixed h.u_ne h.period h.large ha hb hd (support_bound htotal)
    j.val i.val j.property.1 i.property.1 j.property.2 i.property.2

variable [PerfectRing K 2] [NeZero (q ^ d - 1)]

/-- Recover the masked digits by the moment decoder, then undo the mask. -/
theorem Sound.candidate_eq (h : Sound q A)
    (x : ZMod (q ^ d - 1)) (c : ℕ) (t : Fin d → ℕ)
    (he : t = masked q d x.val c) (hv : Valid d k q t A.p) :
    candidate A q (commonPowers (normBase q A.e A.α) x)
      c (decide (t A.p < q / 2)) = x := by
  let a := digits q t A.p
  obtain ⟨ha,hb⟩ := offset_congruences A.p h.even h.group_pos t he hv.ht
  have ho := h.observed_eq a _ _ _ _ ha hb hv.total
  have hr := readPack_correct _ a h.hd h.hq h.size h.distinct h.nonzero
    hv.total hv.ha hv.htot hv.hgap
  dsimp only [candidate]
  unfold commonPowers
  erw [ho, hr, undo_offsets ha, ZMod.natCast_zmod_val]

/-- For a mask satisfying the explicit digit tests, the list contains
the exponent. The direction that works need not be known to the decoder. -/
theorem Sound.mem_answers (h : Sound q A) (x : ZMod (q ^ d - 1)) (m : F × F)
    (hg : Mask.Good d k (fun i =>
      (unpack q d x.val i + Mask.mask A.enc A.ξ m i) % q)) :
    x ∈ answers A q (commonPowers (normBase q A.e A.α) x) m := by
  let c := Mask.mask A.enc A.ξ m
  let t := masked q d x.val (pack q c)
  have hc (i : Fin d) : c i < q := h.hq.symm ▸ (A.enc (m.1 * A.ξ i + m.2)).isLt
  have hq : 0 < q := lt_of_lt_of_le (by decide : 0 < 3) h.radix
  have hbound := fun i => Nat.mod_lt (unpack q d x.val i + c i) hq
  have hw := no_wrap h.k_pos h.hq hg hbound
  have hvalid : Valid d k q t A.p :=
    valid A.p h.hd h.hq h.size hg hbound (carry_bound hq (ZMod.val_lt x) c hc hw)
  exact mem_image.mpr ⟨_, mem_univ _, h.candidate_eq x _ t rfl hvalid⟩

variable [Fintype F]

/-- More than two thirds of all affine masks succeed for each exponent. -/
theorem Sound.covers (h : Sound q A) (x : ZMod (q ^ d - 1)) :
    2 * Fintype.card (F × F) <
      3 * (univ.filter fun m => x ∈ answers A q (commonPowers (normBase q A.e A.α) x) m).card := by
  have hc := Mask.covers A.enc A.ξ (unpack q d x.val) h.hd (h.hq ▸ h.size)
  apply lt_of_lt_of_le hc
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro m hm
  obtain ⟨hm, hg⟩ := mem_filter.mp hm
  refine mem_filter.mpr ⟨hm, h.mem_answers x m ?_⟩
  simpa only [← h.hq] using hg

/-- The quadratic table distinguishes exponents by the odd-group argument. -/
theorem Sound.injective (h : Sound q A) :
    Function.Injective (commonPowers (N := q ^ d - 1) (normBase q A.e A.α)) :=
  commonPowers_injective _ h.groupOdd h.exponent (answers A q) (short A q) h.covers

/-- For every exponent, deterministic validation against the table gives its
standard integer representative. -/
theorem Sound.read [DecidableEq (I → K)] (h : Sound q A) (x : ZMod (q ^ d - 1)) :
    readExponent (normBase q A.e A.α) (answers A q) (commonPowers (normBase q A.e A.α) x) =
      x.val :=
  readExponent_correct _ h.groupOdd h.exponent (answers A q) (short A q) h.covers x

end Algebra

end BinaryLog.Pipeline
