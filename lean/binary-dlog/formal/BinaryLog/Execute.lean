import BinaryLog.ReadCoefficients
import BinaryLog.Main

/-!
# Executable recovery from the supplied table

The parameter `n` is the binary degree of the ambient field. It fixes
the number of squarings for the first traces. The matrices, coefficient
vectors and root multiplicities are computed by finite algorithms. The
public field presentations, embeddings and exponent table are inputs.
-/

namespace BinaryLog

theorem Correct.unique {H : Type*} [Monoid H] {g h : H} {a b : Option ℕ}
    (ha : Correct g h a) (hb : Correct g h b) : a = b := by
  cases a <;> cases b <;> simp only [Correct] at ha hb
  · rfl
  · exact (ha ⟨_,hb.1⟩).elim
  · exact (hb ⟨_,ha.1⟩).elim
  · exact congrArg some (Nat.le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1))

namespace Execute

open Finset Reconstruct Reconstruct.ScalarSystem Pipeline Digits Radix

variable {K I F : Type*} [Field K] [DecidableEq K] [Field I] [Field F]
  {n k q d : ℕ}

/-- Read and pack the multiplicities of the first orbit. -/
def readDigits (n : ℕ) (β : Fin d × Bool → K) (q : ℕ)
    (G : Samples q → Samples q → K) : ℕ :=
  let C := readCoefficients n d G
  pack q fun i => multAt C.read (-(β (i,false))⁻¹)

variable [Fintype I] [DecidableEq I]

/-- One correction direction for a fixed affine mask. -/
def candidate (n : ℕ) (A : Data k d F I K) (q : ℕ) (T : I → K) (c : ℕ) (b : Bool) :
    ZMod (q^d-1) :=
  let Δ := q ^ A.p.val * (q / 2)
  let r := if b then 0 else Δ
  let s := if b then Δ else 0
  let G := observed A q T c r s
  let z := readDigits n (orbit q d A.e A.α A.u) q G
  ((z + r : ℕ) : ZMod (q^d-1)) - c

def answers (n : ℕ) (A : Data k d F I K) (q : ℕ) (T : I → K) (m : F × F) :
    Finset (ZMod (q^d-1)) :=
  univ.image (candidate n A q T (pack q (Mask.mask A.enc A.ξ m)))

theorem short (n : ℕ) (A : Data k d F I K) (q : ℕ) (T : I → K) (m : F × F) :
    (answers n A q T m).card ≤ 2 := by
  unfold answers
  exact card_image_le.trans (by simp)

variable {A : Data k d F I K} [Fintype K] [CharP K 2] [PerfectRing K 2]

omit [DecidableEq I] in
/-- The concrete recovery agrees with the mathematical reconstruction
on every valid digit pattern. -/
theorem readDigits_correct (hK : Fintype.card K = 2^n) (h : Sound q A)
    {t : Fin d → ℕ} (hv : Valid d k q t A.p) :
    let β := orbit q d A.e A.α A.u
    let a := digits q t A.p
    readDigits n β q (gram (sample (Gap.factors β a).coeff q d)) =
      pack q (fun i => a (i,false)) := by
  intro β a
  obtain ⟨hl,hu,_,hh⟩ := size_bounds h.hd h.size
  have hsp : Spans (Gap.factors β a).coeff q d := by
    refine Hasse.augmented_span β a k q d (2*d*(d+2)+3) h.hq (by have := h.hd; omega)
      hu h.distinct h.nonzero ?_ ?_ hv.ha hv.htot hv.hgap
    · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      nlinarith
    · nlinarith
  have hp : (Gap.factors β a).natDegree + 1 < q*d := by
    rw [Gap.factors_degree h.nonzero,Nat.mul_comm q d]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hh _)
      (support_bound (show (∑ i, a i) + q/2 = d*(q-1) from hv.total))
  simp only [readDigits,readMultiplicity_eq hK _ h.hd hl hp hsp,
    Gap.factors_multiplicity β h.distinct h.nonzero a]

variable [NeZero (q^d-1)]

theorem candidate_eq (hK : Fintype.card K = 2^n) (h : Sound q A)
    (x : ZMod (q^d-1)) (c : ℕ) (t : Fin d → ℕ)
    (he : t = masked q d x.val c) (hv : Valid d k q t A.p) :
    candidate n A q (commonPowers (normBase q A.e A.α) x)
      c (decide (t A.p < q / 2)) = x := by
  let a := digits q t A.p
  obtain ⟨ha,hb⟩ := offset_congruences A.p h.even h.group_pos t he hv.ht
  have ho := h.observed_eq a _ _ _ _ ha hb hv.total
  have hr := readDigits_correct hK h hv
  dsimp only [candidate]
  unfold commonPowers
  erw [ho,hr,undo_offsets ha,ZMod.natCast_zmod_val]

theorem mem_answers (hK : Fintype.card K = 2^n) (h : Sound q A)
    (x : ZMod (q^d-1)) (m : F × F)
    (hg : Mask.Good d k (fun i =>
      (unpack q d x.val i + Mask.mask A.enc A.ξ m i) % q)) :
    x ∈ answers n A q (commonPowers (normBase q A.e A.α) x) m := by
  let c := Mask.mask A.enc A.ξ m
  let t := masked q d x.val (pack q c)
  have hc (i : Fin d) : c i < q := h.hq.symm ▸ (A.enc (m.1 * A.ξ i + m.2)).isLt
  have hq : 0 < q := lt_of_lt_of_le (by decide : 0 < 3) h.radix
  have hbound := fun i => Nat.mod_lt (unpack q d x.val i + c i) hq
  have hw := no_wrap h.k_pos h.hq hg hbound
  have hvalid : Valid d k q t A.p :=
    valid A.p h.hd h.hq h.size hg hbound (carry_bound hq (ZMod.val_lt x) c hc hw)
  exact mem_image.mpr ⟨_,mem_univ _,candidate_eq hK h x _ t rfl hvalid⟩

variable [Fintype F]

theorem covers (hK : Fintype.card K = 2^n) (h : Sound q A) (x : ZMod (q^d-1)) :
    2 * Fintype.card (F × F) < 3 *
      (univ.filter fun m => x ∈ answers n A q (commonPowers (normBase q A.e A.α) x) m).card := by
  have hc := Mask.covers A.enc A.ξ (unpack q d x.val) h.hd (h.hq ▸ h.size)
  apply lt_of_lt_of_le hc
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro m hm
  obtain ⟨hm,hg⟩ := mem_filter.mp hm
  refine mem_filter.mpr ⟨hm,mem_answers hK h x m ?_⟩
  simpa only [← h.hq] using hg

/-- Execute all masks and both correction directions and validate each
candidate against the common-power table. -/
def read (n : ℕ) (A : Data k d F I K) (q : ℕ) (T : I → K) : ℕ :=
  readExponent (normBase q A.e A.α) (answers n A q) T

theorem read_correct (hK : Fintype.card K = 2^n) (h : Sound q A)
    (x : ZMod (q^d-1)) :
    read n A q (commonPowers (normBase q A.e A.α) x) = x.val :=
  readExponent_correct _ h.groupOdd h.exponent (answers n A q)
    (short n A q) (covers hK h) x

/-- Solve with a single table of norm coordinates and two input elements. -/
def solve (n : ℕ) (A : Data k d F I K) (q L B : ℕ) (logs : I → ℕ)
    (g h : K) : Option ℕ :=
  solveWithAdvice (normBase q A.e A.α) (answers n A q) L B logs g h

variable {L B : ℕ} [NeZero L]

theorem solve_correct (hK : Fintype.card K = 2^n) (hA : Sound q A)
    (hBL : B*L = q^d-1) (hB : 0 < B) {γ : K} (hγ : γ^L = 1)
    {logs : I → ℕ} (hlogs : ∀ i, γ ^ logs i = normBase q A.e A.α i ^ B)
    (g h : K) (hg : g^L = 1) (hh : h^L = 1) :
    Correct g h (solve n A q L B logs g h) :=
  solveWithAdvice_correct _ hA.groupOdd hA.exponent _ (short n A q) (covers hK hA)
    hBL hB _ hγ logs hlogs g h hg hh

/-- Equality on valid inputs suffices even when different linear solutions
produce different candidates for a rejected mask. -/
theorem solve_eq (hK : Fintype.card K = 2^n) (hA : Sound q A)
    (hBL : B*L = q^d-1) (hB : 0 < B) {γ : K} (hγ : γ^L = 1)
    {logs : I → ℕ} (hlogs : ∀ i, γ ^ logs i = normBase q A.e A.α i ^ B)
    (g h : K) (hg : g^L = 1) (hh : h^L = 1) :
    solve n A q L B logs g h =
      solveWithAdvice (normBase q A.e A.α) (Pipeline.answers A q) L B logs g h :=
  (solve_correct hK hA hBL hB hγ hlogs g h hg hh).unique
    (solveWithAdvice_correct _ hA.groupOdd hA.exponent _ (Pipeline.short A q) hA.covers
      hBL hB _ hγ logs hlogs g h hg hh)

end Execute

end BinaryLog
