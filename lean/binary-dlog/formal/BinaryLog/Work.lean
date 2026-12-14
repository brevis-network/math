import BinaryLog.DecoderRank
import BinaryLog.Main

/-!
# Weighted sizes of the online search and decoder

This file bounds the number of slots in an explicit weighted schedule.
It also bounds exponent lengths on arbitrary candidate branches. The
weights are defined below. In particular, a dense linear solve of shape
`R × C` gets weight `(1+R+C)^3`. This is a bound in a model of indexed work,
not a bit-time theorem about a Turing machine or Lean's evaluator.

The input field elements are already embedded. The model excludes field
construction, advice generation, certification of the advice and initial
setup of the public parameters.
-/

namespace BinaryLog.Work

open Finset Polynomial Pipeline Reconstruct Reconstruct.ScalarSystem

variable {q d k n : ℕ}

section Schedule

/-- A second moment uses a pair of frequencies and one nonzero point. -/
abbrev Summands (I : Type*) [Field I] (q : ℕ) := Samples q × Samples q × Iˣ

/-- Select one of the two input elements, an affine mask and a correction. -/
abbrev Trials (F : Type*) := Bool × (F × F) × Bool

/-- One round includes the digit loop, second moments, first traces,
dense linear solve, forming mixed columns, locating coefficient entries,
synthetic divisions at the known roots and checking the candidate against
the table. Powers in a summand are charged within that summand. -/
def trial (I : Type*) [Field I] [Fintype I] [DecidableEq I] (q d : ℕ) : ℕ :=
  d +
  Fintype.card (Summands I q) +
  Fintype.card (Samples q) +
  (1 + Fintype.card (Row q d) + Fintype.card (Col q d))^3 +
  Fintype.card (Samples q × Col q d) +
  Fintype.card (Fin (q*d) × Col q d) +
  Fintype.card (Fin d × Fin (q*d) × Fin (q*d)) +
  Fintype.card I

/-- Two initial power tables, one trial for every element, mask
and direction, and a single final congruence. -/
def schedule (F I : Type*) [Fintype F] [Field I] [Fintype I] [DecidableEq I] (q d : ℕ) : ℕ :=
  2 * Fintype.card I + Fintype.card (Trials F) * trial I q d + 1

theorem samples_card (q : ℕ) : Fintype.card (Samples q) = q-2 := by
  simp [Samples, Nat.card_Icc]

theorem trials_card {F : Type*} [Fintype F] (hF : Fintype.card F = q) :
    Fintype.card (Trials F) = 4*q^2 := by
  simp only [Trials, Fintype.card_prod, Fintype.card_bool, hF]
  ring

theorem summands_card {I : Type*} [Field I] [Fintype I] [DecidableEq I]
    (hI : Fintype.card I = q^2) :
    Fintype.card (Summands I q) = (q-2)^2 * (q^2 - 1) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_units, hI, samples_card]
  rw [← mul_assoc, ← sq]

theorem matrix_sizes (hs : 256*d^2 ≤ q) :
    Fintype.card (Row q d) ≤ q^2 ∧ Fintype.card (Col q d) ≤ q^2 := by
  rw [row_count, col_count]
  have hcol : (q-2) * (d*d) ≤ q^2 := by
    rw [← sq, sq q]
    exact Nat.mul_le_mul (Nat.sub_le ..) (by omega)
  refine ⟨?_,hcol⟩
  by_cases hd : d = 0
  · rw [hd]
    simp only [mul_zero, zero_add]
    exact (Nat.sub_le ..).trans (Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) q)
  have he : d*d = (d-1)*d+d := by
    rw [← Nat.succ_mul, show (d-1).succ = d by omega]
  calc
    _ ≤ (q-2)*((d-1)*d) + (q-2)*d :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
        (Nat.le_mul_of_pos_right _ (by omega))
    _ = (q-2)*(d*d) := by rw [← Nat.mul_add, ← he]
    _ ≤ _ := hcol

private theorem dense_bound (hq : 1 ≤ q) (hs : 256*d^2 ≤ q) :
    (1 + Fintype.card (Row q d) + Fintype.card (Col q d))^3 ≤ 27*q^6 := by
  obtain ⟨hr,hc⟩ := matrix_sizes hs
  have h1 : 1 ≤ q^2 := Nat.one_le_pow _ _ hq
  calc
    _ ≤ (3*q^2)^3 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring

theorem trial_bound {I : Type*} [Field I] [Fintype I] [DecidableEq I]
    (hI : Fintype.card I = q^2) (hd : 3 ≤ d) (hs : 256*d^2 ≤ q) :
    trial I q d ≤ 34*q^6 := by
  obtain ⟨hq,hdq,_,_⟩ := size_bounds hd hs
  have hp : 0 < q := by omega
  have h1 : q ≤ q^6 := Nat.le_self_pow (by decide : 6 ≠ (0:ℕ)) _
  have h2 : q^2 ≤ q^6 := Nat.pow_le_pow_right hp (by decide)
  have hd' : d ≤ q := by omega
  have hl : q*d ≤ q^2 := by rw [sq]; exact Nat.mul_le_mul_left q hd'
  have h3 : q*q^2 ≤ q^6 := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  have h4 : q^2*q^2 ≤ q^6 := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp (by decide)
  have h5 : q*(q^2*q^2) ≤ q^6 := by
    rw [← pow_add, ← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  have hcol := (matrix_sizes hs).2
  have hmom : Fintype.card (Summands I q) ≤ q^6 := by
    rw [summands_card hI]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le ..) _) (Nat.sub_le ..)).trans h4
  have hsam : Fintype.card (Samples q) ≤ q := by rw [samples_card]; omega
  have hmix := (Nat.mul_le_mul hsam hcol).trans h3
  have hlookup := (Nat.mul_le_mul hl hcol).trans h4
  have hdiv := (Nat.mul_le_mul hd' (Nat.mul_le_mul hl hl)).trans h5
  have hsolve := dense_bound (by omega : 1 ≤ q) hs
  unfold trial
  rw [Fintype.card_prod (Samples q) (Col q d), Fintype.card_prod (Fin (q*d)) (Col q d),
      Fintype.card_prod (Fin d) (Fin (q*d) × Fin (q*d)),
      Fintype.card_prod (Fin (q*d)) (Fin (q*d)), Fintype.card_fin, Fintype.card_fin, hI]
  omega

/-- A uniform bound on the whole schedule, including unsuccessful masks. -/
theorem schedule_bound {F I : Type*} [Fintype F] [Field I] [Fintype I] [DecidableEq I]
    (hF : Fintype.card F = q) (hI : Fintype.card I = q^2)
    (hd : 3 ≤ d) (hs : 256*d^2 ≤ q) :
    schedule F I q d ≤ 256*q^8 := by
  have hp : 0 < q := by have := (size_bounds hd hs).1; omega
  have h2 : q^2 ≤ q^8 := Nat.pow_le_pow_right hp (by decide)
  have h8 : 0 < q^8 := Nat.pow_pos hp
  rw [schedule, trials_card hF, hI]
  have htotal := Nat.mul_le_mul_left (4*q^2) (trial_bound hI hd hs)
  rw [show 4*q^2*(34*q^6) = 136*q^8 by ring] at htotal
  omega

/-- In terms of the binary input degree, the weighted schedule is at most
`2^96 * n^16`. This statement counts the scalar system by a cubic weight. -/
theorem polynomial {F I : Type*} [Fintype F] [Field I] [Fintype I] [DecidableEq I]
    (hF : Fintype.card F = 2^k) (hI : Fintype.card I = (2^k)^2)
    (b : Size.Bounds n k d) :
    schedule F I (2^k) d ≤ 2^96 * n^16 := by
  calc
    _ ≤ 256 * (2^k)^8 := schedule_bound hF hI b.hd b.hsize
    _ ≤ 256 * (2048*n^2)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b.hq _)
    _ = _ := by ring

end Schedule

section Indices

variable {F I K : Type*} [Field F] [Field I] [Field K]

/-- The union of all candidates cannot force additional verification
beyond the two directions budgeted per affine mask. -/
theorem candidate_count [Fintype F] [Fintype I] [DecidableEq I]
    (A : Data k d F I K) (T : I → K) :
    (univ.biUnion (answers A q T)).card ≤ 2*(2^k)^2 := by
  have hF := (Fintype.card_congr A.enc).trans (Fintype.card_fin _)
  refine card_biUnion_le.trans ?_
  have h := sum_le_card_nsmul univ (fun i => (answers A q T i).card) 2
    (fun i _ => short A q T i)
  rw [card_univ, Fintype.card_prod, hF, smul_eq_mul, mul_comm, ← sq] at h
  exact h

/-- Even a rejected branch can form only a polynomial of bounded degree.
The zero polynomial has multiplicity zero by convention. -/
theorem decode_multiplicity (G : Samples q → Samples q → K) (x : K) :
    (decode q d G).rootMultiplicity x ≤ q*d-1 := by
  by_cases h : decode q d G = 0
  · rw [h,rootMultiplicity_zero]; omega
  have he := natDegree_le_of_dvd (pow_rootMultiplicity_dvd _ x) h
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at he
  exact he.trans (decode_natDegree_le G)

theorem mask_bound (A : Data k d F I K) (m : F × F) :
    Radix.pack (2^k) (Mask.mask A.enc A.ξ m) < (2^k)^d :=
  Radix.pack_lt (by positivity) _ fun i => (A.enc (m.1 * A.ξ i + m.2)).isLt

theorem correction_bound (p : Fin d) (hq : 0 < q) :
    q^p.val * (q/2) ≤ q^d := by
  calc
    _ ≤ q^p.val * q := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    _ = q^(p.val+1) := (pow_succ ..).symm
    _ ≤ _ := Nat.pow_le_pow_right hq p.isLt

theorem frequency_bound (v w : Samples q) : v.val + q*w.val < q^2 := by
  obtain ⟨hl,hu⟩ := v.property
  obtain ⟨_,hw⟩ := w.property
  calc
    _ < q + q*w.val := Nat.add_lt_add_right (by omega) _
    _ = q * (w.val + 1) := by ring
    _ ≤ q^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)

/-- Multiplicities on inconsistent candidate tables need not be radix digits.
This bound uses only the degree of the assembled polynomial. -/
theorem readPack_bound (β : Fin d × Bool → K) (G : Samples q → Samples q → K)
    (hq : 0 < q) (hdq : d ≤ q) :
    readPack β q G ≤ q^(d+3) := by
  let t := fun i : Fin d => (decode q d G).rootMultiplicity (-(β (i,false))⁻¹)
  have hi (i : Fin d) : t i ≤ q*d := (decode_multiplicity G _).trans (Nat.sub_le ..)
  have hsum := sum_le_card_nsmul univ (fun i : Fin d => q^i.val * t i) (q^d * (q*d))
    (fun i _ => Nat.mul_le_mul (Nat.pow_le_pow_right hq i.isLt.le) (hi i))
  rw [card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  refine hsum.trans ?_
  calc
    _ ≤ q * (q^d * (q*q)) :=
      Nat.mul_le_mul hdq (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdq))
    _ = q^(d+3) := by ring

end Indices

section Widths

/-- The radix and degree parameters imply a simple quadratic bit budget. -/
theorem bits_bound (b : Size.Bounds n k d) (hn : 2 ≤ n) (hd : d = 2*n) :
    k * (d+3) + 1 ≤ 32*n^2 := by
  have hk : k ≤ 11 + 2*n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    refine b.hq.trans ?_
    rw [pow_add, Nat.mul_comm 2 n, pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have hmul := Nat.mul_le_mul_right (d+3) hk
  rw [hd] at hmul ⊢
  nlinarith

theorem wide (b : Size.Bounds n k d) (hn : 2 ≤ n) (hd : d = 2*n) :
    (2^k)^(d+3) + (2^k)^d < 2^(32*n^2) := by
  have hq : 1 < 2^k := Nat.one_lt_pow b.hk.ne' (by decide)
  calc
    _ < (2^k)^(d+3) + (2^k)^(d+3) :=
      Nat.add_lt_add_left (Nat.pow_lt_pow_right hq (by omega)) _
    _ = 2^(k*(d+3)+1) := by rw [pow_succ (2 : ℕ) (k*(d+3)), pow_mul, Nat.mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (bits_bound b hn hd)

/-- The larger of the two moment offsets, the Fourier index, the
unreduced packed candidate and the group order all fit the stated width,
even if the moment matrix has no solution. -/
theorem branch_widths {F I K : Type*} [Field F] [Field I] [Field K]
    (A : Data k d F I K) (m : F × F) (v w : Samples (2^k))
    (G : Samples (2^k) → Samples (2^k) → K)
    (b : Size.Bounds n k d) (hn : 2 ≤ n) (hd : d = 2*n) :
    let q := 2^k
    let Δ := q^A.p.val * (q/2)
    Radix.pack q (Mask.mask A.enc A.ξ m) + Δ < 2^(32*n^2) ∧
    v.val + q*w.val < 2^(32*n^2) ∧
    readPack (orbit q d A.e A.α A.u) q G + Δ < 2^(32*n^2) ∧
    q^d - 1 < 2^(32*n^2) := by
  have hwide := wide b hn hd
  have hq : 0 < 2^k := by positivity
  have hsmall : (2^k)^d ≤ (2^k)^(d+3) := Nat.pow_le_pow_right hq (by omega)
  have hsmall' : (2^k)^2 ≤ (2^k)^(d+3) := Nat.pow_le_pow_right hq (by omega)
  have hdq := (size_bounds b.hd b.hsize).2.1
  have hr := readPack_bound (orbit (2^k) d A.e A.α A.u) G hq (by omega)
  have hm := mask_bound A m
  have hf := frequency_bound v w
  have hc := correction_bound A.p hq
  dsimp only
  omega

/-- A conservative variant assigns the full binary width to every slot.
This too is an arithmetic weight, not a bit-operation count. -/
theorem width_weight {F I : Type*} [Fintype F] [Field I] [Fintype I] [DecidableEq I]
    (hF : Fintype.card F = 2^k) (hI : Fintype.card I = (2^k)^2)
    (b : Size.Bounds n k d) :
    schedule F I (2^k) d * (32*n^2) ≤ 2^101*n^18 := by
  refine (Nat.mul_le_mul_right _ (polynomial hF hI b)).trans ?_
  exact le_of_eq (by ring)

end Widths

end BinaryLog.Work
