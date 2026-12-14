import BinaryLog.Execute
import BinaryLog.Work

/-!
# Arithmetic schedule for the executable common-power decoder

The schedule below is an indexed accounting model. Field operations,
integer operations, comparisons, embeddings and a power at a specified
exponent are primitives. The field solver stores the current columns
and the final solution once per trial. The coefficient reader stores
the coefficient list. We allow linear scans for stored column entries
and recomputation of a moment whenever it is used. The bounds count
these slots, not instructions in a particular compiler. Exponents and
the integers in the binomial formula have separate width bounds.
-/

namespace BinaryLog.Execute.Cost

open Finset Reconstruct Reconstruct.ScalarSystem

variable {q d n k : ℕ}

section Elimination

variable {R S K : Type*} [Field K] [DecidableEq K] [Fintype S] [DecidableEq S]

/-- Count the actual columns presented for elimination, including rows
where no pivot exists. -/
def visits (A : Matrix R S K) (cs : List S) : List R → ℕ
  | [] => 0
  | _::rs => (Eliminate.kernel A cs rs).length + visits A cs rs

theorem visits_exact (A : Matrix R S K) (cs : List S) (rs : List R) :
    visits A cs rs = rs.length*cs.length := by
  induction rs with
  | nil => simp [visits]
  | cons r rs ih =>
    rw [visits,Eliminate.kernel_length,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem stored_length (A : Matrix R S K) (cs : List S) (rs : List R) :
    ∀ v ∈ Eliminate.kernel A cs rs, v.entries.length = cs.length := by
  cases rs with
  | nil => simp [Eliminate.kernel,Eliminate.standard,Eliminate.save]
  | cons r rs => simp [Eliminate.kernel,Eliminate.eliminate,Eliminate.save]

/-- Exact list lengths for the augmented decoder matrix. -/
theorem decoder_visits (A : Matrix (Row q d) (Col q d) K) (b : Row q d → K) :
    visits (Eliminate.augment A b) (none :: (cols q d).map some) (rows q d) =
      Fintype.card (Row q d) * (Fintype.card (Col q d)+1) := by
  rw [visits_exact,List.length_cons,List.length_map,(index_lengths q d).1,
    (index_lengths q d).2]

end Elimination

/-- A pivot scan and all updated entries, allowing a fresh scalar
product for each update, plus the final pivot and the initial basis.
The matrix has r rows and c columns before augmentation. -/
def elimination (r c : ℕ) := 8*(r+1)*(c+2)^3

/-- At each of u coefficient indices scan c positions. At the first
match form a sum with at most q terms. A quadratic allowance per term
also permits rescanning the final pivot columns. -/
def coefficients (q c u : ℕ) := 4*u*((c+2)+q*(c+2)^2)

/-- The Taylor sum has u terms at each of u indices for each of the
d roots. The per-slot weight includes the two factorial loops. -/
def taylor (d u : ℕ) := 8*d*u*u

/-- The remaining positions allow for masks, offsets and final
candidate verification. Here z is the number of sample elements. -/
def slots (z q d r c u : ℕ) :=
  elimination r c + coefficients q c u + taylor d u + 8*(z+d+1)

/-- A slot allows a field sum over the z sample points with its
fixed number of powers, n squarings for a trace root, linear column
and coefficient lookups, scalar indices and factorial products. -/
def slotWeight (n z q d c u : ℕ) := 128*(n+z+c+u+q+d+1)

def trial (I : Type*) [Fintype I] (n q d : ℕ) : ℕ :=
  let r := (rows q d).length
  let c := (cols q d).length
  let u := q*d-1
  slotWeight n (Fintype.card I) q d c u * slots (Fintype.card I) q d r c u

/-- Two common-power tables, all masks and correction directions for
both inputs, followed by one linear congruence. -/
def schedule (F I : Type*) [Fintype F] [Fintype I] (n q d : ℕ) : ℕ :=
  2*Fintype.card I + Fintype.card (Work.Trials F)*trial I n q d + 1

private theorem slots_le {r c u : ℕ} (hq : 3 ≤ q) (hd : d ≤ q)
    (hr : r ≤ q^2) (hc : c ≤ q^2) (hu : u ≤ q^2) :
    slots (q^2) q d r c u ≤ 256*q^8 := by
  have hp : 0 < q := by omega
  have hq₂ : q ≤ q^2 := Nat.le_self_pow (by decide) _
  have hr' : r+1 ≤ 2*q^2 := by omega
  have hc' : c+2 ≤ 2*q^2 := by omega
  have hs : q^2+d+1 ≤ 3*q^2 := by omega
  have h₂ : q^2 ≤ q^8 := Nat.pow_le_pow_right hp (by decide)
  have h₄ : q^4 ≤ q^8 := Nat.pow_le_pow_right hp (by decide)
  have h₅ : q^5 ≤ q^8 := Nat.pow_le_pow_right hp (by decide)
  have h₇ : q^7 ≤ q^8 := Nat.pow_le_pow_right hp (by decide)
  unfold slots elimination coefficients taylor
  calc
    _ ≤ 8*(2*q^2)*(2*q^2)^3 + 4*q^2*((2*q^2)+q*(2*q^2)^2) +
        8*q*q^2*q^2 + 8*(3*q^2) := by gcongr
    _ = 128*q^8 + 8*q^4 + 16*q^7 + 8*q^5 + 24*q^2 := by ring
    _ ≤ 256*q^8 := by omega

private theorem weight_le {c u : ℕ} (n : ℕ) (hq : 3 ≤ q) (hd : d ≤ q)
    (hc : c ≤ q^2) (hu : u ≤ q^2) :
    slotWeight n (q^2) q d c u ≤ 768*(n+1)*q^2 := by
  have ht : q ≤ q^2 := Nat.le_self_pow (by decide) _
  have hn : n ≤ n*q^2 := Nat.le_mul_of_pos_right _ (by omega)
  rw [slotWeight,Nat.mul_assoc 768,Nat.succ_mul n (q^2)]
  omega

theorem trial_bound {I : Type*} [Fintype I] (n : ℕ) (hI : Fintype.card I=q^2)
    (hd : 3 ≤ d) (hs : 256*d^2 ≤ q) :
    trial I n q d ≤ 196608*(n+1)*q^10 := by
  obtain ⟨hq,hd',_,_⟩ := Pipeline.size_bounds hd hs
  have hle : d ≤ q := by omega
  have hu : q*d-1 ≤ q^2 := (Nat.sub_le _ _).trans (by
    rw [sq]; exact Nat.mul_le_mul_left _ hle)
  obtain ⟨hr,hc⟩ := Work.matrix_sizes hs
  simp only [trial,hI,(index_lengths q d).1,(index_lengths q d).2]
  exact (Nat.mul_le_mul (weight_le n hq hle hc hu)
    (slots_le hq hle hr hc hu)).trans_eq (by ring)

/-- Uniform size bound for the two-input schedule, including masks
which return incorrect candidates. -/
theorem schedule_bound {F I : Type*} [Fintype F] [Fintype I] (n : ℕ)
    (hF : Fintype.card F=q) (hI : Fintype.card I=q^2)
    (hd : 3 ≤ d) (hs : 256*d^2 ≤ q) :
    schedule F I n q d ≤ 2^20*(n+1)*q^12 := by
  have hq : 0 < q := by have := (Pipeline.size_bounds hd hs).1; omega
  have hq₂ : 0 < q^2 := Nat.pow_pos hq
  have hbig : q^2 ≤ (n+1)*q^12 :=
    (Nat.pow_le_pow_right hq (by decide : 2 ≤ 12)).trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [schedule,hI,Work.trials_card hF]
  have ht := Nat.mul_le_mul_left (4*q^2) (trial_bound n hI hd hs)
  rw [show 4*q^2*(196608*(n+1)*q^10) = 786432*((n+1)*q^12) by ring] at ht
  rw [Nat.mul_assoc (2^20)]
  omega

section Widths

/-- Both products entering the concrete binomial evaluation have
at most N²+1 bits. This includes the case k > i. -/
theorem binomial_width {i j N : ℕ} (hi : i < N) (hj : j < N) :
    i.descFactorial j ≤ 2^(N^2) ∧ j.factorial ≤ 2^(N^2) ∧
      Nat.fast_choose i j ≤ 2^(N^2) := by
  have hp : 0 < N := by omega
  have ht : N^j ≤ 2^(N^2) := by
    rw [sq N,pow_mul]
    exact (Nat.pow_le_pow_right hp hj.le).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have hd := (Nat.descFactorial_le_pow i j).trans ((Nat.pow_le_pow_left hi.le _).trans ht)
  exact ⟨hd,(Nat.factorial_le_pow j).trans ((Nat.pow_le_pow_left hj.le _).trans ht),
    (Nat.div_le_self _ _).trans hd⟩

variable {F I K : Type*} [Field F] [Field I] [Field K] [DecidableEq K]

/-- Bound even an output on an inconsistent Gram table. -/
theorem readDigits_bound (n : ℕ) (β : Fin d × Bool → K)
    (G : Samples q → Samples q → K) (hq : 3 ≤ q) (hd : 3 ≤ d) (hdq : d ≤ q) :
    readDigits n β q G ≤ q^(d+3) := by
  let c := readCoefficients n d G
  let t := fun i : Fin d => multAt c.read (-(β (i,false))⁻¹)
  have hp : 0 < q*d-1 := by
    have := Nat.mul_le_mul hq hd
    omega
  have hi (i : Fin d) : t i ≤ q*d := (multAt_lt _ _ hp).le.trans (Nat.sub_le ..)
  have hq' : 0 < q := by omega
  have hsum := sum_le_card_nsmul univ (fun i : Fin d => q^i.val * t i) (q^d * (q*d))
    (fun i _ => Nat.mul_le_mul (Nat.pow_le_pow_right hq' i.isLt.le) (hi i))
  rw [card_univ,Fintype.card_fin,smul_eq_mul] at hsum
  refine hsum.trans ?_
  calc
    _ ≤ q*(q^d*(q*q)) :=
      Nat.mul_le_mul hdq (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdq))
    _ = q^(d+3) := by ring

/-- A common width for masked shifts, Fourier indices and raw candidates.
The ambient binary degree n may be larger than the decoder degree. -/
theorem branch_widths (n : ℕ) (D : Pipeline.Data k d F I K)
    (m : F × F) (v w : Samples q) (G : Samples q → Samples q → K)
    (hs : q = 2^k) (hd : 3 ≤ d) (hsize : 256*d^2 ≤ q) (hn : q^d ≤ 2^n) :
    let Δ := q^D.p.val*(q/2)
    Radix.pack q (Mask.mask D.enc D.ξ m)+Δ < 2^(2*n+1) ∧
    v.val+q*w.val < 2^(2*n+1) ∧
    readDigits n (orbit q d D.e D.α D.u) q G + Δ < 2^(2*n+1) ∧
    q^d-1 < 2^(2*n+1) := by
  obtain ⟨hq,hdq,_,_⟩ := Pipeline.size_bounds hd hsize
  have hq' : 0 < q := by omega
  have h₁ : q^d < q^(d+3) := Nat.pow_lt_pow_right (by omega) (by omega)
  have h₂ : q^2 ≤ q^d := Nat.pow_le_pow_right hq' (by omega)
  have hw : q^(d+3)+q^(d+3) ≤ 2^(2*n+1) := by
    rw [pow_succ (2:ℕ) (2*n),Nat.mul_comm 2 n,pow_mul,← Nat.mul_two]
    apply Nat.mul_le_mul_right
    refine (Nat.pow_le_pow_right hq' (by omega : d+3 ≤ d*2)).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left hn _
  have hr := readDigits_bound n (orbit q d D.e D.α D.u) G hq hd (by omega)
  have hm : Radix.pack q (Mask.mask D.enc D.ξ m) < q^d := by
    rw [hs]
    exact Work.mask_bound D m
  have hf := Work.frequency_bound v w
  have hc := Work.correction_bound D.p hq'
  dsimp only
  omega

/-- At most two returned candidates per affine mask, including on
arbitrary input tables. -/
theorem candidate_count [Fintype F] [Fintype I] [DecidableEq I]
    (n q : ℕ) (D : Pipeline.Data k d F I K) (T : I → K) :
    (univ.biUnion (answers n D q T)).card ≤ 2*(2^k)^2 := by
  have hF := (Fintype.card_congr D.enc).trans (Fintype.card_fin _)
  refine card_biUnion_le.trans ?_
  have h := sum_le_card_nsmul univ (fun i => (answers n D q T i).card) 2
    (fun i _ => Execute.short n D q T i)
  rw [card_univ,Fintype.card_prod,hF,smul_eq_mul,mul_comm,← sq] at h
  exact h

end Widths

end BinaryLog.Execute.Cost
