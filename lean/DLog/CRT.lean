import Mathlib

/-!
# Streaming Chinese remainder reconstruction

The quotient correction is proved using natural-number inequalities only.  Products
in `recover` are formed in the target residue rings, so no full integer lift is an
input to the reconstruction.
-/

namespace DLog.CRT

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The product of all moduli except the one at index `i`. -/
def cofactor (s : Finset ι) (r : ι → ℕ) (i : ι) : ℕ :=
  ∏ j ∈ s.erase i, r j

/-- Sum of the individually truncated fixed-point fractions. -/
def scaledSum (s : Finset ι) (r a : ι → ℕ) (P : ℕ) : ℕ :=
  ∑ i ∈ s, P * a i / r i

/-- Nearest-integer correction, also for odd `P`. -/
def correction (s : Finset ι) (r a : ι → ℕ) (P : ℕ) : ℕ :=
  (scaledSum s r a P + P / 2) / P

variable {s : Finset ι} {r a : ι → ℕ} {Z P : ℕ}

omit [DecidableEq ι] in
private theorem modulus_pos (hZ : 4 * Z < ∏ i ∈ s, r i) :
    ∀ i ∈ s, 0 < r i := by
  have hM : 0 < ∏ i ∈ s, r i := lt_of_le_of_lt (Nat.zero_le _) hZ
  exact fun i hi => Nat.pos_of_ne_zero (prod_ne_zero_iff.mp hM.ne' i hi)

private theorem modEq_prod {x y : ℕ}
    (hcop : Set.Pairwise (↑s : Set ι) (fun i j => Nat.Coprime (r i) (r j)))
    (h : ∀ i ∈ s, x ≡ y [MOD r i]) :
    x ≡ y [MOD ∏ i ∈ s, r i] := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using (Nat.modEq_one (a := x) (b := y))
  | @insert i t hi ih =>
    have hsub : (↑t : Set ι) ⊆ ↑(insert i t : Finset ι) :=
      fun _ hj => mem_insert_of_mem hj
    have hprod : (r i).Coprime (∏ j ∈ t, r j) := by
      refine Nat.Coprime.prod_right fun j hj => ?_
      exact hcop (mem_insert_self i t) (hsub hj) (fun e => hi (e ▸ hj))
    rw [prod_insert hi, ← Nat.modEq_and_modEq_iff_modEq_mul hprod]
    exact ⟨h i (mem_insert_self i t), ih (hcop.mono hsub) (fun j hj => h j (hsub hj))⟩

/-- The unreduced CRT sum has the correct residue at every modulus. -/
theorem sum_modEq
    (hcop : Set.Pairwise (↑s : Set ι) (fun i j => Nat.Coprime (r i) (r j)))
    (ha : ∀ i ∈ s, a i * cofactor s r i ≡ Z [MOD r i]) :
    (∑ i ∈ s, a i * cofactor s r i) ≡ Z [MOD ∏ i ∈ s, r i] := by
  apply modEq_prod hcop
  intro i hi
  refine Nat.ModEq.trans (Nat.sum_modEq_single (fun h => (h hi).elim) ?_) (ha i hi)
  intro j _ hji
  exact Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (dvd_prod_of_mem r (mem_erase.mpr ⟨hji.symm, hi⟩)) _)

private theorem term_bounds {i : ι} (hi : i ∈ s) (hr : 0 < r i) :
    P * a i / r i * (∏ j ∈ s, r j) ≤ P * (a i * cofactor s r i) ∧
    P * (a i * cofactor s r i) ≤ P * a i / r i * (∏ j ∈ s, r j) + (∏ j ∈ s, r j) := by
  rw [← mul_prod_erase s r hi]
  unfold cofactor
  constructor
  · rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  · have h := Nat.mul_le_mul_right (∏ j ∈ s.erase i, r j) (Nat.lt_mul_div_succ (P * a i) hr).le
    linarith only [h]

/-- Each fixed-point truncation loses at most one unit.  Multiply through by
the common denominator to keep every quantity integral. -/
theorem scaledSum_bounds (hr : ∀ i ∈ s, 0 < r i) :
    scaledSum s r a P * (∏ j ∈ s, r j) ≤ P * (∑ i ∈ s, a i * cofactor s r i) ∧
    P * (∑ i ∈ s, a i * cofactor s r i) ≤
      scaledSum s r a P * (∏ j ∈ s, r j) + s.card * (∏ j ∈ s, r j) := by
  unfold scaledSum
  rw [sum_mul, mul_sum]
  refine ⟨sum_le_sum (fun i hi => (term_bounds hi (hr i hi)).1), ?_⟩
  rw [← Nat.nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_le_sum (fun i hi => (term_bounds hi (hr i hi)).2)

private theorem rounded_division {T M q n : ℕ}
    (hZ : 4 * Z < M) (hP : 0 < P) (hprec : 8 * n ≤ P)
    (hlo : T * M ≤ P * (Z + M * q)) (hhi : P * (Z + M * q) ≤ T * M + n * M) :
    (T + P / 2) / P = q := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hZ
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ hM
    have h := Nat.mul_le_mul_right M (show n ≤ P / 2 by omega)
    linarith only [hhi, h, Nat.zero_le (P * Z)]
  · apply Nat.lt_of_mul_lt_mul_right (a := M)
    have hz := Nat.mul_lt_mul_of_pos_left hZ hP
    have hh := Nat.mul_le_mul_right M (Nat.div_mul_le_self P 2)
    linarith only [hlo, hz, hh, Nat.zero_le (P * M)]

/-- For any nonnegative representatives satisfying the local congruences, the
rounded correction is exactly the number of full periods in the CRT sum. -/
theorem sum_eq_add_correction_mul
    (hcop : Set.Pairwise (↑s : Set ι) (fun i j => Nat.Coprime (r i) (r j)))
    (hZ : 4 * Z < ∏ i ∈ s, r i)
    (ha : ∀ i ∈ s, a i * cofactor s r i ≡ Z [MOD r i])
    (hP : 0 < P) (hprec : 8 * s.card ≤ P) :
    (∑ i ∈ s, a i * cofactor s r i) = Z + correction s r a P * (∏ i ∈ s, r i) := by
  let M := ∏ i ∈ s, r i
  let S := ∑ i ∈ s, a i * cofactor s r i
  have hlt : Z < M := by unfold M; omega
  have hsm : S % M = Z := (show S % M = Z % M from sum_modEq hcop ha).trans
    (Nat.mod_eq_of_lt hlt)
  have hq := Nat.mod_add_div S M
  rw [hsm] at hq
  obtain ⟨hlo, hhi⟩ := scaledSum_bounds (P := P) (a := a) (modulus_pos hZ)
  have hk : correction s r a P = S / M := by
    apply rounded_division (M := M) hZ hP hprec
    · rw [hq]
      exact hlo
    · rw [hq]
      exact hhi
  rw [hk, mul_comm (S / M)]
  exact hq.symm

/-- Reduced coefficient computed solely from the local input residue and the
product of other moduli in the local residue ring. -/
def coefficient (s : Finset ι) (r b : ι → ℕ) (i : ι) : ℕ :=
  ((b i : ZMod (r i)) * (∏ j ∈ s.erase i, (r j : ZMod (r i)))⁻¹).val

variable {b : ι → ℕ}

/-- A reduced representative always exists when the local modulus is positive. -/
theorem coefficient_spec
    (hcop : Set.Pairwise (↑s : Set ι) (fun i j => Nat.Coprime (r i) (r j)))
    {i : ι} (hi : i ∈ s) (hr : 0 < r i) :
    coefficient s r b i < r i ∧ coefficient s r b i * cofactor s r i ≡ b i [MOD r i] := by
  let : NeZero (r i) := NeZero.of_pos hr
  have hu : IsUnit (cofactor s r i : ZMod (r i)) := by
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    refine Nat.Coprime.prod_left fun j hj => ?_
    exact hcop (mem_erase.mp hj).2 hi (mem_erase.mp hj).1
  refine ⟨ZMod.val_lt _, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_mul, coefficient, ZMod.natCast_zmod_val, ← Nat.cast_prod, mul_assoc]
  unfold cofactor at hu ⊢
  rw [ZMod.inv_mul_of_unit _ hu, mul_one]

theorem exists_coefficients (Z : ℕ)
    (hcop : Set.Pairwise (↑s : Set ι) (fun i j => Nat.Coprime (r i) (r j)))
    (hr : ∀ i ∈ s, 0 < r i) :
    ∃ a : ι → ℕ, ∀ i ∈ s, a i < r i ∧ a i * cofactor s r i ≡ Z [MOD r i] :=
  ⟨coefficient s r (fun _ => Z), fun i hi => coefficient_spec hcop hi (hr i hi)⟩

/-- Apply the integer correction inside the target ring.  This works for
every target modulus, even if it shares factors with the auxiliary moduli. -/
def combine (s : Finset ι) (r a : ι → ℕ) (P p : ℕ) : ZMod p :=
  (∑ i ∈ s, (a i : ZMod p) * ∏ j ∈ s.erase i, (r j : ZMod p)) -
    (correction s r a P : ZMod p) * (∏ i ∈ s, (r i : ZMod p))

theorem combine_eq (p : ℕ)
    (hcop : Set.Pairwise (↑s : Set ι) (fun i j => Nat.Coprime (r i) (r j)))
    (hZ : 4 * Z < ∏ i ∈ s, r i)
    (ha : ∀ i ∈ s, a i * cofactor s r i ≡ Z [MOD r i])
    (hP : 0 < P) (hprec : 8 * s.card ≤ P) :
    combine s r a P p = (Z : ZMod p) := by
  have h := congrArg (fun x : ℕ => (x : ZMod p))
    (sum_eq_add_correction_mul hcop hZ ha hP hprec)
  unfold combine
  apply sub_eq_iff_eq_add.mpr
  simpa only [cofactor, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod] using h

/-- Streaming CRT from the local residues `b` to a nonnegative residue modulo `p`. -/
def recover (s : Finset ι) (r b : ι → ℕ) (P p : ℕ) : ℕ :=
  (combine s r (coefficient s r b) P p).val

/-- The algorithm needs the input residues and no knowledge of `Z` itself. -/
theorem recover_eq_mod (p : ℕ)
    (hcop : Set.Pairwise (↑s : Set ι) (fun i j => Nat.Coprime (r i) (r j)))
    (hZ : 4 * Z < ∏ i ∈ s, r i)
    (hb : ∀ i ∈ s, b i ≡ Z [MOD r i])
    (hP : 0 < P) (hprec : 8 * s.card ≤ P) :
    recover s r b P p = Z % p := by
  have ha : ∀ i ∈ s, coefficient s r b i * cofactor s r i ≡ Z [MOD r i] :=
    fun i hi => (coefficient_spec hcop hi (modulus_pos hZ i hi)).2.trans (hb i hi)
  rw [recover, combine_eq p hcop hZ ha hP hprec, ZMod.val_natCast]

/-! ## Ordered scans

A list specifies the enumeration order.  The inner scan reads the same order
again to compute two small cofactor residues simultaneously. -/

/-- One inner scan with the two running products modulo `p` and `r i`. -/
def scanCofactors (xs : List ι) (r : ι → ℕ) (i : ι) (p : ℕ) : ZMod p × ZMod (r i) :=
  xs.foldl (fun t j => if j = i then t else (t.1 * r j, t.2 * r j)) (1, 1)

variable {xs ys : List ι}

private theorem scanCofactors_eq (hx : xs.Nodup) (i : ι) (p : ℕ) :
    scanCofactors xs r i p =
      (∏ j ∈ xs.toFinset.erase i, (r j : ZMod p),
       ∏ j ∈ xs.toFinset.erase i, (r j : ZMod (r i))) := by
  induction xs using List.reverseRecOn with
  | nil => simp [scanCofactors]
  | append_singleton zs j ih =>
    obtain ⟨hj, hz⟩ := List.nodup_cons.mp (List.nodup_append_comm.mp hx)
    specialize ih hz
    unfold scanCofactors at ih ⊢
    rw [List.foldl_append, ih, show (zs ++ [j]).toFinset = insert j zs.toFinset by simp]
    by_cases h : j = i
    · subst j
      simp
    · have hj' : j ∉ zs.toFinset.erase i :=
        fun hm => hj (List.mem_toFinset.mp (mem_erase.mp hm).2)
      simp [h, erase_insert_of_ne h, prod_insert hj', mul_comm]

/-- The outer scan keeps one natural number and two residues modulo `p`. -/
structure State (p : ℕ) where
  truncated : ℕ
  weighted : ZMod p
  modulus : ZMod p

/-- Process indices in `ys`, using `xs` for the full inner scans. -/
def scan (xs : List ι) (r b : ι → ℕ) (P p : ℕ) (ys : List ι) : State p :=
  ys.foldl (fun t i =>
    let c := scanCofactors xs r i p
    let ai := ((b i : ZMod (r i)) * c.2⁻¹).val
    ⟨t.truncated + P * ai / r i, t.weighted + ai * c.1, t.modulus * r i⟩) ⟨0, 0, 1⟩

theorem scan_eq (hx : xs.Nodup) (hy : ys.Nodup) (p : ℕ) :
    scan xs r b P p ys =
      ⟨scaledSum ys.toFinset r (coefficient xs.toFinset r b) P,
       ∑ i ∈ ys.toFinset, (coefficient xs.toFinset r b i : ZMod p) *
         ∏ j ∈ xs.toFinset.erase i, (r j : ZMod p),
       ∏ i ∈ ys.toFinset, (r i : ZMod p)⟩ := by
  induction ys using List.reverseRecOn with
  | nil => simp [scan, scaledSum]
  | append_singleton zs i ih =>
    obtain ⟨hi, hz⟩ := List.nodup_cons.mp (List.nodup_append_comm.mp hy)
    specialize ih hz
    have hi' : i ∉ zs.toFinset := fun hm => hi (List.mem_toFinset.mp hm)
    unfold scan at ih ⊢
    rw [List.foldl_append, ih, show (zs ++ [i]).toFinset = insert i zs.toFinset by simp]
    simp [scaledSum, sum_insert hi', prod_insert hi', scanCofactors_eq hx, coefficient,
      add_comm, mul_comm]

/-- At any prefix the only unrestricted accumulator is bounded by the number
of processed indices times `P - 1`. -/
theorem scan_truncated_le (hx : xs.Nodup) (hy : ys.Nodup) (p : ℕ) :
    (scan xs r b P p ys).truncated ≤ ys.length * (P - 1) := by
  rw [scan_eq hx hy, ← List.toFinset_card_of_nodup hy, ← Nat.nsmul_eq_mul]
  dsimp only [scaledSum]
  apply sum_le_card_nsmul
  intro i _
  rcases Nat.eq_zero_or_pos P with hP | hP
  · simp [hP]
  rcases Nat.eq_zero_or_pos (r i) with hr | hr
  · simp [hr]
  let : NeZero (r i) := NeZero.of_pos hr
  have ha : coefficient xs.toFinset r b i < r i := ZMod.val_lt _
  exact Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul hr).mpr (Nat.mul_lt_mul_of_pos_left ha hP))

/-- Finish the scan with one rounded integer division and one modular subtraction. -/
def stream (xs : List ι) (r b : ι → ℕ) (P p : ℕ) : ℕ :=
  let t := scan xs r b P p xs
  let k := (t.truncated + P / 2) / P
  (t.weighted - (k : ZMod p) * t.modulus).val

theorem stream_eq_recover (hx : xs.Nodup) (p : ℕ) :
    stream xs r b P p = recover xs.toFinset r b P p := by
  unfold stream
  rw [scan_eq hx hx]
  rfl

/-- The ordered algorithm recovers the target residue in any enumeration
without repetitions. -/
theorem stream_eq_mod (p : ℕ) (hx : xs.Nodup)
    (hcop : Set.Pairwise (↑xs.toFinset : Set ι) (fun i j => Nat.Coprime (r i) (r j)))
    (hZ : 4 * Z < ∏ i ∈ xs.toFinset, r i)
    (hb : ∀ i ∈ xs, b i ≡ Z [MOD r i])
    (hP : 0 < P) (hprec : 8 * xs.length ≤ P) :
    stream xs r b P p = Z % p := by
  rw [stream_eq_recover hx]
  apply recover_eq_mod p hcop hZ _ hP
  · rwa [List.toFinset_card_of_nodup hx]
  · simpa using hb

end DLog.CRT
