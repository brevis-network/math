import Mathlib

/-!
# One evaluation per auxiliary prime, using products of block multipliers

Each short vector is expressed as a lattice member in the power basis.
A multiplier from one block suffices to replace a polynomial by a single
scalar evaluation at every prime of that block. The product of all the
multipliers has a unit coordinate modulo the prime power. This file
proves these algebraic facts and the signed CRT recovery step.

The main theorem constructs a recovery certificate from local reduced-basis
certificates, signed polynomial bounds and the scalar identity of the lifted
filter. An averaging lemma treats the simultaneous choice of auxiliary roots.
Constructing the LLL certificates, asymptotic prime counting and the bit
costs are separate arguments.
-/

namespace Blocks

open Polynomial Finset

noncomputable section

variable {F Z A : ℤ[X]} {r p m : ℕ} {ι : Type*} {s : Finset ι} {U : ι → ℤ[X]}

/-- The block modulus is B, and T is a simultaneous root modulo B.
The integer k and the polynomial V describe a vector in the block lattice. -/
def multiplier (F : ℤ[X]) (B : ℕ) (T k : ℤ) (V : ℤ[X]) : ℤ[X] :=
  C k * (F /ₘ (X - C T)) + C (B : ℤ) * V

/-- A row of any basis with determinant nonzero modulo p gives a polynomial
that remains nonzero modulo p. The determinant condition holds for either
sign of B raised to the power m - 1 when p does not divide B. -/
theorem row_nonzero (M : Matrix (Fin m) (Fin m) ℤ) (i : Fin m)
    (hdet : (M.det : ZMod p) ≠ 0)
    {V : ℤ[X]} (hv : ∀ j : Fin m, V.coeff j = M i j) :
    V.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  let φ := Int.castRingHom (ZMod p)
  intro he
  apply hdet
  change φ M.det = 0
  rw [RingHom.map_det]
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  change φ (M i j) = 0
  rw [← hv, ← coeff_map, he, coeff_zero]

/-- After reduction modulo each divisor of a block modulus, its multiplier
annihilates X - T in the quotient by F. Repeated roots are allowed. -/
theorem annihilates {B : ℕ} {T k : ℤ} {V : ℤ[X]}
    (hb : r ∣ B) (ht : ((F.eval T : ℤ) : ZMod r) = 0) :
    let φ := Int.castRingHom (ZMod r)
    F.map φ ∣ (multiplier F B T k V).map φ * (X - C (φ T)) := by
  let φ := Int.castRingHom (ZMod r)
  have hB : φ (B : ℤ) = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact hb
  have hroot : (F.map φ).IsRoot (φ T) := by
    rw [IsRoot, eval_map, eval₂_at_apply]
    exact ht
  change F.map φ ∣ (multiplier F B T k V).map φ * (X - C (φ T))
  rw [multiplier, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C,
      hB, C_0, zero_mul, add_zero, map_divByMonic φ (monic_X_sub_C _),
      Polynomial.map_sub, map_X, map_C, mul_assoc, mul_comm (_ /ₘ _),
      mul_divByMonic_eq_iff_isRoot.mpr hroot]
  exact dvd_mul_left _ _

/-- A scalar congruence in the polynomial quotient gives the corresponding
identity of every coefficient of the reduced product. -/
theorem coeff_product {R : Type*} [CommRing R] (φ : ℤ →+* R)
    (hf : F.Monic) (j : ℕ) {z : R}
    (h : F.map φ ∣ A.map φ * (Z.map φ - C z)) :
    φ ((A * Z %ₘ F).coeff j) = φ ((A %ₘ F).coeff j) * z := by
  rw [← coeff_map, ← coeff_map, map_modByMonic φ hf, map_modByMonic φ hf,
      Polynomial.map_mul]
  rw [mul_sub, mul_comm _ (C _)] at h
  rw [modByMonic_eq_of_dvd_sub (hf.map φ) h, ← smul_eq_C_mul]
  change ((Polynomial.modByMonicHom (F.map φ)) (z • A.map φ)).coeff j = _
  rw [map_smul, coeff_smul, smul_eq_mul, mul_comm]
  rfl

/-- A local annihilator from any one block works inside the whole product. -/
theorem evaluation (hf : F.Monic) {i : ι} (hi : i ∈ s) (j : ℕ)
    (Z : ℤ[X]) (φ : ℤ →+* ZMod r) (T : ℤ)
    (h : F.map φ ∣ (U i).map φ * (X - C (φ T))) :
    φ (((∏ i ∈ s, U i) * Z %ₘ F).coeff j) =
      φ (((∏ i ∈ s, U i) %ₘ F).coeff j) * φ (Z.eval T) := by
  apply coeff_product φ hf
  rw [Polynomial.map_prod, ← eval₂_at_apply φ, ← eval_map]
  exact h.trans (mul_dvd_mul (dvd_prod_of_mem (fun i => (U i).map φ) hi)
    X_sub_C_dvd_sub_C_eval)

/-- All short vectors survive in the residual field, so their product
has a nonzero coordinate in the power basis. -/
theorem product_nonzero [Fact p.Prime] (hf : F.Monic)
    (irr : Irreducible (F.map (Int.castRingHom (ZMod p))))
    (hu : ∀ i ∈ s, (U i).map (Int.castRingHom (ZMod p)) ≠ 0)
    (hd : ∀ i ∈ s, (U i).natDegree < F.natDegree) :
    ((∏ i ∈ s, U i) %ₘ F).map (Int.castRingHom (ZMod p)) ≠ 0 := by
  let φ := Int.castRingHom (ZMod p)
  let G := F.map φ
  let _ : Fact (Irreducible G) := ⟨irr⟩
  rw [map_modByMonic φ hf, Polynomial.map_prod]
  intro he
  have hn : (∏ i ∈ s, AdjoinRoot.mk G ((U i).map φ)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi => ?_
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (hf.map φ) (hu i hi)
    rw [hf.natDegree_map]
    exact natDegree_map_le.trans_lt (hd i hi)
  apply hn
  rw [← _root_.map_prod, AdjoinRoot.mk_eq_zero]
  exact (modByMonic_eq_zero_iff_dvd (hf.map φ)).mp he

/-- Any coordinate nonzero modulo p is invertible modulo p^m. -/
theorem unit_of_nonzero [Fact p.Prime] (hm : 0 < m) {u : ℤ} (h : (u : ZMod p) ≠ 0) :
    IsUnit (u : ZMod (p^m)) := by
  let φ : ZMod (p^m) →+* ZMod p := ZMod.castHom (dvd_pow (dvd_refl p) hm.ne') _
  rw [← ZMod.natCast_zmod_val (u : ZMod (p^m)),
      ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out hm]
  intro hd
  apply h
  rw [← map_intCast φ, ← ZMod.natCast_zmod_val (u : ZMod (p^m)),
      map_natCast, ZMod.natCast_eq_zero_iff]
  exact hd

/-- The index can be selected using the product computed modulo p. -/
theorem unit_coordinate [Fact p.Prime] (hm : 0 < m) (hf : F.Monic) (deg : F.natDegree = m)
    (irr : Irreducible (F.map (Int.castRingHom (ZMod p))))
    (hu : ∀ i ∈ s, (U i).map (Int.castRingHom (ZMod p)) ≠ 0)
    (hd : ∀ i ∈ s, (U i).natDegree < F.natDegree) :
    ∃ j < m, IsUnit ((((∏ i ∈ s, U i) %ₘ F).coeff j) : ZMod (p^m)) := by
  let φ := Int.castRingHom (ZMod p)
  let V := (∏ i ∈ s, U i) %ₘ F
  have hV : V.map φ ≠ 0 := product_nonzero hf irr hu hd
  have hF : F ≠ 1 := by
    intro h
    rw [h, natDegree_one] at deg
    exact hm.ne deg
  refine ⟨(V.map φ).natDegree, natDegree_map_le.trans_lt ?_, unit_of_nonzero hm ?_⟩
  · exact (natDegree_modByMonic_lt _ hf hF).trans_eq deg
  · change φ (V.coeff (V.map φ).natDegree) ≠ 0
    rw [← coeff_map]
    exact leadingCoeff_ne_zero.mpr hV

/-! ## Signed streaming CRT -/

namespace Centered

variable {D : Finset ℕ} {z L : ℤ} {w : (r : ℕ) → ZMod r}

/-- Product of the other primes, used only in the proof. -/
def cofactor (D : Finset ℕ) (r : ℕ) : ℤ := ∏ j ∈ D.erase r, (j : ℤ)

/-- CRT coefficient using a product evaluated in the small residue ring. -/
def digit (D : Finset ℕ) (w : (r : ℕ) → ZMod r) (r : ℕ) : ℤ :=
  ((w r * (∏ j ∈ D.erase r, (j : ZMod r))⁻¹).val : ℤ)

/-- Half the fixed-point denominator is L. -/
def truncations (D : Finset ℕ) (w : (r : ℕ) → ZMod r) (L : ℤ) : ℤ :=
  ∑ r ∈ D, (2 * L * digit D w r) / (r : ℤ)

/-- All large products entering the answer are computed modulo Q. -/
def reconstruct (D : Finset ℕ) (w : (r : ℕ) → ZMod r) (L : ℤ) (Q : ℕ) : ZMod Q :=
  (∑ r ∈ D, (digit D w r : ZMod Q) * ∏ j ∈ D.erase r, (j : ZMod Q)) -
    (((truncations D w L + L) / (2 * L) : ℤ) : ZMod Q) * (∏ r ∈ D, (r : ZMod Q))

private theorem digit_spec (pr : ∀ r ∈ D, r.Prime) {r : ℕ} (hr : r ∈ D) :
    ((digit D w r * cofactor D r : ℤ) : ZMod r) = w r := by
  let _ : NeZero r := NeZero.of_pos (pr r hr).pos
  have hu : IsUnit (∏ j ∈ D.erase r, (j : ZMod r)) := by
    rw [← Nat.cast_prod, ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.prod_left fun j hj => ?_
    exact (Nat.coprime_primes (pr j (mem_erase.mp hj).2) (pr r hr)).mpr (mem_erase.mp hj).1
  rw [digit, cofactor, Int.cast_mul, Int.cast_prod, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [Int.cast_natCast, mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one]

private theorem sum_dvd (pr : ∀ r ∈ D, r.Prime) (hw : ∀ r ∈ D, w r = (z : ZMod r)) :
    (∏ r ∈ D, (r : ℤ)) ∣ (∑ r ∈ D, digit D w r * cofactor D r) - z := by
  apply prod_dvd_of_coprime
  · intro i hi j hj hij
    exact ((Nat.coprime_primes (pr i hi) (pr j hj)).mpr hij).isCoprime
  intro r hr
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sum, sub_eq_zero,
      sum_eq_single_of_mem r hr, digit_spec pr hr, hw r hr]
  intro i _ hi
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  exact dvd_mul_of_dvd_right
    (dvd_prod_of_mem (fun j : ℕ => (j : ℤ)) (mem_erase.mpr ⟨Ne.symm hi, hr⟩)) _

private theorem truncation_bounds (pr : ∀ r ∈ D, r.Prime) (w : (r : ℕ) → ZMod r) (L : ℤ) :
    let P := ∏ r ∈ D, (r : ℤ)
    let S := ∑ r ∈ D, digit D w r * cofactor D r
    truncations D w L * P ≤ 2 * L * S ∧
    2 * L * S ≤ truncations D w L * P + D.card * P := by
  let P := ∏ r ∈ D, (r : ℤ)
  have term (r : ℕ) (hr : r ∈ D) :
      2 * L * digit D w r / (r : ℤ) * P ≤ 2 * L * (digit D w r * cofactor D r) ∧
      2 * L * (digit D w r * cofactor D r) ≤ 2 * L * digit D w r / (r : ℤ) * P + P := by
    have hp : 0 < (r : ℤ) := by exact_mod_cast (pr r hr).pos
    have hc : 0 ≤ cofactor D r := prod_nonneg fun _ _ => Int.natCast_nonneg _
    have he : P = (r : ℤ) * cofactor D r := (mul_prod_erase D (fun j => (j : ℤ)) hr).symm
    rw [he]
    constructor
    · rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Int.ediv_mul_le _ hp.ne') hc
    · have h := mul_le_mul_of_nonneg_right
        (Int.lt_ediv_add_one_mul_self (2 * L * digit D w r) hp).le hc
      linarith only [h]
  dsimp only [truncations]
  rw [sum_mul, mul_sum]
  refine ⟨sum_le_sum (fun i hi => (term i hi).1), ?_⟩
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_le_sum (fun i hi => (term i hi).2)

private theorem round_exact {S P t q n : ℤ} (hP : 0 < P) (hL : 0 < L)
    (hz : 8 * |z| ≤ P) (hn : 4 * n ≤ L)
    (he : S - z = P * q) (lo : t * P ≤ 2 * L * S) (hi : 2 * L * S ≤ t * P + n * P) :
    (t + L) / (2 * L) = q := by
  have hp : 0 < 2 * L := by omega
  have hn' := mul_le_mul_of_nonneg_right hn hP.le
  have hz' := mul_le_mul_of_nonneg_left hz hL.le
  have hq := congrArg (fun x => L * x) he
  have hpos := mul_pos hL hP
  have h₁ : q ≤ (t + L) / (2 * L) := by
    apply (Int.le_ediv_iff_mul_le hp).mpr
    apply le_of_mul_le_mul_right _ hP
    have hb := mul_le_mul_of_nonneg_left (neg_le_abs z) hL.le
    linarith only [hpos, hn', hz', hb, hq, hi]
  have h₂ : (t + L) / (2 * L) < q + 1 := by
    apply (Int.ediv_lt_iff_lt_mul hp).mpr
    apply lt_of_mul_lt_mul_right _ hP.le
    have hb := mul_le_mul_of_nonneg_left (le_abs_self z) hL.le
    linarith only [hpos, hz', hb, hq, lo]
  omega

/-- The integer reconstructed in the target residue ring may be negative. -/
theorem exact (Q : ℕ) (pr : ∀ r ∈ D, r.Prime) (hw : ∀ r ∈ D, w r = (z : ZMod r))
    (hz : 8 * |z| ≤ ∏ r ∈ D, (r : ℤ)) (hL : 0 < L) (hn : 4 * (D.card : ℤ) ≤ L) :
    reconstruct D w L Q = (z : ZMod Q) := by
  have hP : 0 < ∏ r ∈ D, (r : ℤ) := prod_pos fun r hr => by exact_mod_cast (pr r hr).pos
  obtain ⟨q,hq⟩ := sum_dvd pr hw
  obtain ⟨lo,hi⟩ := truncation_bounds pr w L
  have he := round_exact hP hL hz hn hq lo hi
  rw [reconstruct, he]
  have h := congrArg (fun x : ℤ => (x : ZMod Q)) (sub_eq_iff_eq_add.mp hq)
  simp only [cofactor, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_natCast,
      Int.cast_add] at h
  rw [h, mul_comm _ (q : ZMod Q), add_sub_cancel_left]

/-! Ordered scans, adapted to signed reconstruction from the prime-field
library. The inner scan uses only prime indices. -/

variable {xs ys : List ℕ}

def cofactors (xs : List ℕ) (r Q : ℕ) : ZMod Q × ZMod r :=
  xs.foldl (fun t i => if i = r then t else (t.1 * i, t.2 * i)) (1, 1)

private theorem cofactors_eq (hx : xs.Nodup) (r Q : ℕ) :
    cofactors xs r Q =
      (∏ j ∈ xs.toFinset.erase r, (j : ZMod Q),
       ∏ j ∈ xs.toFinset.erase r, (j : ZMod r)) := by
  induction xs using List.reverseRecOn with
  | nil => simp [cofactors]
  | append_singleton zs j ih =>
    obtain ⟨hj, hz⟩ := List.nodup_cons.mp (List.nodup_append_comm.mp hx)
    specialize ih hz
    unfold cofactors at ih ⊢
    rw [List.foldl_append, ih, show (zs ++ [j]).toFinset = insert j zs.toFinset by simp]
    by_cases h : j = r
    · subst j
      simp
    · have hj' : j ∉ zs.toFinset.erase r :=
        fun hm => hj (List.mem_toFinset.mp (mem_erase.mp hm).2)
      simp [h, erase_insert_of_ne h, prod_insert hj', mul_comm]

structure State (Q : ℕ) where
  trunc : ℤ
  weighted : ZMod Q
  modulus : ZMod Q

/-- Each step queries the scalar value w r once, outside the cofactor scan. -/
def scan (xs : List ℕ) (w : (r : ℕ) → ZMod r) (L : ℤ) (Q : ℕ) (ys : List ℕ) : State Q :=
  ys.foldl (fun t r =>
    let c := cofactors xs r Q
    let a : ℤ := (w r * c.2⁻¹).val
    ⟨t.trunc + 2 * L * a / r, t.weighted + a * c.1, t.modulus * r⟩) ⟨0, 0, 1⟩

theorem scan_eq (hx : xs.Nodup) (hy : ys.Nodup) (Q : ℕ) :
    scan xs w L Q ys =
      ⟨∑ r ∈ ys.toFinset, 2 * L * digit xs.toFinset w r / (r : ℤ),
       ∑ r ∈ ys.toFinset, (digit xs.toFinset w r : ZMod Q) *
        ∏ i ∈ xs.toFinset.erase r, (i : ZMod Q),
       ∏ r ∈ ys.toFinset, (r : ZMod Q)⟩ := by
  induction ys using List.reverseRecOn with
  | nil => simp [scan]
  | append_singleton zs i ih =>
    obtain ⟨hi, hz⟩ := List.nodup_cons.mp (List.nodup_append_comm.mp hy)
    specialize ih hz
    have hi' : i ∉ zs.toFinset := fun hm => hi (List.mem_toFinset.mp hm)
    unfold scan at ih ⊢
    rw [List.foldl_append, ih, show (zs ++ [i]).toFinset = insert i zs.toFinset by simp]
    simp [sum_insert hi', prod_insert hi', cofactors_eq hx, digit,
      add_comm, mul_comm]

/-- A uniform bound on the only unmodded accumulator at any prefix. -/
theorem truncation_range (hx : xs.Nodup) (hy : ys.Nodup) (Q : ℕ)
    (hL : 0 < L) (pr : ∀ r ∈ ys, r.Prime) :
    (scan xs w L Q ys).trunc ∈ Set.Icc (0 : ℤ) (ys.length * (2*L-1)) := by
  rw [scan_eq hx hy, ← List.toFinset_card_of_nodup hy, ← nsmul_eq_mul]
  dsimp only
  refine ⟨sum_nonneg ?_, sum_le_card_nsmul _ _ _ ?_⟩
  · intro r _
    exact Int.ediv_nonneg (mul_nonneg (by omega) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
  · intro r hr
    have hp := (pr r (List.mem_toFinset.mp hr)).pos
    let _ : NeZero r := NeZero.of_pos hp
    have he : digit xs.toFinset w r < (r : ℤ) := Int.ofNat_lt.mpr (ZMod.val_lt _)
    have hb := (Int.ediv_lt_iff_lt_mul (show 0 < (r : ℤ) by exact_mod_cast hp)).mpr
      (mul_lt_mul_of_pos_left he (by omega : 0 < 2 * L))
    omega

def stream (xs : List ℕ) (w : (r : ℕ) → ZMod r) (L : ℤ) (Q : ℕ) : ZMod Q :=
  let t := scan xs w L Q xs
  let k := (t.trunc + L) / (2 * L)
  t.weighted - k * t.modulus

/-- Every repetition-free ordering gives the same answer. -/
theorem stream_eq (hx : xs.Nodup) (Q : ℕ) :
    stream xs w L Q = reconstruct xs.toFinset w L Q := by
  unfold stream
  rw [scan_eq hx hx]
  rfl

end Centered

/-! ## Reconstruction from one root in each residue field -/

/-- Compute the coordinate using only the reduced vectors modulo r. -/
def coordinate (F : ℤ[X]) (s : Finset ι) (U : ι → ℤ[X]) (j r : ℕ) : ZMod r :=
  let φ := Int.castRingHom (ZMod r)
  ((∏ i ∈ s, (U i).map φ) %ₘ F.map φ).coeff j

theorem coordinate_eq (hf : F.Monic) (s : Finset ι) (U : ι → ℤ[X]) (j r : ℕ) :
    coordinate F s U j r = ((((∏ i ∈ s, U i) %ₘ F).coeff j) : ZMod r) := by
  rw [coordinate, ← Polynomial.map_prod, ← map_modByMonic _ hf, coeff_map]
  rfl

/-- The algorithm receives only the scalar samples w and the block data.
The answer uses the inverse of the chosen coordinate modulo Q. -/
def recover (F : ℤ[X]) (s : Finset ι) (U : ι → ℤ[X]) (j Q : ℕ)
    (D : Finset ℕ) (w : (r : ℕ) → ZMod r) (L : ℤ) : ℕ :=
  let v := coordinate F s U j
  (-Centered.reconstruct D (fun r => v r * w r) L Q * (v Q)⁻¹).val

/-- One block multiplier witnesses the required local congruence at r.
The integer T reduces to the chosen root modulo r. -/
def Sample (F Z : ℤ[X]) (s : Finset ι) (U : ι → ℤ[X]) (r : ℕ) (w : ZMod r) : Prop :=
  ∃ i ∈ s, ∃ (B : ℕ) (T k : ℤ) (V : ℤ[X]),
    U i = multiplier F B T k V ∧ r ∣ B ∧
    ((F.eval T : ℤ) : ZMod r) = 0 ∧ w = ((Z.eval T : ℤ) : ZMod r)

theorem sample_coordinate (hf : F.Monic) (j : ℕ) {w : ZMod r}
    (hw : Sample F Z s U r w) :
    coordinate F s U j r * w =
      ((((∏ i ∈ s, U i) * Z %ₘ F).coeff j) : ZMod r) := by
  obtain ⟨i,hi,B,T,k,V,hU,hB,hT,rfl⟩ := hw
  rw [coordinate_eq hf]
  exact (evaluation (U := U) hf hi j Z (Int.castRingHom (ZMod r)) T
    (by rw [hU]; exact annihilates hB hT)).symm

/-- Assuming the scalar lifted filter identity, recover its count from
one evaluation per prime using any unit coordinate of the product. -/
theorem recover_eq [Fact p.Prime] (hf : F.Monic) {N j : ℕ} (small : N < p^m)
    (filter : let φ := Int.castRingHom (ZMod (p^m))
              AdjoinRoot.mk (F.map φ) (Z.map φ) =
                AdjoinRoot.of (F.map φ) (-(N : ZMod (p^m))))
    (unit : IsUnit (coordinate F s U j (p^m)))
    {D : Finset ℕ} (pr : ∀ r ∈ D, r.Prime) {w : (r : ℕ) → ZMod r}
    (hw : ∀ r ∈ D, Sample F Z s U r (w r))
    (hz : 8 * |((∏ i ∈ s, U i) * Z %ₘ F).coeff j| ≤ ∏ r ∈ D, (r : ℤ))
    {L : ℤ} (hL : 0 < L) (hn : 4 * (D.card : ℤ) ≤ L) :
    recover F s U j (p^m) D w L = N := by
  let φ := Int.castRingHom (ZMod (p^m))
  have hs : F.map φ ∣ Z.map φ - C (-(N : ZMod (p^m))) := by
    rw [← AdjoinRoot.mk_eq_zero, _root_.map_sub, AdjoinRoot.mk_C]
    exact sub_eq_zero.mpr filter
  have he := coeff_product φ hf j (dvd_mul_of_dvd_right hs ((∏ i ∈ s, U i).map φ))
  rw [recover, Centered.exact (p^m) pr (fun r hr => sample_coordinate hf j (hw r hr)) hz hL hn]
  rw [coordinate_eq hf] at unit ⊢
  change IsUnit (φ (((∏ i ∈ s, U i) %ₘ F).coeff j)) at unit
  change (-(φ (((∏ i ∈ s, U i) * Z %ₘ F).coeff j)) *
    (φ (((∏ i ∈ s, U i) %ₘ F).coeff j))⁻¹).val = _
  rw [he, mul_neg, neg_neg, mul_comm _ (N : ZMod (p^m)), mul_assoc,
    ZMod.mul_inv_of_unit _ unit, mul_one, ZMod.val_natCast_of_lt small]

/-- There is a suitable coordinate, and every such choice gives the same
exact answer when the bound holds for every coordinate. -/
theorem count [Fact p.Prime] (hm : 0 < m) (hf : F.Monic) (deg : F.natDegree = m)
    (irr : Irreducible (F.map (Int.castRingHom (ZMod p))))
    (hu : ∀ i ∈ s, (U i).map (Int.castRingHom (ZMod p)) ≠ 0)
    (hd : ∀ i ∈ s, (U i).natDegree < F.natDegree)
    {N : ℕ} (small : N < p^m)
    (filter : let φ := Int.castRingHom (ZMod (p^m))
              AdjoinRoot.mk (F.map φ) (Z.map φ) =
                AdjoinRoot.of (F.map φ) (-(N : ZMod (p^m))))
    {D : Finset ℕ} (pr : ∀ r ∈ D, r.Prime) {w : (r : ℕ) → ZMod r}
    (hw : ∀ r ∈ D, Sample F Z s U r (w r))
    (hz : ∀ j < m, 8 * |((∏ i ∈ s, U i) * Z %ₘ F).coeff j| ≤ ∏ r ∈ D, (r : ℤ))
    {L : ℤ} (hL : 0 < L) (hn : 4 * (D.card : ℤ) ≤ L) :
    (∃ j < m, IsUnit (coordinate F s U j (p^m))) ∧
    ∀ j < m, IsUnit (coordinate F s U j (p^m)) → recover F s U j (p^m) D w L = N := by
  constructor
  · obtain ⟨j,hj,hunit⟩ := unit_coordinate hm hf deg irr hu hd
    exact ⟨j, hj, by rw [coordinate_eq hf]; exact hunit⟩
  · exact fun j hj hunit => recover_eq hf small filter hunit pr hw (hz j hj) hL hn

/-! ## Coefficient height from the lengths of the local vectors -/

namespace Height

variable {u : ℤ}

/-- Sum of the absolute values of all coefficients. -/
def mass (P : ℤ[X]) : ℤ := ∑ i ∈ P.support, |P.coeff i|

theorem mass_nonneg (P : ℤ[X]) : 0 ≤ mass P := sum_nonneg fun _ _ => abs_nonneg _

private theorem expand (φ : ℤ[X] →ₗ[ℤ] ℤ) (P R : ℤ[X]) {b : ℤ}
    (h : ∀ i ∈ P.support, |φ (X^i * R)| ≤ b) :
    |φ (P * R)| ≤ mass P * b := by
  have he : φ (P * R) = ∑ i ∈ P.support, P.coeff i * φ (X^i * R) := by
    conv => lhs; rw [P.as_sum_support_C_mul_X_pow, sum_mul]
    simp only [← smul_eq_C_mul, smul_mul_assoc, _root_.map_sum, map_smul, smul_eq_mul]
  rw [he, mass, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

/-- Read a coordinate after reduction by the defining polynomial. -/
def observe (F : ℤ[X]) (j : ℕ) : ℤ[X] →ₗ[ℤ] ℤ :=
  (lcoeff ℤ j).comp (Polynomial.modByMonicHom F)

/-- Every application of the relation X^m = A lowers the degree by at least one.
The bound charges only the excess degree above m - 1. -/
theorem power (ha : A.natDegree < m) (hu : 1 ≤ u) (hc : mass A ≤ u) (j n : ℕ) :
    |observe (X^m - A) j (X^n)| ≤ u^(n-(m-1)) := by
  have hf : (X^m - A).Monic := monic_X_pow_sub
    (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ha))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < m
    · have hmod : X^n %ₘ (X^m - A) = X^n := by
        rw [modByMonic_eq_self_iff hf, degree_X_pow, degree_eq_natDegree hf.ne_zero,
            natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact ha),
            natDegree_X_pow]
        exact Nat.cast_lt.mpr hn
      change |(X^n %ₘ (X^m - A)).coeff j| ≤ _
      rw [hmod, coeff_X_pow, Nat.sub_eq_zero_of_le (by omega : n ≤ m-1), pow_zero]
      split <;> simp
    · have hdiv : X^m - A ∣ X^n - A * X^(n-m) := by
        refine ⟨X^(n-m), ?_⟩
        rw [sub_mul, ← pow_add, Nat.add_sub_of_le (le_of_not_gt hn)]
      have he : observe (X^m - A) j (X^n) = observe (X^m - A) j (A * X^(n-m)) :=
        congrArg (fun P : ℤ[X] => P.coeff j) (modByMonic_eq_of_dvd_sub hf hdiv)
      rw [he]
      refine (expand _ _ _ (b := u^(n-m)) ?_).trans ?_
      · intro i hi
        have hd := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans_lt ha
        rw [← pow_add]
        exact (ih _ (by omega : i + (n-m) < n)).trans (pow_le_pow_right₀ hu (by omega))
      · rw [show n-(m-1) = n-m+1 by omega, pow_succ']
        exact mul_le_mul_of_nonneg_right hc (pow_nonneg (by omega) _)

/-- Composition with one further multiplier costs at most its mass
times u^(m-1) in this shifted degree bound. -/
theorem shifted_product (ha : A.natDegree < m) (hu : 1 ≤ u) (hc : mass A ≤ u)
    (hd : ∀ i ∈ s, (U i).natDegree < m) (j n : ℕ) :
    |observe (X^m - A) j ((∏ i ∈ s, U i) * X^n)| ≤
      (∏ i ∈ s, mass (U i) * u^(m-1)) * u^(n-(m-1)) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simpa using power ha hu hc j n
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, mul_assoc, mul_assoc, mul_assoc]
    refine expand _ _ _ ?_
    intro k hk
    have hk' := (le_natDegree_of_ne_zero (mem_support_iff.mp hk)).trans_lt
      (hd i (mem_insert_self _ _))
    rw [mul_left_comm, ← pow_add]
    apply (ih (fun t ht => hd t (mem_insert_of_mem ht)) _).trans
    rw [mul_left_comm (u^_), ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by omega))
      (prod_nonneg fun _ _ => mul_nonneg (mass_nonneg _) (pow_nonneg (by omega) _))

/-- The reduced product is bounded without expanding any unreduced integer
polynomial in the implementation. -/
theorem coefficient (ha : A.natDegree < m) (hu : 1 ≤ u) (hc : mass A ≤ u)
    (hd : ∀ i ∈ s, (U i).natDegree < m) (Z : ℤ[X]) (j : ℕ) :
    |((∏ i ∈ s, U i) * Z %ₘ (X^m - A)).coeff j| ≤
      mass (Z %ₘ (X^m - A)) * (∏ i ∈ s, mass (U i) * u^(m-1)) := by
  let F := X^m - A
  have hf : F.Monic := monic_X_pow_sub (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ha))
  have hdeg : F.natDegree = m := by
    rw [show F = X^m-A from rfl,
        natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact ha),
        natDegree_X_pow]
  have hne : F ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hdeg
    omega
  have he : F ∣ (Z %ₘ F) * (∏ i ∈ s, U i) - (∏ i ∈ s, U i) * Z := by
    rw [mul_comm _ Z, ← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub Z F) _
  rw [← modByMonic_eq_of_dvd_sub hf he]
  refine expand (observe F j) (Z %ₘ F) (∏ i ∈ s, U i) ?_
  intro n hn
  have hlt := (le_natDegree_of_ne_zero (mem_support_iff.mp hn)).trans_lt
    ((natDegree_modByMonic_lt Z hf hne).trans_eq hdeg)
  rw [mul_comm]
  simpa only [Nat.sub_eq_zero_of_le (by omega : n ≤ m-1), pow_zero, mul_one] using
    shifted_product ha hu hc hd j n

/-- Use the m-th power of the local length estimate to avoid fractional powers.
Here k is any upper bound on the dimension-dependent LLL factor in ℓ¹. -/
theorem local_bound {a b k v : ℤ} (hm : 0 < m) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (length : a^m ≤ k^m * b^(m-1)) (block : (k * v)^(2*m) ≤ b) :
    (a * v)^(2*m) ≤ b^(2*m-1) := by
  have h : (a * v)^m ≤ (k * v)^m * b^(m-1) := by
    rw [mul_pow, mul_pow, mul_right_comm (k^m)]
    exact mul_le_mul_of_nonneg_right length (by positivity)
  calc
    _ = ((a * v)^m)^2 := by rw [← pow_mul, Nat.mul_comm m]
    _ ≤ ((k * v)^m * b^(m-1))^2 := pow_le_pow_left₀ (by positivity) h _
    _ = (k * v)^(2*m) * b^((m-1)*2) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m]
    _ ≤ b * b^((m-1)*2) := mul_le_mul_of_nonneg_right block (by positivity)
    _ = _ := by rw [← pow_succ', show (m-1)*2+1 = 2*m-1 by omega]

/-- The product of all block moduli is P. Local length bounds save one
factor of P in the 2m-th power, enough to absorb the initial coefficient
height and a factor of eight for centered CRT. -/
theorem total_bound {P k : ℤ} {H : ℕ} {B : ι → ℤ}
    (ha : A.natDegree < m) (hu : 1 ≤ u) (hc : mass A ≤ u)
    (hd : ∀ i ∈ s, (U i).natDegree < m)
    (height : mass (Z %ₘ (X^m - A)) ≤ 2^H)
    (positive : ∀ i ∈ s, 0 ≤ B i)
    (length : ∀ i ∈ s, mass (U i)^m ≤ k^m * B i^(m-1))
    (block : ∀ i ∈ s, (k * u^(m-1))^(2*m) ≤ B i)
    (prod_eq : ∏ i ∈ s, B i = P) (large : 2^((H+3)*(2*m)) ≤ P) (j : ℕ) :
    8 * |((∏ i ∈ s, U i) * Z %ₘ (X^m - A)).coeff j| ≤ P := by
  have hm : 0 < m := by omega
  have hn : 0 ≤ u := by omega
  have hp : 0 ≤ P := (show (0 : ℤ) ≤ 2^((H+3)*(2*m)) by positivity).trans large
  let W := fun i => mass (U i) * u^(m-1)
  have hw : ∀ i, 0 ≤ W i := fun i => mul_nonneg (mass_nonneg _) (pow_nonneg hn _)
  have hprod : (∏ i ∈ s, W i)^(2*m) ≤ P^(2*m-1) := by
    rw [← prod_eq, ← prod_pow, ← prod_pow]
    exact prod_le_prod (fun i _ => pow_nonneg (hw i) _)
      (fun i hi => local_bound hm (pow_nonneg hn _) (mass_nonneg _) (positive i hi)
        (length i hi) (block i hi))
  have h0 : (8 : ℤ) * 2^H = 2^(H+3) := by rw [pow_add, mul_comm]; norm_num
  apply (mul_le_mul_of_nonneg_left (coefficient ha hu hc hd Z j) (by decide : (0 : ℤ) ≤ 8)).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left height (by decide : (0 : ℤ) ≤ 8))
    (show 0 ≤ ∏ i ∈ s, W i from prod_nonneg fun i _ => hw i)).trans
  rw [h0]
  apply le_of_pow_le_pow_left₀ (by omega : 2*m ≠ 0) hp
  rw [mul_pow, ← pow_mul]
  refine (mul_le_mul large hprod (pow_nonneg (prod_nonneg (fun i _ => hw i)) _) hp).trans_eq ?_
  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2*m)]

end Height

/-! ## Local basis certificates -/

namespace Lattice

open scoped Matrix

variable {B : ℕ} {T : ℤ} {hm : 0 < m}
  {W M : Matrix (Fin m) (Fin m) ℤ}

/-- Powers of the indeterminate multiplied by B, followed by the quotient
of the defining polynomial at the combined root. -/
def generator (F : ℤ[X]) (B : ℕ) (T : ℤ) (i : Fin m) : ℤ[X] :=
  if i.val = m-1 then F /ₘ (X - C T) else C (B : ℤ) * X^i.val

def basis (F : ℤ[X]) (B : ℕ) (T : ℤ) (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => (generator F B T i).coeff j

/-- The prescribed block lattice has determinant B^(m-1). -/
theorem determinant (hf : F.Monic) (deg : F.natDegree = m) (hm : 0 < m) (B : ℕ) (T : ℤ) :
    (basis F B T m).det = (B : ℤ)^(m-1) := by
  let l : Fin m := ⟨m-1, by omega⟩
  have ht : (basis F B T m).IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    change (generator F B T i).coeff j = 0
    rw [generator, if_neg (by omega : i.val ≠ m-1), coeff_C_mul, coeff_X_pow,
        if_neg (by omega : j.val ≠ i.val), mul_zero]
  have hl : basis F B T m l l = 1 := by
    change (generator F B T l).coeff (m-1) = 1
    rw [generator, if_pos (show l.val = m-1 from rfl)]
    have he : (F /ₘ (X - C T)).natDegree = m-1 := by
      rw [natDegree_divByMonic F (monic_X_sub_C _), natDegree_X_sub_C, deg]
    have hpos : 0 < F.natDegree := deg.symm ▸ hm
    rw [← he]
    exact (leadingCoeff_divByMonic_X_sub_C F (natDegree_pos_iff_degree_pos.mp hpos).ne' T).trans
      hf.leadingCoeff
  have hdiag (i : Fin m) (hi : i ∈ univ.erase l) : basis F B T m i i = (B : ℤ) := by
    have hne : i.val ≠ m-1 := fun he => (mem_erase.mp hi).1 (Fin.ext he)
    change (generator F B T i).coeff i = (B : ℤ)
    rw [generator, if_neg hne, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  rw [Matrix.det_of_isLowerTriangular _ ht, ← mul_prod_erase univ _ (mem_univ l), hl, one_mul,
      prod_congr rfl hdiag, prod_const, card_erase_of_mem (mem_univ _), card_fin]

/-- Integer row operations represented by W. -/
def row (F : ℤ[X]) (B : ℕ) (T : ℤ) (W : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) : ℤ[X] :=
  ∑ k : Fin m, C (W i k) * generator F B T k

theorem row_coeff (i j : Fin m) :
    (row F B T W i).coeff j = (W * basis F B T m) i j := by
  rw [row, finsetSum_coeff, Matrix.mul_apply]
  exact sum_congr rfl fun _ _ => coeff_C_mul _

theorem row_degree (deg : F.natDegree = m) (i : Fin m) : (row F B T W i).natDegree < m := by
  have hi := i.isLt
  apply lt_of_le_of_lt _ (by omega : m-1 < m)
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add, generator]
  split
  · rw [natDegree_divByMonic F (monic_X_sub_C _), natDegree_X_sub_C, deg]
  · apply natDegree_mul_le.trans
    rw [natDegree_C, natDegree_X_pow]
    omega

theorem row_multiplier (i : Fin m) :
    ∃ k V, row F B T W i = multiplier F B T k V := by
  have hi := i.isLt
  let l : Fin m := ⟨m-1, by omega⟩
  refine ⟨W i l, ∑ a ∈ univ.erase l, C (W i a) * X^a.val, ?_⟩
  rw [row, ← add_sum_erase _ _ (mem_univ l), multiplier, Finset.mul_sum]
  congr 1
  · rw [generator, if_pos (show l.val = m-1 from rfl)]
  · refine sum_congr rfl fun a ha => ?_
    have hne : a.val ≠ m-1 := fun he => (mem_erase.mp ha).1 (Fin.ext he)
    rw [generator, if_neg hne, mul_left_comm]

theorem row_survives [Fact p.Prime] (hf : F.Monic) (deg : F.natDegree = m)
    (hW : IsUnit W.det) (hp : ¬ p ∣ B) (i : Fin m) :
    (row F B T W i).map (Int.castRingHom (ZMod p)) ≠ 0 := by
  refine row_nonzero (W * basis F B T m) i ?_ (fun j => row_coeff i j)
  have hi := i.isLt
  rw [Matrix.det_mul, determinant hf deg (by omega), Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  exact mul_ne_zero (hW.map (Int.castRingHom (ZMod p))).ne_zero
    (pow_ne_zero _ (mt (ZMod.natCast_eq_zero_iff _ _).mp hp))

/-- A rational Gram--Schmidt certificate for the only reduction property
used here. For size reduction by 1/2 and Lovasz parameter 3/4, the squared
Gram--Schmidt lengths d satisfy the indicated adjacent inequalities. -/
structure Gram (M : Matrix (Fin m) (Fin m) ℤ) where
  L : Matrix (Fin m) (Fin m) ℚ
  d : Fin m → ℚ
  lower : L.IsLowerTriangular
  diag : ∀ i, L i i = 1
  gram : let N := (Int.castRingHom ℚ).mapMatrix M
         N * Nᵀ = L * Matrix.diagonal d * Lᵀ
  nonneg : ∀ i, 0 ≤ d i
  adjacent : ∀ i j, i.val + 1 = j.val → d i ≤ 2 * d j

namespace Gram

/-- Size reduction and the usual Lovasz inequalities imply the local
length comparisons in a rational certificate. -/
def ofLLL (L : Matrix (Fin m) (Fin m) ℚ) (d : Fin m → ℚ)
    (lower : L.IsLowerTriangular) (diag : ∀ i, L i i = 1)
    (gram : let N := (Int.castRingHom ℚ).mapMatrix M
            N * Nᵀ = L * Matrix.diagonal d * Lᵀ)
    (nonneg : ∀ i, 0 ≤ d i)
    (size : ∀ i j : Fin m, i.val + 1 = j.val → |L j i| ≤ 1/2)
    (lovasz : ∀ i j : Fin m, i.val + 1 = j.val →
        (3/4 : ℚ) * d i ≤ d j + L j i ^ 2 * d i) : Gram M where
  L := L
  d := d
  lower := lower
  diag := diag
  gram := gram
  nonneg := nonneg
  adjacent := by
    intro i j h
    have hs : L j i ^ 2 ≤ (1/2 : ℚ)^2 := sq_le_sq.mpr
      ((size i j h).trans (le_abs_self _))
    linarith only [lovasz i j h, mul_le_mul_of_nonneg_right hs (nonneg i)]

variable (G : Gram M)

theorem volume : ∏ i : Fin m, G.d i = (M.det : ℚ)^2 := by
  have hL : G.L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ G.lower]
    simp only [G.diag, prod_const_one]
  have h := congrArg Matrix.det G.gram
  rw [Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
      hL, one_mul, mul_one] at h
  rw [pow_two]
  exact h.symm

theorem first (hm : 0 < m) :
    ∑ j : Fin m, (M ⟨0,hm⟩ j : ℚ)^2 = G.d ⟨0,hm⟩ := by
  let i : Fin m := ⟨0,hm⟩
  have h := congrArg (fun N : Matrix (Fin m) (Fin m) ℚ => N i i) G.gram
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ i)
    (f := fun j => (G.L * Matrix.diagonal G.d) i j * G.Lᵀ j i)] at h
  · rw [Matrix.mul_diagonal, Matrix.transpose_apply, G.diag, one_mul, mul_one] at h
    simp only [pow_two, Matrix.transpose_apply] at h ⊢
    exact h
  · intro j _ hj
    have hne : j.val ≠ 0 := fun he => hj (Fin.ext he)
    have hlt : i < j := by change 0 < j.val; omega
    rw [Matrix.transpose_apply, G.lower hlt, mul_zero]

theorem initial_le (hm : 0 < m) (j : Fin m) : G.d ⟨0,hm⟩ ≤ 2^m * G.d j := by
  have h (n : ℕ) (hn : n < m) : G.d ⟨0,hm⟩ ≤ 2^n * G.d ⟨n,hn⟩ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n < m := by omega
      refine (ih hn').trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (G.adjacent ⟨n,hn'⟩ ⟨n+1,hn⟩ rfl) (by positivity)
  exact (h j.val j.isLt).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) j.isLt.le) (G.nonneg _))

theorem mass_sq (hm : 0 < m) {P : ℤ[X]} (hd : P.natDegree < m)
    (hrow : ∀ j : Fin m, P.coeff j = M ⟨0,hm⟩ j) :
    (Height.mass P : ℚ)^2 ≤ (m : ℚ) * G.d ⟨0,hm⟩ := by
  have he : Height.mass P = ∑ j : Fin m, |M ⟨0,hm⟩ j| := by
    simp only [← hrow, Fin.sum_univ_eq_sum_range (fun j => |P.coeff j|)]
    refine sum_subset (fun j hj => mem_range.mpr
      ((le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans_lt hd)) ?_
    intro j _ hj
    rw [notMem_support_iff.mp hj, abs_zero]
  rw [he, ← G.first hm, Int.cast_sum]
  simpa only [one_mul, one_pow, sum_const, card_fin, nsmul_eq_mul, mul_one,
    Int.cast_abs, sq_abs] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℚ)) (fun j : Fin m => |(M ⟨0,hm⟩ j : ℚ)|)

include G in
theorem first_bound (hm : 0 < m) {P : ℤ[X]} (hd : P.natDegree < m)
    (hrow : ∀ j : Fin m, P.coeff j = M ⟨0,hm⟩ j) :
    Height.mass P^m ≤ ((m : ℤ) * 2^m)^m * |M.det| := by
  have h (j : Fin m) :
      (Height.mass P : ℚ)^2 ≤ ((m : ℚ) * 2^m)^2 * G.d j := by
    refine (G.mass_sq hm hd hrow).trans ?_
    have h1 : (1 : ℚ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have h2 : (1 : ℚ) ≤ 2^m := one_le_pow₀ (by norm_num)
    have h3 := one_le_mul_of_one_le_of_one_le h1 h2
    calc
      _ ≤ m * (2^m * G.d j) := mul_le_mul_of_nonneg_left (G.initial_le hm j) (by positivity)
      _ = (m * 2^m) * G.d j := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ h3 (by decide)) (G.nonneg j)
  have hp := prod_le_prod (s := univ) (fun i _ => sq_nonneg (Height.mass P : ℚ)) (fun i _ => h i)
  rw [prod_const, prod_mul_distrib, prod_const, card_fin, G.volume] at hp
  have he : ((Height.mass P : ℚ)^m)^2 ≤ (((m : ℚ) * 2^m)^m * |(M.det : ℚ)|)^2 := by
    rw [mul_pow, sq_abs, ← pow_mul, ← pow_mul, Nat.mul_comm m, pow_mul, pow_mul]
    exact hp
  have hb := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) he
  exact_mod_cast hb

end Gram

/-- The certificate for a single output of the local reduction algorithm. -/
structure ReducedBlock (F : ℤ[X]) (m : ℕ) where
  modulus : ℕ
  root : ℤ
  transform : Matrix (Fin m) (Fin m) ℤ
  unimodular : IsUnit transform.det
  reduced : Gram (transform * basis F modulus root m)

namespace ReducedBlock

def vector (b : ReducedBlock F m) (hm : 0 < m) : ℤ[X] :=
  row F b.modulus b.root b.transform ⟨0,hm⟩

theorem length (b : ReducedBlock F m) (hm : 0 < m) (hf : F.Monic) (deg : F.natDegree = m) :
    Height.mass (b.vector hm)^m ≤ ((m : ℤ) * 2^m)^m * (b.modulus : ℤ)^(m-1) := by
  have hd : (b.vector hm).natDegree < m := row_degree deg _
  have h := b.reduced.first_bound hm hd (fun j => row_coeff _ j)
  rw [Matrix.det_mul, determinant hf deg hm, abs_mul,
      Int.isUnit_iff_abs_eq.mp b.unimodular, one_mul, abs_of_nonneg (by positivity)] at h
  exact h

end ReducedBlock

end Lattice

open Blocks.Lattice

/-- Sufficient block size in terms of integer upper bounds for the bit lengths
of m and u. -/
theorem block_size {a b : ℕ} {u : ℤ} (hu : 1 ≤ u)
    (ha : (m : ℤ) ≤ 2^a) (hb : u ≤ 2^b) :
    ((m : ℤ) * 2^m * u^(2*m-2))^(2*m) ≤ 2^((m+a+(2*m-2)*b)*(2*m)) := by
  have hn : 0 ≤ u := by omega
  rw [pow_mul (2 : ℤ)]
  apply pow_le_pow_left₀ (by positivity)
  rw [pow_add, pow_add, mul_comm ((2 : ℤ)^m), Nat.mul_comm (2*m-2), pow_mul]
  refine mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity)) ?_
    (by positivity) (by positivity)
  exact pow_le_pow_left₀ hn hb _

/-- The exact local inequality used in the manuscript, written with
integer powers to avoid roots. -/
theorem multiplier_bound (hm : 0 < m) (hf : F.Monic) (deg : F.natDegree = m)
    (b : ReducedBlock F m) {u : ℤ} (hu : 1 ≤ u)
    (block : ((m : ℤ) * 2^m * u^(2*m-2))^(2*m) ≤ b.modulus) :
    (Height.mass (b.vector hm) * u^(2*m-2))^(2*m) ≤ (b.modulus : ℤ)^(2*m-1) :=
  Height.local_bound hm (pow_nonneg (by omega : 0 ≤ u) _) (Height.mass_nonneg _)
    (Int.natCast_nonneg _) (b.length hm hf deg) block

/-- Main certificate theorem. The data are the lifted scalar filter identity,
a height bound for its original reduced polynomial, reduced-basis certificates
on the blocks, and the local scalar evaluations. The output is correct for
any invertible coordinate, whose existence also follows from the certificates. -/
theorem count_of_blocks [Fact p.Prime] (hm : 0 < m)
    (ha : A.natDegree < m) (eq : F = X^m - A)
    (irr : Irreducible (F.map (Int.castRingHom (ZMod p))))
    {u : ℤ} (hu : 1 ≤ u) (hc : Height.mass A ≤ u)
    {N : ℕ} (small : N < p^m)
    (filter : let φ := Int.castRingHom (ZMod (p^m))
              AdjoinRoot.mk (F.map φ) (Z.map φ) =
                AdjoinRoot.of (F.map φ) (-(N : ZMod (p^m))))
    {H : ℕ} (height : Height.mass (Z %ₘ F) ≤ 2^H)
    (b : ι → ReducedBlock F m) (coprime : ∀ i ∈ s, ¬p ∣ (b i).modulus)
    (block : ∀ i ∈ s, ((m : ℤ) * 2^m * u^(2*m-2))^(2*m) ≤ (b i).modulus)
    {D : Finset ℕ} (pr : ∀ r ∈ D, r.Prime)
    (prod_eq : (∏ i ∈ s, ((b i).modulus : ℤ)) = ∏ r ∈ D, (r : ℤ))
    (large : 2^((H+3)*(2*m)) ≤ ∏ r ∈ D, (r : ℤ))
    {w : (r : ℕ) → ZMod r}
    (samples : ∀ r ∈ D, ∃ i ∈ s, r ∣ (b i).modulus ∧
      ((F.eval (b i).root : ℤ) : ZMod r) = 0 ∧
      w r = ((Z.eval (b i).root : ℤ) : ZMod r))
    {L : ℤ} (hL : 0 < L) (hn : 4 * (D.card : ℤ) ≤ L) :
    let U := fun i => (b i).vector hm
    (∃ j < m, IsUnit (coordinate F s U j (p^m))) ∧
    ∀ j < m, IsUnit (coordinate F s U j (p^m)) → recover F s U j (p^m) D w L = N := by
  have hf : F.Monic := by
    rw [eq]
    exact monic_X_pow_sub (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ha))
  have deg : F.natDegree = m := by
    rw [eq, natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact ha),
      natDegree_X_pow]
  let U := fun i => (b i).vector hm
  have hd (i : ι) (_ : i ∈ s) : (U i).natDegree < m := row_degree deg _
  refine count (U := U) hm hf deg irr ?_ (fun i hi => (hd i hi).trans_eq deg.symm)
    small filter pr ?_ ?_ hL hn
  · exact fun i hi => row_survives hf deg (b i).unimodular (coprime i hi) _
  · intro r hr
    obtain ⟨i,hi,hrb,hroot,hw⟩ := samples r hr
    obtain ⟨k,V,hV⟩ := row_multiplier (F := F) (B := (b i).modulus)
      (T := (b i).root) (W := (b i).transform) ⟨0,hm⟩
    exact ⟨i, hi, (b i).modulus, (b i).root, k, V, hV, hrb, hroot, hw⟩
  · intro j _
    have hn' : 0 ≤ u := by omega
    have short (i : ι) (hi : i ∈ s) :
        ((m : ℤ) * 2^m * u^(m-1))^(2*m) ≤ (b i).modulus :=
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by omega : m-1 ≤ 2*m-2))
          (by positivity : 0 ≤ (m : ℤ) * 2^m)) _).trans (block i hi)
    have hz := Height.total_bound (B := fun i => ((b i).modulus : ℤ)) ha hu hc hd
      (Z := Z) (H := H) (by rw [← eq]; exact height) (fun _ _ => Int.natCast_nonneg _)
      (fun i _ => (b i).length hm hf deg) short prod_eq large j
    rw [← eq] at hz
    exact hz

/-! ## Simultaneously avoiding zero values of all digit bases -/

namespace Supply

variable {Q R n : ℕ} {S : Finset ℕ}

/-- A chosen nonzero coefficient bounds the number of primes that kill
the entire polynomial. -/
theorem discarded (pr : ∀ r ∈ S, r.Prime) {j : ℕ} (hne : A.coeff j ≠ 0)
    (height : (A.coeff j).natAbs < 2^n) :
    (S.filter fun r => A.map (Int.castRingHom (ZMod r)) = 0).card ≤ n := by
  let D := S.filter fun r => A.map (Int.castRingHom (ZMod r)) = 0
  have hd (r : ℕ) (hr : r ∈ D) := pr r (mem_filter.mp hr).1
  have dvd : (∏ r ∈ D, (r : ℤ)) ∣ A.coeff j := by
    apply prod_dvd_of_coprime
    · intro i hi k hk hik
      exact ((Nat.coprime_primes (hd i hi) (hd k hk)).mpr hik).isCoprime
    intro r hr
    let φ := Int.castRingHom (ZMod r)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change φ (A.coeff j) = 0
    rw [← coeff_map, (mem_filter.mp hr).2, coeff_zero]
  have hdiv : (∏ r ∈ D, r) ∣ (A.coeff j).natAbs := by
    rw [← Nat.cast_prod] at dvd
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dvd
  have hp : 2^D.card ≤ ∏ r ∈ D, r := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => by decide) fun i hi => (hd i hi).two_le
  have he := (hp.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdiv)).trans_lt height
  exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he).le

/-- The product A is used solely to express simultaneous nonvanishing. -/
def good (F A : ℤ[X]) (Q b r : ℕ) : Prop :=
  ∃ t : ZMod r, (A.map (Int.castRingHom (ZMod r))).eval t ≠ 0 ∧
    F.eval₂ (Int.castRingHom (ZMod r)) t = b * (Q : ZMod r)

theorem good_iff [Fact r.Prime] {b : ℕ} :
    good F (∏ i ∈ s, U i) Q b r ↔ ∃ t : ZMod r,
      (∀ i ∈ s, (U i).eval₂ (Int.castRingHom (ZMod r)) t ≠ 0) ∧
      (F - C ((b : ℤ)*Q)).eval₂ (Int.castRingHom (ZMod r)) t = 0 := by
  simp only [good, Polynomial.map_prod, eval_prod, prod_ne_zero_iff, eval_map, eval₂_sub,
    eval₂_C, sub_eq_zero]
  simp only [_root_.map_mul, map_natCast]

/-- Each residue class occurs at least floor(R/r) times among the shifts. -/
private theorem occurrences [Fact r.Prime] (hQ : ¬r ∣ Q) (u : ZMod r) :
    R/r ≤ ((range R).filter fun b : ℕ => u = (b : ZMod r)*Q).card := by
  let z := u / Q
  have hr : 0 < r := (Fact.out : r.Prime).pos
  have hq : (Q : ZMod r) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  rw [← card_range (R/r)]
  apply card_le_card_of_injOn (fun j => j*r+z.val)
  · intro j hj
    have hl : (j+1)*r ≤ R := (Nat.le_div_iff_mul_le hr).mp (mem_range.mp hj)
    rw [add_mul, one_mul] at hl
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.add_lt_add_left (ZMod.val_lt z) _).trans_le hl), ?_⟩
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
    exact (div_mul_cancel₀ u hq).symm
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_right hr (Nat.add_right_cancel he)

/-- At least half the field remains after excluding the roots of A. -/
private theorem available [Fact r.Prime] (ha : A.map (Int.castRingHom (ZMod r)) ≠ 0)
    (hd : 2*A.natDegree ≤ r) :
    r ≤ 2 * (univ.filter fun t : ZMod r =>
      (A.map (Int.castRingHom (ZMod r))).eval t ≠ 0).card := by
  let G := A.map (Int.castRingHom (ZMod r))
  have hz : (univ.filter fun t : ZMod r => G.eval t = 0).card ≤ A.natDegree := by
    refine (card_le_card ?_).trans ((Multiset.toFinset_card_le G.roots).trans
      ((card_roots' G).trans natDegree_map_le))
    intro t ht
    rw [Multiset.mem_toFinset, mem_roots ha, IsRoot.def]
    exact (mem_filter.mp ht).2
  have he := card_filter_add_card_filter_not (s := univ) (fun t : ZMod r => G.eval t = 0)
  rw [card_univ, ZMod.card] at he
  change r ≤ 2 * (univ.filter fun t : ZMod r => ¬G.eval t = 0).card
  omega

open scoped Classical in
theorem one_prime (hf : F.Monic) (hm : 0 < F.natDegree) [Fact r.Prime]
    (hr : r ≤ R) (hQ : ¬r ∣ Q) (ha : A.map (Int.castRingHom (ZMod r)) ≠ 0)
    (hd : 2*A.natDegree ≤ r) :
    R ≤ 4*F.natDegree * ((range R).filter fun b : ℕ => good F A Q b r).card := by
  let W := univ.filter fun t : ZMod r => (A.map (Int.castRingHom (ZMod r))).eval t ≠ 0
  let f (t : ZMod r) := F.eval₂ (Int.castRingHom (ZMod r)) t
  have hk (b : ℕ) : (W.filter (fun t => f t = (b : ZMod r)*Q)).card ≤
      F.natDegree * (if good F A Q b r then 1 else 0) := by
    split
    · let g := F.map (Int.castRingHom (ZMod r)) - C ((b : ZMod r)*Q)
      have hg : g.natDegree = F.natDegree := by
        unfold g
        rw [natDegree_sub_C, hf.natDegree_map]
      have hn : g ≠ 0 := by
        intro he
        rw [he, natDegree_zero] at hg
        omega
      rw [mul_one, ← hg]
      refine (card_le_card ?_).trans ((Multiset.toFinset_card_le g.roots).trans (card_roots' g))
      intro t ht
      rw [Multiset.mem_toFinset, mem_roots hn, IsRoot.def]
      unfold g
      rw [eval_sub, eval_C, eval_map, sub_eq_zero]
      exact (mem_filter.mp ht).2
    · next he =>
      have hh : (W.filter (fun t => f t = (b : ZMod r)*Q)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact he ⟨t, (mem_filter.mp (mem_filter.mp ht).1).2, (mem_filter.mp ht).2⟩
      rw [hh, card_empty, mul_zero]
  have hsum : W.card*(R/r) ≤ F.natDegree * ((range R).filter fun b : ℕ => good F A Q b r).card := by
    calc
      W.card*(R/r) = ∑ _ ∈ W, R/r := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ W, ((range R).filter fun b : ℕ => f t = (b : ZMod r)*Q).card :=
        sum_le_sum (fun t _ => occurrences hQ (f t))
      _ = ∑ b ∈ range R, (W.filter fun t => f t = (b : ZMod r)*Q).card := by
        simp only [Finset.card_filter]
        rw [sum_comm]
      _ ≤ _ := by
        rw [card_filter (fun b => good F A Q b r), Finset.mul_sum]
        exact sum_le_sum fun b _ => hk b
  have hr₀ : 0 < r := (Fact.out : r.Prime).pos
  have hv : 1 ≤ R/r := (Nat.le_div_iff_mul_le hr₀).mpr (by simpa)
  have hw := Nat.mul_le_mul_left r hv
  rw [mul_one] at hw
  have hx := Nat.div_add_mod R r
  have hy := Nat.mod_lt R hr₀
  have hW : r ≤ 2 * W.card := available ha hd
  have hprod := Nat.mul_le_mul_right (R/r) hW
  rw [mul_assoc] at hprod ⊢
  omega

open scoped Classical in
/-- Among primes that survive a size cutoff, omit those that annihilate
individual digit bases. A common shift captures at least a 1/(4m) fraction
of those remaining. The loss from the omitted primes is at most s.card*n. -/
theorem average (hf : F.Monic) (hm : 0 < F.natDegree) (hR : 0 < R)
    (pr : ∀ r ∈ S, r.Prime) (le : ∀ r ∈ S, r ≤ R) (ok : ∀ r ∈ S, ¬r ∣ Q)
    (degree : ∀ i ∈ s, (U i).natDegree < F.natDegree)
    (size : ∀ r ∈ S, 2*(s.card*(F.natDegree-1)) ≤ r)
    (nonzero : ∀ i ∈ s, ∃ j, (U i).coeff j ≠ 0 ∧ ((U i).coeff j).natAbs < 2^n) :
    ∃ b < R, S.card ≤ s.card*n +
      4*F.natDegree * (S.filter fun r => good F (∏ i ∈ s, U i) Q b r).card := by
  let A := ∏ i ∈ s, U i
  let bad (i : ι) := S.filter fun r => (U i).map (Int.castRingHom (ZMod r)) = 0
  let D := S \ s.biUnion bad
  have count : (s.biUnion bad).card ≤ s.card*n := by
    refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨j,hj,ht⟩ := nonzero i hi
    exact discarded pr hj ht
  have hS : S.card ≤ s.card*n + D.card := by
    have h := card_le_card (show S ⊆ s.biUnion bad ∪ D from by
      intro r hr
      by_cases h : r ∈ s.biUnion bad
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hr,h⟩))
    exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_right count _))
  have hdeg : A.natDegree ≤ s.card*(F.natDegree-1) := by
    refine (natDegree_prod_le s U).trans ?_
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => Nat.le_sub_one_of_lt (degree i hi)
  have hs : R * D.card ≤ ∑ b ∈ range R,
      4*F.natDegree * (D.filter fun r => good F A Q b r).card := by
    calc
      R*D.card = ∑ _ ∈ D, R := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ D, 4*F.natDegree * ((range R).filter fun b : ℕ => good F A Q b r).card := by
        refine sum_le_sum (fun r hr => ?_)
        obtain ⟨hrS,hrb⟩ := mem_sdiff.mp hr
        let _ : Fact r.Prime := ⟨pr r hrS⟩
        refine one_prime hf hm (le r hrS) (ok r hrS) ?_
          ((Nat.mul_le_mul_left _ hdeg).trans (size r hrS))
        rw [show A = ∏ i ∈ s, U i from rfl, Polynomial.map_prod, prod_ne_zero_iff]
        exact fun i hi he => hrb (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hrS, he⟩⟩)
      _ = _ := by
        simp only [Finset.card_filter, Finset.mul_sum]
        rw [sum_comm]
  have he : ∃ b < R, D.card ≤ 4*F.natDegree * (D.filter fun r => good F A Q b r).card := by
    by_contra! h
    have hx := sum_lt_sum_of_nonempty (s := range R) (nonempty_range_iff.mpr hR.ne')
      (fun b hb => h b (mem_range.mp hb))
    rw [sum_const, card_range, smul_eq_mul] at hx
    exact not_lt_of_ge hs hx
  obtain ⟨b,hb,hc⟩ := he
  refine ⟨b,hb,hS.trans (Nat.add_le_add_left (hc.trans (Nat.mul_le_mul_left _
    (card_le_card ?_))) _)⟩
  exact filter_subset_filter _ sdiff_subset

/-- The scalar samples at individual roots are also the samples at one
integer T common to the entire block, with T below the block modulus. -/
theorem combine (pr : ∀ r ∈ S, r.Prime) (t : (r : ℕ) → ZMod r)
    (root : ∀ r ∈ S, F.eval₂ (Int.castRingHom (ZMod r)) (t r) = 0) (Z : ℤ[X]) :
    ∃ T : ℤ, 0 ≤ T ∧ T < (∏ r ∈ S, (r : ℤ)) ∧
      ∀ r ∈ S, r ∣ (∏ q ∈ S, q) ∧
        ((F.eval T : ℤ) : ZMod r) = 0 ∧
        Z.eval₂ (Int.castRingHom (ZMod r)) (t r) = ((Z.eval T : ℤ) : ZMod r) := by
  let a (r : ℕ) := (t r).val
  have hn (r : ℕ) (hr : r ∈ S) := (pr r hr).ne_zero
  have hp : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun i hi j hj hij => (Nat.coprime_primes (pr i hi) (pr j hj)).mpr hij
  let T := Nat.chineseRemainderOfFinset a id S hn hp
  refine ⟨T.val, Int.natCast_nonneg _, ?_, ?_⟩
  · rw [← Nat.cast_prod]
    exact Int.ofNat_lt.mpr (Nat.chineseRemainderOfFinset_lt_prod a id hn hp)
  intro r hr
  let _ : NeZero r := NeZero.of_pos (pr r hr).pos
  let φ := Int.castRingHom (ZMod r)
  have he : φ (T.val : ℤ) = t r := by
    rw [map_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (T.property r hr)]
    exact ZMod.natCast_zmod_val _
  refine ⟨dvd_prod_of_mem (fun q => q) hr, ?_, ?_⟩
  · change φ (F.eval T.val) = 0
    rw [← eval₂_at_apply φ, he]
    exact root r hr
  · change Z.eval₂ φ (t r) = φ (Z.eval T.val)
    rw [← eval₂_at_apply φ, he]

end Supply

end

end Blocks

#print axioms Blocks.row_nonzero
#print axioms Blocks.annihilates
#print axioms Blocks.evaluation
#print axioms Blocks.product_nonzero
#print axioms Blocks.unit_coordinate
#print axioms Blocks.Centered.exact
#print axioms Blocks.Centered.truncation_range
#print axioms Blocks.Centered.stream_eq
#print axioms Blocks.count
#print axioms Blocks.Height.total_bound
#print axioms Blocks.Lattice.determinant
#print axioms Blocks.Lattice.Gram.ofLLL
#print axioms Blocks.Lattice.Gram.first_bound
#print axioms Blocks.block_size
#print axioms Blocks.multiplier_bound
#print axioms Blocks.count_of_blocks
#print axioms Blocks.Supply.good_iff
#print axioms Blocks.Supply.average
#print axioms Blocks.Supply.combine
