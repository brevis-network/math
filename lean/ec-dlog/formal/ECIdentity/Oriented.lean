import ECIdentity.Sector
import Mathlib.Data.Nat.Sqrt

/-!
# A degreewise finite oriented cone

All branch decisions and all exponents are computed over the integers.
The equality of the two coefficient systems is proved by cancellation of
a fixed-point-free reflection, first at fixed (ν,w,degree), then in a
commutative coefficient ring. The final theorem uses the regular quotient
from Boxes.lean and does not divide by a theta value or by 2.
-/

namespace ECIdentity.Oriented

open Finset ECIdentity.Cone
open ECIdentity.Boxes (zp zp_add zp_step spanIdx)
open ECIdentity.Duplication (twice_degree sign_even)
open ECIdentity.Sector (Hzero Hinfty endpoints)

variable {b K l ν k w : ℤ}

/-- Twice q_b, in coordinates (ν,w) where w = b l + k. -/
def slope (b ν w : ℤ) : ℤ := 2*w - 2*b^2*ν - b

def negative (q : ℤ) : ℤ := if q < 0 then 1 else 0

def oriented (b l ν k : ℤ) : ℤ := negative (slope b ν (b*l+k)) - Hinfty k

/-- The difference between the old and new indicator at fixed (ν,w). -/
def discrepancy (b ν w : ℤ) : ℤ := Hzero ν - negative (slope b ν w)

/-- Twice e_b expressed using the combined Laurent exponent. -/
def layer (b ν w l : ℤ) : ℤ := twicePower l ν (w-b*l)

def flip (b ν l : ℤ) : ℤ := 1+2*b*ν-l

theorem discrepancy_eq (b ν w l : ℤ) :
    quadrant ν (w-b*l) - oriented b l ν (w-b*l) = discrepancy b ν w := by
  rw [← endpoints, oriented, show b*l+(w-b*l) = w by ring, discrepancy]
  ring

theorem flip_properties (b ν w l : ℤ) :
    flip b ν (flip b ν l) = l ∧ flip b ν l ≠ l ∧
    layer b ν w (flip b ν l) = layer b ν w l ∧
    b*flip b ν l + (w-b*flip b ν l) = w := by
  unfold flip layer twicePower
  refine ⟨by ring, ?_, by ring, by ring⟩
  rw [show 1+2*b*ν-l = 1+2*(b*ν)-l by ring]
  omega

/-- There are at most two l indices in each degree layer. -/
theorem two_roots (b ν w l r : ℤ) :
    layer b ν w r = layer b ν w l ↔ r = l ∨ r = flip b ν l := by
  have h : layer b ν w r - layer b ν w l = (r-l)*(r-flip b ν l) := by
    unfold layer twicePower flip
    ring
  rw [← sub_eq_zero, h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem even_power (l ν k : ℤ) :
    twicePower l ν k = 2 * ((Duplication.degree l : ℤ) +
      Duplication.degree (-ν) + ν*k) := by
  have hl := twice_degree l
  have hn := twice_degree (-ν)
  rw [show (-ν)*(-ν-1) = ν*(ν+1) by ring] at hn
  unfold twicePower
  linarith only [hl, hn]

/-- Identity after completing squares and clearing denominators by 8 b². -/
theorem complete_square (b l ν k : ℤ) :
    4*b^2*twicePower l ν k + b^2 =
      (2*(b*l+k)-b)^2 + 4*k^2 + 4*b^2*(ν*(ν+1)) - 4*slope b ν (b*l+k)*k := by
  unfold slope twicePower
  ring

theorem oriented_cross (h : oriented b l ν k ≠ 0) :
    slope b ν (b*l+k) * k ≤ 0 := by
  unfold oriented negative Hinfty at h
  split_ifs at h
  · omega
  · exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
  · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  · omega

lemma consec (ν : ℤ) : 0 ≤ ν*(ν+1) := by
  rw [mul_comm ν]
  simpa using Duplication.consecutive_nonnegative (ν+1)

lemma cube_components (h : oriented b l ν k ≠ 0) :
    0 ≤ (2*(b*l+k)-b)^2 ∧ 0 ≤ k^2 ∧ 0 ≤ b^2*(ν*(ν+1)) ∧
    0 ≤ -(slope b ν (b*l+k)*k) :=
  ⟨sq_nonneg _, sq_nonneg _, mul_nonneg (sq_nonneg _) (consec _),
   neg_nonneg.mpr (oriented_cross h)⟩

/-- The new support has no negative degrees, including on the boundary. -/
theorem power_nonnegative (hb : 0 < b) (h : oriented b l ν k ≠ 0) :
    0 ≤ twicePower l ν k := by
  obtain ⟨ha,hk,hn,hq⟩ := cube_components h
  by_contra hr
  have hp : twicePower l ν k ≤ -1 := by omega
  have hneg := mul_le_mul_of_nonneg_left hp (sq_nonneg b)
  have hpos := pow_pos hb 2
  linarith only [complete_square b l ν k, hneg, ha, hk, hn, hq, hpos]

lemma parts_bounds (hK : 0 < K) (h : oriented b l ν k ≠ 0)
    (he : twicePower l ν k ≤ 2*K) :
    (2*(b*l+k)-b)^2 ≤ 9*b^2*K ∧ 4*k^2 ≤ 9*b^2*K ∧
    4*b^2*(ν*(ν+1)) ≤ 9*b^2*K ∧ -(4*slope b ν (b*l+k)*k) ≤ 9*b^2*K := by
  obtain ⟨ha,hk,hn,hq⟩ := cube_components h
  have h1 : 1 ≤ K := by omega
  have hp := mul_le_mul_of_nonneg_left he (sq_nonneg b)
  have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg b)
  have hh := complete_square b l ν k
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hk,hn,hq,hp,hm,hh]

/-- Squared versions of the l, ν, k and w bounds. The constants are a
little tighter than the ones required for the finite index window. -/
theorem coordinate_bounds (hK : 0 < K) (hb : 0 < b) (h : oriented b l ν k ≠ 0)
    (he : twicePower l ν k ≤ 2*K) :
    l^2 ≤ 16*K ∧ ν^2 ≤ 6*K ∧ k^2 ≤ 3*b^2*K ∧ (b*l+k)^2 ≤ 5*b^2*K := by
  obtain ⟨ha,hk,hn,_⟩ := parts_bounds hK h he
  have hpos := pow_pos hb 2
  have hm := mul_le_mul_of_nonneg_left (show 1 ≤ K by omega) hpos.le
  have hw : (b*l+k)^2 ≤ 5*b^2*K := by
    linarith only [ha, hm, sq_nonneg (2*(b*l+k)-2*b)]
  have hkk : k^2 ≤ 3*b^2*K := by linarith only [hk, sq_nonneg k]
  have hl : l^2 ≤ 16*K := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hw, hkk, sq_nonneg (b*l+2*k)]
  have hν : ν^2 ≤ 6*K := by
    have h2 : 4*(ν*(ν+1)) ≤ 9*K := by
      apply le_of_mul_le_mul_left _ hpos
      linarith only [hn]
    have ho : 1 ≤ K := by omega
    linarith only [h2, ho, sq_nonneg (ν+1)]
  exact ⟨hl,hν,hkk,hw⟩

theorem slope_bounds (hK : 0 < K) (hb : 0 < b) (h : oriented b l ν k ≠ 0)
    (he : twicePower l ν k ≤ 2*K) :
    slope b ν (b*l+k)^2 ≤ 100*b^4*K ∧
    |slope b ν (b*l+k)*(2*k+1)| ≤ 24*b^2*K := by
  obtain ⟨ha,_,_,hq⟩ := parts_bounds hK h he
  obtain ⟨_,hn,_,_⟩ := coordinate_bounds hK hb h he
  have h1 := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (show 1 ≤ b by omega) (show 2 ≤ 4 by decide)) hK.le
  have h2 := mul_le_mul_of_nonneg_left hn (show 0 ≤ b^4 by exact pow_nonneg hb.le _)
  have h3 : 0 < b^4*K := mul_pos (pow_pos hb _) hK
  have hsq : slope b ν (b*l+k)^2 ≤ 100*b^4*K := by
    unfold slope
    linarith only [ha, h1, h2, h3, sq_nonneg (2*(b*l+k)-b+2*b^2*ν)]
  have hu : |slope b ν (b*l+k)| ≤ 10*b^2*K := by
    have hp : 0 < 10*b^2*K := mul_pos (mul_pos (by decide) (pow_pos hb _)) hK
    apply (sq_le_sq₀ (abs_nonneg _) hp.le).mp
    rw [sq_abs]
    have hge := mul_le_mul_of_nonneg_right (show 1 ≤ K by omega) h3.le
    linarith only [hsq, hge]
  have hh := oriented_cross h
  have hp := mul_pos (pow_pos hb 2) hK
  refine ⟨hsq, ?_⟩
  rw [abs_le] at hu ⊢
  constructor <;> linarith only [hu.1, hu.2, hh, hp, hq]


/-! ## Exact cancellation at fixed ν, w and degree -/

lemma span_of_square {U : ℕ} (hh : l^2 ≤ (U:ℤ)^2) : l ∈ spanIdx U := by
  have hl : |l| ≤ (U:ℤ) :=
    (sq_le_sq₀ (abs_nonneg _) (Int.natCast_nonneg U)).mp (by rwa [sq_abs])
  rw [abs_le] at hl
  rw [spanIdx, mem_Icc]
  omega

/-- If the two descriptions differ below the degree bound, at least one
support is active and forces the index into the common short window. -/
theorem discrepancy_inside (hK : 0 < K) (hb : 0 < b) {U : ℕ}
    (hu : 16*K ≤ (U:ℤ)^2) (hd : discrepancy b ν w ≠ 0)
    (he : layer b ν w l ≤ 2*K) : l ∈ spanIdx U := by
  have hdiff := discrepancy_eq b ν w l
  by_cases h : oriented b l ν (w-b*l) = 0
  · have hq : quadrant ν (w-b*l) ≠ 0 := by omega
    have hl := (Sector.theta_window hK (Sector.energy_bounds hq
      (show twicePower l ν (w-b*l) ≤ 2*K from he)).1).2.1
    exact span_of_square (by omega)
  · exact span_of_square (le_trans (coordinate_bounds hK hb h he).1 hu)

variable {R : Type*} [CommRing R]

theorem flip_sign (b ν l : ℤ) :
    zp (-1:Rˣ) (flip b ν l+ν) = -zp (-1:Rˣ) (l+ν) := by
  rw [show flip b ν l+ν = 2*(b*ν-l)+(l+ν)+1 by unfold flip; ring,
    zp_step, zp_add, sign_even, one_mul]
  simp

/-- Arbitrary weights depending on the common degree can be used here.
The old cone and the oriented cone need not be separately stable under
reflection. Their discrepancy is stable. -/
theorem discrepancy_zero (hK : 0 < K) (hb : 0 < b) {U : ℕ}
    (hu : 16*K ≤ (U:ℤ)^2) (ν w : ℤ) (P : ℤ → Prop) [DecidablePred P]
    (hP : ∀ d, P d → d ≤ 2*K) (F : ℤ → R) :
    (∑ i ∈ spanIdx U with P (layer b ν w i),
       (discrepancy b ν w : R) * zp (-1:Rˣ) (i+ν) * F (layer b ν w i)) = 0 := by
  by_cases hd : discrepancy b ν w = 0
  · simp [hd]
  refine sum_involution (fun i _ => flip b ν i) ?_ ?_ ?_ ?_
  · intro i _
    rw [flip_sign, (flip_properties b ν w i).2.2.1]
    ring
  · intro i _ _
    exact (flip_properties b ν w i).2.1
  · intro i hi
    have hp : P (layer b ν w (flip b ν i)) := by
      rw [(flip_properties b ν w i).2.2.1]
      exact (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨discrepancy_inside hK hb hu hd (hP _ hp), hp⟩
  · intro i _
    exact (flip_properties b ν w i).1

theorem inner_connection (hK : 0 < K) (hb : 0 < b) {U : ℕ}
    (hu : 16*K ≤ (U:ℤ)^2) (ν w : ℤ) (P : ℤ → Prop) [DecidablePred P]
    (hP : ∀ d, P d → d ≤ 2*K) (F : ℤ → R) :
    (∑ i ∈ spanIdx U with P (layer b ν w i),
      (quadrant ν (w-b*i) : R) * zp (-1:Rˣ) (i+ν) * F (layer b ν w i)) =
    ∑ i ∈ spanIdx U with P (layer b ν w i),
      (oriented b i ν (w-b*i) : R) * zp (-1:Rˣ) (i+ν) * F (layer b ν w i) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  simp only [← sub_mul, ← Int.cast_sub, discrepancy_eq]
  exact discrepancy_zero hK hb hu ν w P hP F

/-- Equality of the signed coefficient of any fixed t^d Z^w at any ν.
This theorem holds over the integers and after any change of characteristic. -/
theorem coefficient_connection (hK : 0 < K) (hb : 0 < b) {U : ℕ}
    (hu : 16*K ≤ (U:ℤ)^2) (ν w d : ℤ) (hd : d ≤ K) :
    (∑ i ∈ spanIdx U with layer b ν w i = 2*d,
      (quadrant ν (w-b*i) : R) * zp (-1:Rˣ) (i+ν)) =
    ∑ i ∈ spanIdx U with layer b ν w i = 2*d,
      (oriented b i ν (w-b*i) : R) * zp (-1:Rˣ) (i+ν) := by
  simpa only [mul_one] using
    inner_connection hK hb hu ν w (fun n => n = 2*d) (by intros; omega) (fun _ => (1:R))

/-- The exponent is taken *after* adding the possibly negative νk.
Only on the original cone could that product be truncated first. -/
def orientedTerm (t : R) (z : Rˣ) (b : ℕ) (l ν k : ℤ) : R :=
  (oriented b l ν k : R) * zp (-1:Rˣ) (l+ν) *
    t^((twicePower l ν k / 2).toNat) * zp z ((b:ℤ)*l+k)

theorem change_in_window (hK : 0 < K) {b : ℕ} (hb : 0 < b) {U : ℕ}
    (hu : 16*K ≤ (U:ℤ)^2) (ν w : ℤ) (t : R) (z : Rˣ) :
    (∑ i ∈ spanIdx U with 0 ≤ layer b ν w i ∧ layer b ν w i ≤ 2*K,
      term t z b i ν (w-b*i)) =
    ∑ i ∈ spanIdx U with 0 ≤ layer b ν w i ∧ layer b ν w i ≤ 2*K,
      orientedTerm t z b i ν (w-b*i) := by
  have hw (i : ℤ) : (b:ℤ)*i + (w-b*i) = w := by ring
  have h := inner_connection hK (show 0 < (b:ℤ) by omega) hu ν w
    (fun d => 0 ≤ d ∧ d ≤ 2*K) (fun _ hd => hd.2) (fun d => t^(d/2).toNat * zp z w)
  simp only [all_integer_term, ← quadrant_half, orientedTerm, hw, layer, mul_assoc] at h ⊢
  exact h

lemma reorder (L N W : Finset ℤ) (f : ℤ → ℤ → ℤ → R) :
    (∑ i ∈ L, ∑ j ∈ N, ∑ w ∈ W, f i j w) =
      ∑ j ∈ N, ∑ w ∈ W, ∑ i ∈ L, f i j w := by
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [sum_comm]

theorem cone_to_oriented (hK : 0 < K) {b : ℕ} (hb : 0 < b) {U : ℕ}
    (hu : 16*K ≤ (U:ℤ)^2) (N W : Finset ℤ) (t : R) (z : Rˣ) :
    (∑ i ∈ spanIdx U, ∑ n ∈ N, ∑ u ∈ W with
       0 ≤ twicePower i n (u-b*i) ∧ twicePower i n (u-b*i) ≤ 2*K,
      term t z b i n (u-b*i)) =
    ∑ i ∈ spanIdx U, ∑ n ∈ N, ∑ u ∈ W with
       0 ≤ twicePower i n (u-b*i) ∧ twicePower i n (u-b*i) ≤ 2*K,
      orientedTerm t z b i n (u-b*i) := by
  simp only [sum_filter]
  rw [reorder, reorder (spanIdx U)]
  refine sum_congr rfl ?_
  intro n _
  refine sum_congr rfl ?_
  intro u _
  simpa only [layer, sum_filter] using change_in_window hK hb hu n u t z


/-! ## An actual finite set of all surviving triples, with no hidden bound -/

abbrev Triple := ℤ × ℤ × ℤ

lemma window_of_square {U : ℕ} (hh : l^2 ≤ (U:ℤ)^2) : l ∈ window U := by
  have hl : |l| ≤ (U:ℤ) :=
    (sq_le_sq₀ (abs_nonneg _) (Int.natCast_nonneg U)).mp (by rwa [sq_abs])
  rwa [window, mem_Icc, ← abs_le]

/-- Any window with U² ≥ 16(M+1) suffices for the oriented support at
all degrees 0 through M, including the special case M = 0. -/
theorem covered {M U b : ℕ} (hb : 0 < b) (hu : 16*((M:ℤ)+1) ≤ (U:ℤ)^2)
    (h : oriented b l ν k ≠ 0) (he : twicePower l ν k ≤ 2*(M:ℤ)) :
    l ∈ spanIdx U ∧ ν ∈ window U ∧ k ∈ window (b*U) ∧ (b:ℤ)*l+k ∈ window (b*U) := by
  have hp : 0 < (M:ℤ)+1 := by omega
  have hbound : twicePower l ν k ≤ 2*((M:ℤ)+1) := by omega
  obtain ⟨hl,hn,hk,hw⟩ := coordinate_bounds hp (by omega) h hbound
  have h3 := mul_le_mul_of_nonneg_left
    (show 3*((M:ℤ)+1) ≤ (U:ℤ)^2 by omega) (sq_nonneg (b:ℤ))
  have h5 := mul_le_mul_of_nonneg_left
    (show 5*((M:ℤ)+1) ≤ (U:ℤ)^2 by omega) (sq_nonneg (b:ℤ))
  refine ⟨span_of_square (by omega), window_of_square (by omega),
    window_of_square ?_, window_of_square ?_⟩
  · rw [Nat.cast_mul, mul_pow]
    linarith only [hk,h3]
  · rw [Nat.cast_mul, mul_pow]
    linarith only [hw,h5]

/-- The carrier is chosen on the same square-root scale as the support. -/
def width (M : ℕ) := 4*(M.sqrt+1)

lemma width_sufficient (M : ℕ) : 16*((M:ℤ)+1) ≤ (width M:ℤ)^2 := by
  have hs : 16*(M+1) ≤ (width M)^2 := by
    rw [width, mul_pow]
    exact Nat.mul_le_mul_left 16 (Nat.succ_le_succ_sqrt' M)
  exact_mod_cast hs

def support (M b : ℕ) : Finset Triple :=
  (spanIdx (width M) ×ˢ (window (width M) ×ˢ window (b*width M))).filter
    (fun p => oriented b p.1 p.2.1 p.2.2 ≠ 0 ∧
      twicePower p.1 p.2.1 p.2.2 ≤ 2*(M:ℤ))

theorem mem_support {M b : ℕ} (hb : 0 < b) (p : Triple) :
    p ∈ support M b ↔
      oriented b p.1 p.2.1 p.2.2 ≠ 0 ∧ twicePower p.1 p.2.1 p.2.2 ≤ 2*(M:ℤ) := by
  rw [support, mem_filter, and_iff_right_iff_imp]
  rintro ⟨h,he⟩
  obtain ⟨hl,hn,hk,_⟩ := covered hb (width_sufficient M) h he
  exact mem_product.mpr ⟨hl,mem_product.mpr ⟨hn,hk⟩⟩

theorem degreewise_finite {b : ℕ} (hb : 0 < b) (M : ℕ) :
    {p : Triple | oriented b p.1 p.2.1 p.2.2 ≠ 0 ∧
      twicePower p.1 p.2.1 p.2.2 ≤ 2*(M:ℤ)}.Finite := by
  apply (support M b).finite_toSet.subset
  intro p hp
  exact (mem_support hb p).mpr hp

/-- Corresponding finite carrier using (l,ν,w) instead of (l,ν,k). -/
def combinedSupport (M b U V : ℕ) : Finset Triple :=
  (spanIdx U ×ˢ (window U ×ˢ window V)).filter
    (fun p => oriented b p.1 p.2.1 (p.2.2-b*p.1) ≠ 0 ∧
      0 ≤ layer b p.2.1 p.2.2 p.1 ∧ layer b p.2.1 p.2.2 p.1 ≤ 2*(M:ℤ))

lemma mem_combined {M U V b : ℕ} (hb : 0 < b)
    (hu : 16*((M:ℤ)+1) ≤ (U:ℤ)^2) (hv : b*U ≤ V) (p : Triple) :
    p ∈ combinedSupport M b U V ↔ (p.1,p.2.1,p.2.2-b*p.1) ∈ support M b := by
  rw [combinedSupport, mem_filter, mem_support hb]
  constructor
  · intro h
    exact ⟨h.2.1,h.2.2.2⟩
  · rintro ⟨hs,he⟩
    obtain ⟨hl,hn,_,hw⟩ := covered hb hu hs he
    have hw' : p.2.2 ∈ window V := by
      change (b:ℤ)*p.1+(p.2.2-b*p.1) ∈ window (b*U) at hw
      rw [add_sub_cancel] at hw
      rw [window, mem_Icc] at hw ⊢
      omega
    exact ⟨mem_product.mpr ⟨hl,mem_product.mpr ⟨hn,hw'⟩⟩,
      hs,power_nonnegative (by omega) hs,he⟩

theorem change_coordinates {M U V b : ℕ} (hb : 0 < b)
    (hu : 16*((M:ℤ)+1) ≤ (U:ℤ)^2) (hv : b*U ≤ V)
    (f : ℤ → ℤ → ℤ → R) :
    (∑ p ∈ support M b, f p.1 p.2.1 p.2.2) =
    ∑ p ∈ combinedSupport M b U V, f p.1 p.2.1 (p.2.2-b*p.1) := by
  refine sum_bij' (fun p _ => (p.1,p.2.1,(b:ℤ)*p.1+p.2.2))
    (fun p _ => (p.1,p.2.1,p.2.2-b*p.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_combined hb hu hv]
    simpa only [add_sub_cancel_left] using hp
  · intro p hp
    exact (mem_combined hb hu hv p).mp hp
  · intro p _
    simp only [add_sub_cancel_left]
  · intro p _
    simp only [add_sub_cancel]
  · intro p _
    simp only [add_sub_cancel_left]

lemma combine_filtered (M U V b : ℕ) (t : R) (z : Rˣ) :
    (∑ p ∈ combinedSupport M b U V,
      orientedTerm t z b p.1 p.2.1 (p.2.2-b*p.1)) =
    ∑ i ∈ spanIdx U, ∑ n ∈ window U, ∑ u ∈ window V with
       0 ≤ twicePower i n (u-b*i) ∧ twicePower i n (u-b*i) ≤ 2*(M:ℤ),
      orientedTerm t z b i n (u-b*i) := by
  simp only [combinedSupport, sum_filter, sum_product, layer]
  refine sum_congr rfl ?_
  intro i _
  refine sum_congr rfl ?_
  intro n _
  refine sum_congr rfl ?_
  intro u _
  by_cases h : oriented b i n (u-b*i) = 0
  · simp [orientedTerm, h]
  · simp [h]

theorem oriented_window {M U V b : ℕ} {t : R} (ht : t^(M+1) = 0)
    (hb : 0 < b) (hu : 16*((M:ℤ)+1) ≤ (U:ℤ)^2)
    (hv : b*(U+1)+M+1 ≤ V) (z : Rˣ) :
    (∑ i ∈ spanIdx U, ∑ n ∈ window U, ∑ u ∈ window V with
      0 ≤ twicePower i n (u-b*i) ∧ twicePower i n (u-b*i) ≤ 2*(M:ℤ),
      orientedTerm t z b i n (u-b*i)) =
      Boxes.normalized ht z b * ∏ a ∈ range M, (1-t^(a+1))^3 := by
  have hu' : 2*M ≤ U^2 := by
    have hu'' : (2:ℤ)*M ≤ (U:ℤ)^2 := by omega
    exact_mod_cast hu''
  have h1 : 0 < (M:ℤ)+1 := by omega
  have hP : ∀ d : ℤ, 0 ≤ d ∧ d ≤ 2*(M:ℤ) → d ≤ 2*((M:ℤ)+1) := by
    intros; omega
  rw [← clipped_cone ht (Duplication.window_sufficient hu') hb hv z]
  simp only [sum_filter]
  rw [reorder, reorder (spanIdx U)]
  refine sum_congr rfl ?_
  intro n _
  refine sum_congr rfl ?_
  intro u _
  have hj := inner_connection h1 (show 0 < (b:ℤ) by omega) hu n u
    (fun d => 0 ≤ d ∧ d ≤ 2*(M:ℤ)) hP (fun d => t^(d/2).toNat * zp z u)
  have hw (i : ℤ) : (b:ℤ)*i + (u-b*i) = u := by ring
  simpa only [sum_filter, all_integer_term, ← quadrant_half, orientedTerm, hw, layer,
    mul_assoc] using hj.symm

/-- Summation over *all* triples of degree ≤ M recovers the regular
quotient times the Jacobi scalar. The boundary Z = 1 is included. -/
theorem oriented_series {M b : ℕ} {t : R} (ht : t^(M+1) = 0)
    (hb : 0 < b) (z : Rˣ) :
    (∑ p ∈ support M b, orientedTerm t z b p.1 p.2.1 p.2.2) =
      Boxes.normalized ht z b * ∏ a ∈ range M, (1-t^(a+1))^3 := by
  let U := width M
  let V := b*(U+1)+M+1
  have hv : b*U ≤ V := by unfold V; rw [mul_add]; omega
  rw [change_coordinates hb (width_sufficient M) hv, combine_filtered,
      oriented_window ht hb (width_sufficient M) (le_refl _) z]


/-! ## Slope partition for the new support

Write q = 2 q_b, 2 k + 1 = 2 η. The endpoint numerator X is arbitrary
and the common positive denominator is L. All comparisons remain exact. -/

variable {q X Y L A : ℤ}

def cut (L X q k : ℤ) : ℤ := if X*(2*k+1) ≤ L*(-q) then 1 else 0

def piece (L X Y q k : ℤ) : ℤ := cut L X q k - cut L Y q k

/-- A point on a separating line belongs to exactly the indicated side.
The strict side reverses for k negative. -/
theorem piece_exact (hL : 0 < L) (hX : 0 < X) (hXY : X ≤ Y) :
    piece L X Y q k ≠ 0 ↔
      (q < 0 ∧ 0 ≤ k ∧ X*(2*k+1) ≤ L*(-q) ∧ L*(-q) < Y*(2*k+1)) ∨
      (0 < q ∧ k < 0 ∧ Y*(2*k+1) ≤ L*(-q) ∧ L*(-q) < X*(2*k+1)) := by
  have hp : 0 ≤ k → 0 < X*(2*k+1) :=
    fun h => mul_pos hX (by omega)
  have hn : k < 0 → X*(2*k+1) < 0 :=
    fun h => mul_neg_of_pos_of_neg hX (by omega)
  have hs : 0 ≤ k → X*(2*k+1) ≤ Y*(2*k+1) :=
    fun h => mul_le_mul_of_nonneg_right hXY (by omega)
  have ht : k < 0 → Y*(2*k+1) ≤ X*(2*k+1) :=
    fun h => mul_le_mul_of_nonpos_right hXY (by omega)
  have hu : 0 ≤ q → L*(-q) ≤ 0 :=
    fun h => mul_nonpos_of_nonneg_of_nonpos hL.le (by omega)
  have hv : q ≤ 0 → 0 ≤ L*(-q) :=
    fun h => mul_nonneg hL.le (by omega)
  unfold piece cut
  split_ifs <;> omega

/-- A jump cannot introduce new support. Its sign agrees with the oriented one. -/
theorem piece_sign (hL : 0 < L) (hX : 0 < X) (hXY : X ≤ Y)
    (hd : piece L X Y q k ≠ 0) :
    piece L X Y q k = negative q - Hinfty k := by
  have hr := (piece_exact hL hX hXY).mp hd
  unfold piece cut negative Hinfty
  split_ifs <;> omega

theorem piece_range (hL : 0 < L) (hX : 0 < X) (hXY : X ≤ Y)
    (hd : piece L X Y q k ≠ 0) :
    X*|2*k+1| ≤ L*|q| ∧ L*|q| ≤ Y*|2*k+1| := by
  rcases (piece_exact hL hX hXY).mp hd with ⟨hq,hk,h1,h2⟩ | ⟨hq,hk,h1,h2⟩
  · rw [abs_of_neg hq, abs_of_nonneg (show 0 ≤ 2*k+1 by omega)]
    exact ⟨h1,h2.le⟩
  · rw [abs_of_nonneg hq.le, abs_of_neg (show 2*k+1 < 0 by omega), mul_neg, mul_neg]
    rw [mul_neg] at h1 h2
    omega

/-- These are exactly q_b² ≤ 6 b² K (Y/L) and (X/L) η² ≤ 6 b² K,
with both half-integers doubled and denominators cleared. -/
theorem piece_bounds (hK : 0 < K) (hb : 0 < b)
    (hL : 0 < L) (hX : 0 < X) (hXY : X ≤ Y)
    (hd : piece L X Y (slope b ν (b*l+k)) k ≠ 0)
    (he : twicePower l ν k ≤ 2*K) :
    L*slope b ν (b*l+k)^2 ≤ 24*b^2*K*Y ∧ X*(2*k+1)^2 ≤ 24*b^2*K*L := by
  have hs : oriented b l ν k ≠ 0 := by
    rw [oriented, ← piece_sign hL hX hXY hd]
    exact hd
  obtain ⟨hl,hu⟩ := piece_range hL hX hXY hd
  have hp := (slope_bounds hK hb hs he).2
  rw [abs_mul] at hp
  constructor
  · rw [← sq_abs]
    linarith only [mul_le_mul_of_nonneg_right hu (abs_nonneg (slope b ν (b*l+k))),
      mul_le_mul_of_nonneg_left hp (hX.le.trans hXY)]
  · rw [← sq_abs (2*k+1)]
    linarith only [mul_le_mul_of_nonneg_right hl (abs_nonneg (2*k+1)),
      mul_le_mul_of_nonneg_left hp hL.le]

theorem slope_nonzero (ho : Odd b) (ν w : ℤ) : slope b ν w ≠ 0 := by
  rcases ho with ⟨i,hi⟩
  unfold slope
  rw [show 2*b^2*ν = 2*(b^2*ν) by ring]
  omega

/-- With b² ≤ K, odd b, L ≥ 100 K², the absolute values of the two
doubled half-integers are both strictly between 0 and L. -/
theorem angle_bounds (hK : 0 < K) (hb : 0 < b) (ho : Odd b)
    (hbK : b^2 ≤ K) (hL : 100*K^2 ≤ L) (hs : oriented b l ν k ≠ 0)
    (he : twicePower l ν k ≤ 2*K) :
    0 < |slope b ν (b*l+k)| ∧ |slope b ν (b*l+k)| < L ∧
    0 < |2*k+1| ∧ |2*k+1| < L := by
  have hq := abs_pos.mpr (slope_nonzero ho ν (b*l+k))
  have hη := abs_pos.mpr (show 2*k+1 ≠ 0 by omega)
  have hp := (slope_bounds hK hb hs he).2
  rw [abs_mul] at hp
  have hprod : |slope b ν (b*l+k)| * |2*k+1| < L := by
    linarith only [hp, hL, pow_pos hK 2, mul_le_mul_of_nonneg_right hbK hK.le]
  have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ |2*k+1| by omega) hq.le
  have h2 := mul_le_mul_of_nonneg_right (show 1 ≤ |slope b ν (b*l+k)| by omega) hη.le
  rw [mul_one] at h1
  rw [one_mul] at h2
  exact ⟨hq,h1.trans_lt hprod,hη,h2.trans_lt hprod⟩

theorem cut_ends (hL : 0 < L) (hX : L^2 ≤ X)
    (hq : 0 < |q|) (hqL : |q| < L) (hkL : |2*k+1| < L) :
    cut L 1 q k = negative q ∧ cut L X q k = Hinfty k := by
  rw [abs_lt] at hqL hkL
  have hp : q < 0 → L ≤ L*(-q) := by
    intro h
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ -q by omega) hL.le
  have hn : 0 < q → L*(-q) ≤ -L := by
    intro h
    simpa only [mul_neg, mul_one] using
      mul_le_mul_of_nonneg_left (show -q ≤ -1 by omega) hL.le
  have ht : -X < L*(-q) ∧ L*(-q) < X := by
    constructor <;> linarith only [hX, mul_lt_mul_of_pos_left hqL.1 hL,
      mul_lt_mul_of_pos_left hqL.2 hL]
  have hX' : 0 ≤ X := (sq_nonneg _).trans hX
  have hu : 0 ≤ k → X ≤ X*(2*k+1) := by
    intro h
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ 2*k+1 by omega) hX'
  have hv : k < 0 → X*(2*k+1) ≤ -X := by
    intro h
    simpa only [mul_neg, mul_one] using
      mul_le_mul_of_nonneg_left (show 2*k+1 ≤ -1 by omega) hX'
  have := abs_pos.mp hq
  unfold cut negative Hinfty
  rw [one_mul]
  split_ifs <;> omega


/-- Telescope for the geometric grid X = A^j. It also holds off the
support, because every individual difference vanishes there. -/
theorem telescope (hK : 0 < K) (hb : 0 < b) (ho : Odd b)
    (hbK : b^2 ≤ K) (hL : 100*K^2 ≤ L) (hA : 1 ≤ A)
    {m : ℕ} (hm : L^2 ≤ A^m) (he : twicePower l ν k ≤ 2*K) :
    (∑ j ∈ range m, piece L (A^j) (A^(j+1)) (slope b ν (b*l+k)) k) =
    oriented b l ν k := by
  have hL' : 0 < L := by have := pow_pos hK 2; omega
  by_cases hs : oriented b l ν k = 0
  · rw [hs]
    apply sum_eq_zero
    intro j _
    by_contra hd
    exact hd ((piece_sign hL' (pow_pos (by omega : 0 < A) j)
      (pow_le_pow_right₀ hA (Nat.le_succ j)) hd).trans hs)
  obtain ⟨hq,hqL,_,hkL⟩ := angle_bounds hK hb ho hbK hL hs he
  obtain ⟨h1,h2⟩ := cut_ends hL' hm hq hqL hkL
  unfold piece
  rw [sum_range_sub' (fun j => cut L (A^j) (slope b ν (b*l+k)) k), pow_zero, h1, h2]
  rfl

/-- Exactly one nonzero piece at each surviving triple, and no pieces
elsewhere below the degree cutoff. This includes all grid-line ties. -/
theorem active_count (hK : 0 < K) (hb : 0 < b) (ho : Odd b)
    (hbK : b^2 ≤ K) (hL : 100*K^2 ≤ L) (hA : 1 ≤ A)
    {m : ℕ} (hm : L^2 ≤ A^m) (he : twicePower l ν k ≤ 2*K) :
    (↑((range m).filter (fun j =>
      piece L (A^j) (A^(j+1)) (slope b ν (b*l+k)) k ≠ 0)).card : ℤ) =
    if oriented b l ν k ≠ 0 then 1 else 0 := by
  have hL' : 0 < L := by have := pow_pos hK 2; omega
  have sign (j : ℕ) : piece L (A^j) (A^(j+1)) (slope b ν (b*l+k)) k ≠ 0 →
      piece L (A^j) (A^(j+1)) (slope b ν (b*l+k)) k = oriented b l ν k :=
    piece_sign hL' (pow_pos (by omega : 0 < A) j) (pow_le_pow_right₀ hA (Nat.le_succ j))
  rw [← sum_boole]
  by_cases hs : oriented b l ν k = 0
  · have zero (j : ℕ) : piece L (A^j) (A^(j+1)) (slope b ν (b*l+k)) k = 0 := by
      by_contra hd
      exact hd ((sign j hd).trans hs)
    simp [zero, hs]
  · apply mul_right_cancel₀ hs
    rw [sum_mul, if_pos hs, one_mul]
    simp_rw [fun j => Sector.one_jump _ _ (sign j)]
    exact telescope hK hb ho hbK hL hA hm he

/-- The product exponent cutoff applies separately to each factor. -/
theorem common_cutoff {ι : Type*} (s : Finset ι) (B I N J : ι → ℤ)
    (hb : ∀ i ∈ s, 0 < B i)
    (hc : ∀ i ∈ s, oriented (B i) (I i) (N i) (J i) ≠ 0)
    (he : ∑ i ∈ s, twicePower (I i) (N i) (J i) ≤ 2*K)
    {i : ι} (hi : i ∈ s) :
    twicePower (I i) (N i) (J i) ≤ 2*K := by
  exact le_trans (single_le_sum (f := fun j => twicePower (I j) (N j) (J j))
    (fun j hj => power_nonnegative (hb j hj) (hc j hj)) hi) he

/-- The quotient of k upon splitting k = Y y + r may be negative.
The bound below is valid even for b as large as 3Y. -/
theorem residue_bound {y r : ℤ} (hK : 0 < K) (hb : 0 < b)
    (hY : 0 < Y) (hbY : b ≤ 3*Y) (hs : oriented b l ν k ≠ 0)
    (he : twicePower l ν k ≤ 2*K) (hk : k = Y*y+r) (hr : 0 ≤ r) (hrY : r < Y) :
    y^2 ≤ 49*K := by
  have hkk := (coordinate_bounds hK hb hs he).2.2.1
  have hr2 := (sq_le_sq₀ hr hY.le).mpr hrY.le
  have hb2 := (sq_le_sq₀ hb.le (show 0 ≤ 3*Y by omega)).mpr hbY
  have h1 := mul_le_mul_of_nonneg_right hb2 hK.le
  have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ K by omega) (sq_nonneg Y)
  apply le_of_mul_le_mul_left _ (pow_pos hY 2)
  rw [hk] at hkk
  linarith only [hkk,hr2,h1,h2,sq_nonneg (Y*y+3*r),sq_nonneg Y]

/-- The full, slope-partitioned identity, after specialization to any
commutative ring. The weights are signed using integer indicators before
casting, including in characteristic two. -/
theorem partitioned_series {M b : ℕ} {t : R} (ht : t^(M+1) = 0)
    (hb : 0 < b) (ho : Odd (b:ℤ)) (hbM : (b:ℤ)^2 ≤ (M:ℤ))
    (hL : 100*(M:ℤ)^2 ≤ L) (hA : 1 ≤ A) {m : ℕ} (hm : L^2 ≤ A^m) (z : Rˣ) :
    (∑ j ∈ range m, ∑ p ∈ support M b,
      (piece L (A^j) (A^(j+1)) (slope b p.2.1 ((b:ℤ)*p.1+p.2.2)) p.2.2 : R) *
        zp (-1:Rˣ) (p.1+p.2.1) * t^((twicePower p.1 p.2.1 p.2.2 / 2).toNat) *
          zp z ((b:ℤ)*p.1+p.2.2)) =
      Boxes.normalized ht z b * ∏ a ∈ range M, (1-t^(a+1))^3 := by
  have hb' : 0 < (b:ℤ) := by omega
  have hM : 0 < (M:ℤ) := (pow_pos hb' 2).trans_le hbM
  rw [sum_comm, ← oriented_series ht hb z]
  refine sum_congr rfl ?_
  intro p hp
  have he := ((mem_support hb p).mp hp).2
  rw [← sum_mul, ← sum_mul, ← sum_mul, ← Int.cast_sum,
    telescope hM hb' ho hbM hL hA hm he]
  rfl


/-! ## Full Laurent coefficients without choosing a cutoff

For fixed (ν,w,d) all integral roots in l are summed. The ordinary cone
at ν = 0 is infinite before grouping by w, so one has to justify the
finiteness of the grouped coefficients separately. -/

theorem roots_finite (b ν w d : ℤ) : {i | layer b ν w i = 2*d}.Finite := by
  by_cases h : ∃ i, layer b ν w i = 2*d
  · obtain ⟨i,hi⟩ := h
    apply (Set.finite_singleton (flip b ν i)).insert i |>.subset
    intro j hj
    exact (two_roots b ν w i j).mp ((show layer b ν w j = 2*d from hj).trans hi.symm)
  · apply Set.finite_empty.subset
    intro i hi
    exact (h ⟨i,hi⟩).elim

noncomputable def roots (b ν w d : ℤ) : Finset ℤ := (roots_finite b ν w d).toFinset

theorem mem_roots {d i : ℤ} : i ∈ roots b ν w d ↔ layer b ν w i = 2*d := by
  rw [roots, Set.Finite.mem_toFinset]
  rfl

/-- C is an integer indicator, including its orientation. -/
noncomputable def layerCoeff (R : Type*) [CommRing R]
    (C : ℤ → ℤ → ℤ → ℤ) (b ν w d : ℤ) : R :=
  ∑ i ∈ roots b ν w d, (C i ν (w-b*i) : R) * zp (-1:Rˣ) (i+ν)

/-- Equality at every signed degree and Laurent exponent. No positivity
condition or size restriction on b is needed for the reflection itself. -/
theorem all_layer_coeffs (b ν w d : ℤ) :
    layerCoeff R (fun _ => quadrant) b ν w d = layerCoeff R (oriented b) b ν w d := by
  rw [layerCoeff, layerCoeff, ← sub_eq_zero, ← sum_sub_distrib]
  simp only [← sub_mul, ← Int.cast_sub, discrepancy_eq]
  refine sum_involution (fun i _ => flip b ν i) ?_ ?_ ?_ ?_
  · intro i _
    rw [flip_sign]
    ring
  · intro i _ _
    exact (flip_properties b ν w i).2.1
  · intro i hi
    rw [mem_roots, (flip_properties b ν w i).2.2.1]
    exact mem_roots.mp hi
  · intro i _
    exact (flip_properties b ν w i).1

theorem layerCoeff_inside {M b : ℕ} {d : ℤ} (hb : 0 < b) (hd : d ≤ (M:ℤ))
    (hc : layerCoeff R (oriented b) b ν w d ≠ 0) :
    0 ≤ d ∧ ν ∈ window (width M) ∧ w ∈ window (b*width M) := by
  by_contra hn
  apply hc
  unfold layerCoeff
  apply sum_eq_zero
  intro i hi
  have he : twicePower i ν (w-b*i) = 2*d := mem_roots.mp hi
  by_cases hs : oriented b i ν (w-b*i) = 0
  · simp [hs]
  have hp := power_nonnegative (by omega) hs
  obtain ⟨_,hn',_,hw⟩ := covered hb (width_sufficient M) hs (by omega)
  rw [add_sub_cancel] at hw
  exact (hn ⟨by omega, hn', hw⟩).elim

/-- At any fixed degree, even before summing in ν, only finitely many
pairs (ν,w) contribute on either side. The ν = 0 cancellation is included. -/
theorem grouped_finite (R : Type*) [CommRing R] {b : ℕ} (hb : 0 < b) (d : ℤ) :
    {p : ℤ × ℤ | layerCoeff R (fun _ => quadrant) b p.1 p.2 d ≠ 0 ∨
      layerCoeff R (oriented b) b p.1 p.2 d ≠ 0}.Finite := by
  apply (window (width d.toNat) ×ˢ window (b*width d.toNat)).finite_toSet.subset
  intro p hp
  have hc : layerCoeff R (oriented b) b p.1 p.2 d ≠ 0 := by
    rcases hp with hp | hp
    · rwa [all_layer_coeffs] at hp
    · exact hp
  exact mem_product.mpr (layerCoeff_inside (M := d.toNat) hb (by omega) hc).2


/-- The ordinary cone grouped by (ν,w,d) gives exactly the coefficient
of the finite oriented sum. Any ν-window containing the given interval
can be used, with no choice of an l- or k-cutoff on the ordinary side. -/
theorem full_coefficient (R : Type*) [CommRing R] {M b : ℕ} (hb : 0 < b)
    (w d : ℤ) (hd : d ≤ (M:ℤ)) {N : Finset ℤ} (hN : window (width M) ⊆ N) :
    (∑ n ∈ N, layerCoeff R (fun _ => quadrant) b n w d) =
    ∑ p ∈ support M b with twicePower p.1 p.2.1 p.2.2 = 2*d ∧ (b:ℤ)*p.1+p.2.2 = w,
      (oriented b p.1 p.2.1 p.2.2 : R) * zp (-1:Rˣ) (p.1+p.2.1) := by
  have hmap : ∀ p ∈ (support M b).filter (fun p =>
      twicePower p.1 p.2.1 p.2.2 = 2*d ∧ (b:ℤ)*p.1+p.2.2 = w), p.2.1 ∈ N := by
    intro p hp
    obtain ⟨hs,he⟩ := (mem_support hb p).mp (mem_filter.mp hp).1
    exact hN (covered hb (width_sufficient M) hs he).2.1
  rw [← sum_fiberwise_of_maps_to (g := fun p : Triple => p.2.1) hmap]
  refine sum_congr rfl ?_
  intro n _
  rw [all_layer_coeffs, layerCoeff]
  have hne : ∀ i ∈ roots b n w d,
      (oriented b i n (w-b*i) : R) * zp (-1:Rˣ) (i+n) ≠ 0 →
      oriented b i n (w-b*i) ≠ 0 := by
    intro i _ h hi
    exact h (by simp [hi])
  rw [← sum_filter_of_ne hne]
  refine sum_bij' (fun i _ => (i,n,w-b*i)) (fun p _ => p.1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hroot,hs⟩ := mem_filter.mp hi
    have he : twicePower i n (w-b*i) = 2*d := mem_roots.mp hroot
    have hmem := (mem_support (M := M) hb (i,n,w-b*i)).mpr
      ⟨hs,he.le.trans (by omega)⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hmem,he,by simp⟩,rfl⟩
  · rintro ⟨i,u,r⟩ hp
    simp only [mem_filter, mem_support hb] at hp
    obtain ⟨⟨⟨hs,_⟩,he,hw⟩,rfl⟩ := hp
    simp only [← hw, mem_filter, mem_roots, layer, add_sub_cancel_left]
    exact ⟨he,hs⟩
  · intro i _
    rfl
  · rintro ⟨i,u,r⟩ hp
    simp only [mem_filter] at hp
    obtain ⟨⟨_,_,hw⟩,rfl⟩ := hp
    simp only [← hw, add_sub_cancel_left]
  · intro i _
    rfl

#print axioms discrepancy_eq
#print axioms flip_properties
#print axioms two_roots
#print axioms even_power
#print axioms complete_square
#print axioms oriented_cross
#print axioms consec
#print axioms cube_components
#print axioms power_nonnegative
#print axioms parts_bounds
#print axioms coordinate_bounds
#print axioms slope_bounds
#print axioms span_of_square
#print axioms discrepancy_inside
#print axioms flip_sign
#print axioms discrepancy_zero
#print axioms inner_connection
#print axioms coefficient_connection
#print axioms change_in_window
#print axioms reorder
#print axioms cone_to_oriented
#print axioms window_of_square
#print axioms covered
#print axioms width_sufficient
#print axioms mem_support
#print axioms degreewise_finite
#print axioms mem_combined
#print axioms change_coordinates
#print axioms combine_filtered
#print axioms oriented_window
#print axioms oriented_series
#print axioms piece_exact
#print axioms piece_sign
#print axioms piece_range
#print axioms piece_bounds
#print axioms slope_nonzero
#print axioms angle_bounds
#print axioms cut_ends
#print axioms telescope
#print axioms active_count
#print axioms common_cutoff
#print axioms residue_bound
#print axioms partitioned_series
#print axioms roots_finite
#print axioms mem_roots
#print axioms all_layer_coeffs
#print axioms layerCoeff_inside
#print axioms grouped_finite
#print axioms full_coefficient

end ECIdentity.Oriented
