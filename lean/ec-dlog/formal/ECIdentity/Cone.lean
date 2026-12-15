import ECIdentity.Duplication

/-!
# A signed cone with a boundary cancellation

The signs are defined on integers. Their difference from a positive or negative
quadrant indicator has the indicated factor two before passing to any ring.
Product terms can therefore be used in characteristic two as well.

The line ν = 0 has an infinite geometric direction before pairing. The finite
identity below is derived by retaining a window in the *combined* Laurent
index w = b l + k, rather than truncating the two geometric tails separately.
The result is a regular quotient, even when 1-Z is a zero divisor.
-/

namespace ECIdentity.Cone

open Finset ECIdentity.Boxes ECIdentity.Duplication

variable {R : Type*} [CommRing R]

/-- Positive at zero. -/
def sgn (n : ℤ) : ℤ := if 0 ≤ n then 1 else -1

def quadrant (ν k : ℤ) : ℤ :=
  if 0 ≤ ν ∧ 0 ≤ k then 1 else if ν < 0 ∧ k < 0 then -1 else 0

theorem twice_quadrant (ν k : ℤ) :
    2 * quadrant ν k = sgn ν + sgn k := by
  unfold quadrant sgn
  split_ifs <;> omega

theorem quadrant_half (ν k : ℤ) :
    quadrant ν k = (sgn ν + sgn k) / 2 := by
  have := twice_quadrant ν k
  omega

lemma product_nonnegative {ν k : ℤ} (h : quadrant ν k ≠ 0) : 0 ≤ ν*k := by
  unfold quadrant at h
  split at h
  · next h₁ => exact mul_nonneg h₁.1 h₁.2
  split at h
  · next h₂ => exact mul_nonneg_of_nonpos_of_nonpos h₂.1.le h₂.2.le
  exact (h rfl).elim

/-- Joint t-degree in the signed cone. -/
def coneDegree (l ν k : ℤ) : ℕ := degree l + degree (-ν) + (ν*k).toNat

theorem coneDegree_eq {ν k : ℤ} (h : quadrant ν k ≠ 0) (l : ℤ) :
    2 * (coneDegree l ν k : ℤ) = l*(l-1) + ν*(ν+1) + 2*ν*k := by
  have h1 := twice_degree l
  have h2 := twice_degree (-ν)
  rw [show (-ν)*(-ν-1) = ν*(ν+1) by ring] at h2
  rw [coneDegree, Nat.cast_add, Nat.cast_add, Int.toNat_of_nonneg (product_nonnegative h)]
  rw [show 2*ν*k = 2*(ν*k) by ring]
  omega

/-- One term of the product of theta with the signed Lambert cone. -/
def term (t : R) (z : Rˣ) (b : ℕ) (l ν k : ℤ) : R :=
  (quadrant ν k : R) * B t l * B t (-ν) * t^(ν*k).toNat * zp z ((b:ℤ)*l+k)

lemma minus_one_neg (n : ℤ) : zp (-1:Rˣ) (-n) = zp (-1:Rˣ) n := by
  have h : (-1:Rˣ)⁻¹ = -1 := by
    apply inv_eq_of_mul_eq_one_right
    simp
  rw [zp, zpow_neg, ← inv_zpow, h, zp]

theorem term_quadratic (t : R) (z : Rˣ) (b : ℕ) (l ν k : ℤ) :
    term t z b l ν k =
      (quadrant ν k : R) * zp (-1:Rˣ) (l+ν) *
      t^coneDegree l ν k * zp z ((b:ℤ)*l+k) := by
  rw [term, B_quadratic, B_quadratic, minus_one_neg, zp_add (-1:Rˣ) l ν,
    coneDegree, pow_add, pow_add]
  unfold degree
  ring

def reflect (b : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (1-p.1, p.2 + (b:ℤ)*(2*p.1-1))

theorem reflect_properties (b : ℕ) (p : ℤ × ℤ) :
    reflect b (reflect b p) = p ∧ reflect b p ≠ p ∧
    degree (reflect b p).1 = degree p.1 ∧
    (b:ℤ)*(reflect b p).1 + (reflect b p).2 = (b:ℤ)*p.1 + p.2 := by
  rcases p with ⟨l,k⟩
  simp only [reflect, ne_eq, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring⟩, by omega, ?_, by ring⟩
  unfold degree
  rw [show (1-l)*(1-l-1) = l*(l-1) by ring]

lemma term_face (t : R) (z : Rˣ) (b : ℕ) (l k : ℤ) :
    term t z b l 0 k = if 0 ≤ k then B t l * zp z ((b:ℤ)*l+k) else 0 := by
  have hb : B t 0 = 1 := by simp [B, A_zero]
  simp only [term, quadrant, neg_zero, hb, zero_mul, Int.toNat_zero, pow_zero,
    mul_one, le_refl, true_and, lt_self_iff_false, false_and, if_false]
  split <;> simp

theorem opposite_sign (t : R) (z : Rˣ) (b : ℕ) (p : ℤ × ℤ)
    (h : 0 ≤ p.2) (h' : 0 ≤ (reflect b p).2) :
    term t z b p.1 0 p.2 + term t z b (reflect b p).1 0 (reflect b p).2 = 0 := by
  rw [term_face, term_face, if_pos h, if_pos h', (reflect_properties b p).2.2.2,
      show (reflect b p).1 = 1-p.1 by rfl, B_reflect]
  ring

/-- Any finite set of admissible pairs closed under the fixed-point-free
reflection has sum zero. The optional weight may depend on both invariants. -/
theorem cancel_pairs (t : R) (z : Rˣ) (b : ℕ) (s : Finset (ℤ × ℤ))
    (h : ∀ p ∈ s, 0 ≤ p.2) (hs : ∀ p ∈ s, reflect b p ∈ s)
    (F : ℕ → ℤ → R) :
    ∑ p ∈ s, term t z b p.1 0 p.2 * F (degree p.1) ((b:ℤ)*p.1+p.2) = 0 := by
  refine sum_involution (fun p _ => reflect b p) ?_ ?_ hs ?_
  · intro p hp
    rw [(reflect_properties b p).2.2.1, (reflect_properties b p).2.2.2,
      ← add_mul, opposite_sign t z b p (h p hp) (h _ (hs p hp)), zero_mul]
  · intro p _ _
    exact (reflect_properties b p).2.1
  · intro p _
    exact (reflect_properties b p).1

/-- The unmatched part is l = -j and 0 ≤ k < b (2j+1). -/
theorem residual_iff (b : ℕ) (l k : ℤ) :
    (0 ≤ k ∧ (reflect b (l,k)).2 < 0) ↔
      ∃ j : ℕ, l = -(j:ℤ) ∧ 0 ≤ k ∧ k < (b:ℤ)*(2*j+1) := by
  change (0 ≤ k ∧ k + (b:ℤ)*(2*l-1) < 0) ↔ _
  constructor
  · rintro ⟨hk,hr⟩
    have hl : l ≤ 0 := by
      by_contra hh
      have : 0 ≤ (b:ℤ)*(2*l-1) := mul_nonneg (by omega) (by omega)
      omega
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, l = -(j:ℤ) := ⟨(-l).toNat, by omega⟩
    refine ⟨j,rfl,hk,?_⟩
    rw [show (b:ℤ)*(2*(-j)-1) = -(b*(2*(j:ℤ)+1)) by ring] at hr
    omega
  · rintro ⟨j,rfl,hk,hu⟩
    rw [show (b:ℤ)*(2*(-j)-1) = -(b*(2*(j:ℤ)+1)) by ring]
    omega

lemma degree_neg (j : ℕ) : degree (-(j:ℤ)) = tri j := by
  rw [degree, show -(j:ℤ) * (-j-1) = ((j*(j+1):ℕ):ℤ) by push_cast; ring,
    Int.toNat_natCast, tri]

lemma degree_pos (j : ℕ) : degree ((j:ℤ)+1) = tri j := by
  rw [degree, show ((j:ℤ)+1) * (j+1-1) = ((j*(j+1):ℕ):ℤ) by push_cast; ring,
    Int.toNat_natCast, tri]

lemma term_face_w (t : R) (z : Rˣ) (b : ℕ) (l w : ℤ) :
    term t z b l 0 (w-b*l) = if (b:ℤ)*l ≤ w then B t l * zp z w else 0 := by
  rw [term_face, show (b:ℤ)*l+(w-b*l) = w by ring]
  simp only [sub_nonneg]

/-- A finite w-window may be chosen separately for each triangular degree.
The boundary cancellation is exact before imposing nilpotence. -/
theorem boundary_window (U : ℕ) (t : R) (z : Rˣ) (b : ℕ)
    (W : ℕ → Finset ℤ) (F : ℕ → ℤ → R) :
    (∑ l ∈ spanIdx U, ∑ w ∈ W (degree l),
      term t z b l 0 (w-b*l) * F (degree l) w) =
    ∑ j ∈ range (U+1), A t j *
      ∑ w ∈ W (tri j) with (b:ℤ)*(-j) ≤ w ∧ w < (b:ℤ)*(j+1),
        zp z w * F (tri j) w := by
  rw [pair_idx]
  refine sum_congr rfl ?_
  intro j _
  simp only [degree_neg, degree_pos, term_face_w, B_neg, B_pos,
    ← sum_add_distrib, sum_filter, mul_sum]
  refine sum_congr rfl ?_
  intro w _
  have h : (b:ℤ)*(-j) ≤ (b:ℤ)*(j+1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
  split_ifs <;> first | omega | ring


/-- Biject the unpaired interval with its base-b quotient and remainder. -/
theorem interval_block (z : Rˣ) {b : ℕ} (hb : 0 < b) (j : ℕ) :
    ∑ w ∈ Ico ((b:ℤ)*(-j)) ((b:ℤ)*(j+1)), zp z w = block z b j := by
  have hb' : 0 < (b:ℤ) := by omega
  let f (p : ℤ × ℕ) := zp z ((b:ℤ)*p.1+p.2)
  have heq : (∑ p ∈ Icc (-(j:ℤ)) j ×ˢ range b, f p) = block z b j := by
    simp only [f, sum_product, block]
  rw [← heq]
  refine sum_bij' (fun w _ => (w / (b:ℤ), (w % (b:ℤ)).toNat))
    (fun p _ => (b:ℤ)*p.1+p.2) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_Ico, mul_comm (b:ℤ), mul_comm (b:ℤ)] at hw
    have hlo := (Int.le_ediv_iff_mul_le hb').mpr hw.1
    have hhi := (Int.ediv_lt_iff_lt_mul hb').mpr hw.2
    have hm := Int.emod_lt_of_pos w hb'
    simp only [mem_product, mem_Icc, mem_range]
    omega
  · rintro ⟨u,r⟩ hp
    simp only [mem_product, mem_Icc, mem_range] at hp
    have hl := mul_le_mul_of_nonneg_left hp.1.1 hb'.le
    have hh := mul_le_mul_of_nonneg_left hp.1.2 hb'.le
    simp only [mem_Ico, mul_add, mul_one]
    omega
  · intro w _
    exact (congrArg ((b:ℤ)*(w/b)+·) (Int.toNat_of_nonneg
      (Int.emod_nonneg w hb'.ne'))).trans (Int.mul_ediv_add_emod w b)
  · rintro ⟨u,r⟩ hp
    simp only [mem_product, mem_Icc, mem_range] at hp
    have he : ((b:ℤ)*u+r)/b = u ∧ ((b:ℤ)*u+r)%b = r :=
      (Int.ediv_emod_unique hb').mpr ⟨by ring, by omega, by omega⟩
    simp [he]
  · intro w _
    simp only [f, Int.toNat_of_nonneg (Int.emod_nonneg w hb'.ne'), Int.mul_ediv_add_emod]

def window (V : ℕ) : Finset ℤ := Icc (-(V:ℤ)) V

theorem boundary_fine {M U V b : ℕ} {t : R} (ht : t^(M+1) = 0)
    (hU : M < tri (U+1)) (hb : 0 < b) (hV : b*(U+1) ≤ V) (z : Rˣ) :
    (∑ l ∈ spanIdx U, ∑ w ∈ window V, term t z b l 0 (w-b*l)) = rectSum U t z b := by
  have hw := boundary_window U t z b (fun _ => window V) (fun _ _ => 1)
  simp only [mul_one] at hw
  rw [hw, rectSum_fine ht hU, geomTheta]
  trans geomTheta U t z b
  · unfold geomTheta
    refine sum_congr rfl ?_
    intro j hj
    have hj' : (j:ℤ)+1 ≤ (U:ℤ)+1 := by rw [mem_range] at hj; omega
    have hlo := mul_le_mul_of_nonneg_left hj' (show (0:ℤ) ≤ b by omega)
    have hv : (b:ℤ)*(U+1) ≤ V := by exact_mod_cast hV
    have hs : {w ∈ window V | (b:ℤ)*(-j) ≤ w ∧ w < (b:ℤ)*(j+1)} =
        Ico ((b:ℤ)*(-j)) ((b:ℤ)*(j+1)) := by
      ext w
      simp only [mem_filter, window, mem_Icc, mem_Ico, mul_neg]
      rw [mul_add (b:ℤ) j, mul_one] at hlo ⊢
      omega
    rw [hs, interval_block z hb j]
  · unfold geomTheta
    apply sum_change
    · intro i _ hi
      rw [mem_range] at hi
      rw [A_vanish ht (by omega), zero_mul]
    · intro i _ hi
      rw [mem_range] at hi
      rw [fine_A ht hU (by omega), zero_mul]

lemma term_pos (t : R) (z : Rˣ) (b : ℕ) (l : ℤ) (ν k : ℕ) :
    term t z b l ν k = B t l * K t ν k * zp z ((b:ℤ)*l+k) := by
  have hq : quadrant ν k = 1 := by simp [quadrant]
  rw [term, hq, B_neg, K, ← Nat.cast_mul, Int.toNat_natCast, Int.cast_one]
  ring

lemma term_neg (t : R) (z : Rˣ) (b : ℕ) (l : ℤ) {ν : ℕ} (hν : 1 ≤ ν) (k : ℕ) :
    term t z b l (-ν) (-k-1) = -(B t l * K t ν k * zp z ((b:ℤ)*l+(-k-1))) := by
  have hq : quadrant (-ν) (-k-1) = -1 := by unfold quadrant; split_ifs <;> omega
  have hπ : (-(ν:ℤ))*(-k-1) = ((ν + ν*k:ℕ):ℤ) := by push_cast; ring
  have hA : B t ν * t^ν = A t ν := by
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, ν = j+1 := ⟨ν-1, by omega⟩
    rw [Nat.cast_succ, B_pos, A_succ]
    ring
  rw [term, hq, neg_neg, hπ, Int.toNat_natCast, pow_add,
    Int.cast_neg, Int.cast_one, K, ← hA]
  ring

lemma no_term {ν k : ℤ} (h : (0 ≤ ν ∧ k < 0) ∨ (ν < 0 ∧ 0 ≤ k))
    (t : R) (z : Rˣ) (b : ℕ) (l : ℤ) :
    term t z b l ν k = 0 := by
  have hq : quadrant ν k = 0 := by unfold quadrant; split_ifs <;> omega
  rw [term, hq, Int.cast_zero, zero_mul, zero_mul, zero_mul, zero_mul]


lemma center_sum {S : Type*} [AddCommMonoid S] (U : ℕ) (f : ℤ → S) :
    (∑ ν ∈ window U, f ν) =
      f 0 + ∑ ν ∈ Icc 1 U, (f ν + f (-ν)) := by
  let P := (Icc 1 U).image (fun n : ℕ => (n:ℤ))
  let N := (Icc 1 U).image (fun n : ℕ => -(n:ℤ))
  have h : window U = insert 0 (P ∪ N) := by
    ext i
    simp only [window, mem_Icc, mem_insert, mem_union, P, N, mem_image]
    constructor
    · intro hi
      rcases lt_trichotomy i 0 with hi' | hi' | hi'
      · exact Or.inr (Or.inr ⟨(-i).toNat, by omega⟩)
      · exact Or.inl hi'
      · exact Or.inr (Or.inl ⟨i.toNat, by omega⟩)
    · rintro (rfl | ⟨n,hn,rfl⟩ | ⟨n,hn,rfl⟩) <;> omega
  have hn : (0:ℤ) ∉ P ∪ N := by
    simp only [mem_union, P, N, mem_image, mem_Icc]
    rintro (⟨n,hn,hz⟩ | ⟨n,hn,hz⟩) <;> omega
  have hd : Disjoint P N := by
    rw [disjoint_left]
    intro i hi hj
    simp only [P, N, mem_image, mem_Icc] at hi hj
    obtain ⟨n,hn,rfl⟩ := hi
    obtain ⟨m,hm,h⟩ := hj
    omega
  rw [h, sum_insert hn, sum_union hd, sum_add_distrib]
  unfold P N
  rw [sum_image, sum_image]
  · intro x hx y hy hxy
    simp only at hxy
    omega
  · intro x hx y hy hxy
    simp only at hxy
    omega

/-- Every potentially nonzero translated tail term is in this window. -/
lemma covers {M U V b : ℕ} (hV : b*(U+1)+M+1 ≤ V)
    {l : ℤ} (hl : l ∈ spanIdx U) {k : ℤ} (hk : -(M:ℤ)-1 ≤ k ∧ k ≤ M) :
    (b:ℤ)*l+k ∈ window V := by
  rw [spanIdx, mem_Icc] at hl
  have lo := mul_le_mul_of_nonneg_left hl.1 (show (0:ℤ) ≤ b by omega)
  have hi := mul_le_mul_of_nonneg_left hl.2 (show (0:ℤ) ≤ b by omega)
  have hv : (b:ℤ)*(U+1)+M+1 ≤ V := by exact_mod_cast hV
  rw [mul_neg] at lo
  rw [mul_add, mul_one] at hi hv
  rw [window, mem_Icc]
  omega

theorem positive_tail {M U V b : ℕ} {t : R} (ht : t^(M+1) = 0)
    (hV : b*(U+1)+M+1 ≤ V) (z : Rˣ) {l : ℤ} (hl : l ∈ spanIdx U)
    {ν : ℕ} (hν : 1 ≤ ν) :
    (∑ w ∈ window V, term t z b l ν (w-b*l)) =
      ∑ k ∈ range (M+1), B t l * K t ν k * zp z ((b:ℤ)*l+k) := by
  symm
  refine sum_of_injOn (fun k : ℕ => (b:ℤ)*l+k) ?_ ?_ ?_ ?_
  · intro x hx y hy hxy
    simp only at hxy
    omega
  · intro k hk
    change k ∈ range (M+1) at hk
    rw [mem_range] at hk
    exact covers hV hl (k := k) (by omega)
  · intro w _ hw
    by_cases hk : w - (b:ℤ)*l < 0
    · exact no_term (Or.inl ⟨by omega, hk⟩) _ _ _ _
    obtain ⟨k,hk'⟩ : ∃ k : ℕ, w - (b:ℤ)*l = k := ⟨(w-b*l).toNat,by omega⟩
    have hm : M < k := by
      by_contra h
      exact hw ⟨k, mem_range.mpr (by omega), by simp only; omega⟩
    rw [hk', term_pos, K_outside ht hν (Or.inr hm), mul_zero, zero_mul]
  · intro k _
    simp only [add_sub_cancel_left, term_pos]

theorem negative_tail {M U V b : ℕ} {t : R} (ht : t^(M+1) = 0)
    (hV : b*(U+1)+M+1 ≤ V) (z : Rˣ) {l : ℤ} (hl : l ∈ spanIdx U)
    {ν : ℕ} (hν : 1 ≤ ν) :
    (∑ w ∈ window V, term t z b l (-ν) (w-b*l)) =
      -(∑ k ∈ range (M+1), B t l * K t ν k * zp z ((b:ℤ)*l+(-k-1))) := by
  rw [← sum_neg_distrib]
  symm
  refine sum_of_injOn (fun k : ℕ => (b:ℤ)*l+(-k-1)) ?_ ?_ ?_ ?_
  · intro x hx y hy hxy
    simp only at hxy
    omega
  · intro k hk
    change k ∈ range (M+1) at hk
    rw [mem_range] at hk
    exact covers hV hl (k := -(k:ℤ)-1) (by omega)
  · intro w _ hw
    by_cases hk : 0 ≤ w - (b:ℤ)*l
    · exact no_term (Or.inr ⟨by omega, hk⟩) _ _ _ _
    obtain ⟨k,hk'⟩ : ∃ k : ℕ, w - (b:ℤ)*l = -k-1 :=
      ⟨(-(w-b*l)-1).toNat,by omega⟩
    have hm : M < k := by
      by_contra h
      exact hw ⟨k, mem_range.mpr (by omega), by simp only; omega⟩
    rw [hk', term_neg _ _ _ _ hν, K_outside ht hν (Or.inr hm), mul_zero, zero_mul, neg_zero]
  · intro k _
    simp only [add_sub_cancel_left, term_neg _ _ _ _ hν]

/-- The finite cone uses all signed ν, all signed l, and all retained combined
Laurent exponents w.  Its implicit geometric index is k = w - b l. -/
def signedCone (U V : ℕ) (t : R) (z : Rˣ) (b : ℕ) : R :=
  ∑ l ∈ spanIdx U, ∑ ν ∈ window U, ∑ w ∈ window V,
    term t z b l ν (w-b*l)

theorem signedCone_boxes {M U V b : ℕ} {t : R} (ht : t^(M+1) = 0)
    (hU : M < tri (U+1)) (hb : 0 < b) (hV : b*(U+1)+M+1 ≤ V) (z : Rˣ) :
    signedCone U V t z b = rectSum U t z b +
      (fineTail M U t z b (fun k => k) - fineTail M U t z b (fun k => -(k:ℤ)-1)) := by
  unfold signedCone
  simp_rw [center_sum U]
  rw [sum_add_distrib, boundary_fine ht hU hb (by omega) z]
  congr 1
  unfold fineTail
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro l hl
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro ν hν
  rw [positive_tail ht hV z hl (mem_Icc.mp hν).1,
      negative_tail ht hV z hl (mem_Icc.mp hν).1, sub_eq_add_neg]

/-- Exact finite signed-cone formula with the Jacobi product.
The combined-index bound and the independent theta and Lambert windows
are sufficient in every characteristic, including at Z = 1. -/
theorem signedCone_eq {M U V b : ℕ} {t : R} (ht : t^(M+1) = 0)
    (hU : M < tri (U+1)) (hb : 0 < b) (hV : b*(U+1)+M+1 ≤ V) (z : Rˣ) :
    signedCone U V t z b = normalized ht z b * ∏ n ∈ range M, (1-t^(n+1))^3 := by
  rw [signedCone_boxes ht hU hb hV, fourBoxes_fine ht hU]

/-- Twice the exponent as a single integral quadratic form. -/
def twicePower (l ν k : ℤ) := l*(l-1) + ν*(ν+1) + 2*ν*k

/-- Both halvings take place over the integers, before mapping into R. -/
theorem all_integer_term (t : R) (z : Rˣ) (b : ℕ) (l ν k : ℤ) :
    term t z b l ν k = (((sgn ν + sgn k) / 2 : ℤ) : R) * zp (-1:Rˣ) (l+ν) *
      t^((twicePower l ν k / 2).toNat) * zp z ((b:ℤ)*l+k) := by
  rw [term_quadratic, ← quadrant_half]
  by_cases h : quadrant ν k = 0
  · simp [h]
  have hd : 2 * (coneDegree l ν k : ℤ) = twicePower l ν k := coneDegree_eq h l
  rw [show (twicePower l ν k / 2).toNat = coneDegree l ν k by omega]

theorem truncate_power {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (z : Rˣ) (b : ℕ) (l ν k : ℤ) :
    (if 0 ≤ twicePower l ν k ∧ twicePower l ν k ≤ 2*(M:ℤ)
      then term t z b l ν k else 0) = term t z b l ν k := by
  split
  · rfl
  · rw [term_quadratic]
    by_cases h : quadrant ν k = 0
    · simp [h]
    have hd : 2 * (coneDegree l ν k : ℤ) = twicePower l ν k := coneDegree_eq h l
    have hv : M+1 ≤ coneDegree l ν k := by omega
    rw [pow_eq_zero_of_le hv ht, mul_zero, zero_mul]

theorem outside_window {M U : ℕ} {t : R} (ht : t^(M+1) = 0)
    (hU : M < tri (U+1)) (z : Rˣ) (b : ℕ) (l ν k : ℤ)
    (h : l ∉ spanIdx U ∨ ν ∉ window U) : term t z b l ν k = 0 := by
  rcases h with h | h
  · simp only [term, fine_vanish ht hU h, mul_zero, zero_mul]
  rw [window, mem_Icc] at h
  by_cases hk : 0 ≤ k
  · by_cases hν : ν < 0
    · exact no_term (Or.inr ⟨hν,hk⟩) _ _ _ _
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, ν = n := ⟨ν.toNat, by omega⟩
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, k = r := ⟨k.toNat, by omega⟩
    rw [term_pos, K, fine_A ht hU (by omega), zero_mul, mul_zero, zero_mul]
  · by_cases hν : 0 ≤ ν
    · exact no_term (Or.inl ⟨hν,by omega⟩) _ _ _ _
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, ν = -n := ⟨(-ν).toNat, by omega⟩
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, k = -r-1 := ⟨(-k-1).toNat, by omega⟩
    rw [term_neg _ _ _ _ (by omega), K, fine_A ht hU (by omega), zero_mul,
      mul_zero, zero_mul, neg_zero]

/-- Off the geometric face the combined Laurent window covers every term
that could survive. On the face cancellation, not this bound, is essential. -/
theorem outside_laurent {M U V b : ℕ} {t : R} (ht : t^(M+1) = 0)
    (hU : M < tri (U+1)) (hV : b*(U+1)+M+1 ≤ V) (z : Rˣ)
    (l ν k : ℤ) (hn : ν ≠ 0) (hw : (b:ℤ)*l+k ∉ window V) :
    term t z b l ν k = 0 := by
  by_cases hl : l ∈ spanIdx U
  · have h : ¬ (-(M:ℤ)-1 ≤ k ∧ k ≤ M) := fun hk => hw (covers hV hl hk)
    rcases lt_or_gt_of_ne hn with hν | hν
    · by_cases hk : 0 ≤ k
      · exact no_term (Or.inr ⟨hν,hk⟩) _ _ _ _
      obtain ⟨n,rfl⟩ : ∃ n : ℕ, ν = -n := ⟨(-ν).toNat, by omega⟩
      obtain ⟨r,rfl⟩ : ∃ r : ℕ, k = -r-1 := ⟨(-k-1).toNat, by omega⟩
      rw [term_neg _ _ _ _ (by omega), K_outside ht (by omega) (Or.inr (by omega)),
        mul_zero, zero_mul, neg_zero]
    · by_cases hk : k < 0
      · exact no_term (Or.inl ⟨hν.le,hk⟩) _ _ _ _
      obtain ⟨n,rfl⟩ : ∃ n : ℕ, ν = n := ⟨ν.toNat, by omega⟩
      obtain ⟨r,rfl⟩ : ∃ r : ℕ, k = r := ⟨k.toNat, by omega⟩
      rw [term_pos, K_outside ht (by omega) (Or.inr (by omega)), mul_zero, zero_mul]
  · exact outside_window ht hU z b l ν k (Or.inl hl)

/-- Truncate by both the full quadratic degree and the combined Laurent
index. This is the finite product form of the signed cone identity. -/
theorem clipped_cone {M U V b : ℕ} {t : R} (ht : t^(M+1) = 0)
    (hU : M < tri (U+1)) (hb : 0 < b) (hV : b*(U+1)+M+1 ≤ V) (z : Rˣ) :
    (∑ l ∈ spanIdx U, ∑ ν ∈ window U, ∑ w ∈ window V
        with 0 ≤ twicePower l ν (w-b*l) ∧ twicePower l ν (w-b*l) ≤ 2*(M:ℤ),
      term t z b l ν (w-b*l)) = normalized ht z b * ∏ n ∈ range M, (1-t^(n+1))^3 := by
  simp only [sum_filter, truncate_power ht]
  exact signedCone_eq ht hU hb hV z

/-- In the case b = 1 the product is precisely the Jacobi scalar.
This version does not divide by the generally noninvertible theta. -/
theorem reciprocal_product {M U V : ℕ} {t : R} (ht : t^(M+1) = 0)
    (hU : M < tri (U+1)) (hV : U+M+2 ≤ V) (z : Rˣ) :
    signedCone U V t z 1 = ∏ n ∈ range M, (1-t^(n+1))^3 := by
  have hn : normalized ht z 1 = 1 :=
    ((normalized_iff ht z 1 1).mpr (one_mul _)).symm
  rw [signedCone_eq ht hU (by decide : 0 < 1) (by omega), hn, one_mul]

#print axioms twice_quadrant
#print axioms quadrant_half
#print axioms coneDegree_eq
#print axioms term_quadratic
#print axioms reflect_properties
#print axioms opposite_sign
#print axioms cancel_pairs
#print axioms residual_iff
#print axioms boundary_window
#print axioms interval_block
#print axioms boundary_fine
#print axioms term_pos
#print axioms term_neg
#print axioms positive_tail
#print axioms negative_tail
#print axioms signedCone_boxes
#print axioms signedCone_eq
#print axioms all_integer_term
#print axioms truncate_power
#print axioms outside_window
#print axioms outside_laurent
#print axioms clipped_cone
#print axioms reciprocal_product

end ECIdentity.Cone
