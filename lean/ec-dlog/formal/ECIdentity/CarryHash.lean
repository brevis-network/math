import ECIdentity.Balanced
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi

/-!
# Separating bounded carries by one linear congruence

The ambient dimension is `k ≤ a` and the radix is `B`. Both digit vectors
lie in the integer ball `4 * normSq x ≤ a * (B-1)^2`. Neither vector has to
be balanced. The auxiliary prime for the linear congruence is independent
of the characteristic of the field of weights.

All results concern finite families. In particular the moment calculation
assumes a support condition and makes no claim about the cost of summing.
-/

namespace ECIdentity.CarryHash

open Finset ECIdentity.Balanced

variable {k a p : ℕ} {B : ℤ}

/-- The denominator-free integer ball. -/
def Ball (a : ℕ) (B : ℤ) (x : Fin k → ℤ) : Prop := 4 * normSq x ≤ (a : ℤ) * (B-1)^2

theorem ball_of_bound {x : Fin k → ℤ} (hB : 1 ≤ B)
    (hx : normSq x ≤ (a : ℤ) * ((B-1)/2)^2) : Ball a B x := by
  have h : (2*((B-1)/2))^2 ≤ (B-1)^2 := pow_le_pow_left₀ (by omega) (by omega) _
  unfold Ball
  nlinarith only [hx, mul_le_mul_of_nonneg_left h (Int.natCast_nonneg a)]

theorem balanced_mem {x : Fin k → ℤ} (hB : 1 ≤ B) (hk : k ≤ a)
    (hx : IsBalanced B x) : Ball a B x :=
  ball_of_bound hB ((normSq_bound hx).trans
    (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hk) (sq_nonneg _)))

/-- Absolute sum over the outgoing carries, including the final zero. -/
def mass (v : Fin k → ℤ) : ℕ := ∑ i, (v i).natAbs

lemma telescope {R : Type*} [AddCommGroup R] (f : Fin (k+1) → R)
    (h0 : f 0 = 0) (hl : f (Fin.last k) = 0) :
    (∑ i : Fin k, (f i.succ - f i.castSucc)) = 0 := by
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [h0, hl, zero_add, add_zero] at h
  rw [sum_sub_distrib, h, sub_self]

/-- Exact discrete energy identity. The endpoint terms telescope. -/
theorem carry_energy {x y : Fin k → ℤ} {t : Fin (k+1) → ℤ}
    (h0 : t 0 = 0) (hl : t (Fin.last k) = 0)
    (hrel : ∀ i : Fin k, y i - x i = B * t i.succ - t i.castSucc) :
    normSq (y-x) = (B-1)^2 * normSq (Fin.tail t) +
      B * ∑ i : Fin k, (t i.succ - t i.castSucc)^2 := by
  have ht := telescope (fun i => t i ^ 2) (by simp [h0]) (by simp [hl])
  calc
    normSq (y-x) = ∑ i : Fin k, ((B-1)^2 * t i.succ ^ 2 +
        B * (t i.succ - t i.castSucc)^2 + (B-1) * (t i.succ^2 - t i.castSucc^2)) := by
      apply sum_congr rfl
      intro i _
      rw [Pi.sub_apply, hrel]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ht,
        mul_zero, add_zero]
      rfl

theorem distance_bound {x y : Fin k → ℤ} (hx : Ball a B x) (hy : Ball a B y) :
    normSq (y-x) ≤ (a : ℤ) * (B-1)^2 := by
  have hd : normSq (y-x) ≤ 2 * normSq x + 2 * normSq y := by
    unfold normSq
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [Pi.sub_apply]
    nlinarith only [sq_nonneg (x i + y i)]
  unfold Ball at hx hy
  omega

theorem mass_le_normSq (v : Fin k → ℤ) : (mass v : ℤ) ≤ normSq v := by
  rw [mass, Nat.cast_sum]
  exact sum_le_sum (fun i _ => Int.natAbs_le_self_sq (v i))

theorem carry_bounds {x y : Fin k → ℤ} {t : Fin (k+1) → ℤ} (hB : 2 ≤ B)
    (hx : Ball a B x) (hy : Ball a B y) (h0 : t 0 = 0) (hl : t (Fin.last k) = 0)
    (hrel : ∀ i : Fin k, y i - x i = B * t i.succ - t i.castSucc) :
    normSq (Fin.tail t) ≤ (a : ℤ) ∧ mass (Fin.tail t) ≤ a := by
  have hd := distance_bound hx hy
  rw [carry_energy h0 hl hrel, mul_comm (a : ℤ)] at hd
  have hn : 0 ≤ B * ∑ i : Fin k, (t i.succ - t i.castSucc)^2 :=
    mul_nonneg (by omega) (sum_nonneg fun _ _ => sq_nonneg _)
  have hq : normSq (Fin.tail t) ≤ (a : ℤ) :=
    le_of_mul_le_mul_left ((le_add_of_nonneg_right hn).trans hd)
      (sq_pos_of_pos (show 0 < B-1 by omega))
  exact ⟨hq, Int.ofNat_le.mp ((mass_le_normSq _).trans hq)⟩

theorem bounded_carries {x y : Fin k → ℤ} (hB : 2 ≤ B)
    (hx : Ball a B x) (hy : Ball a B y) (he : value B x = value B y) :
    ∃ t : Fin (k+1) → ℤ, t 0 = 0 ∧ t (Fin.last k) = 0 ∧
      (∀ i : Fin k, y i - x i = B * t i.succ - t i.castSucc) ∧
      normSq (Fin.tail t) ≤ (a : ℤ) ∧ mass (Fin.tail t) ≤ a := by
  obtain ⟨t, h0, hl, hrel⟩ := carries_of_value_eq he
  exact ⟨t, h0, hl, hrel, carry_bounds hB hx hy h0 hl hrel⟩

/-! ### Counting signed vectors of bounded absolute sum -/

lemma mass_cons (z : ℤ) (v : Fin k → ℤ) :
    mass (Fin.cons z v) = z.natAbs + mass v := by
  unfold mass
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- A finite family containing every allowed carry vector. The choice of
sign at zero may duplicate entries before taking the finite image. -/
def vectors : (k a : ℕ) → Finset (Fin k → ℤ)
  | 0, _ => {fun i => Fin.elim0 i}
  | k+1, a =>
    ((univ : Finset Bool) ×ˢ ((range (a+1)).sigma fun m => vectors k m)).image
      (fun z => Fin.cons (if z.1 then (↑(a-z.2.1) : ℤ) else -(↑(a-z.2.1) : ℤ)) z.2.2)

theorem mem_vectors {v : Fin k → ℤ} : v ∈ vectors k a ↔ mass v ≤ a := by
  induction k generalizing a with
  | zero =>
    have hv : v = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    simp [hv, vectors, mass]
  | succ k ih =>
    rw [vectors, mem_image]
    constructor
    · rintro ⟨⟨b, ⟨m, w⟩⟩, h, rfl⟩
      simp only [mem_product, mem_sigma, mem_range, ih] at h
      rw [mass_cons]
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true, Int.natAbs_neg,
        Int.natAbs_natCast] <;> omega
    · obtain ⟨z, w, rfl⟩ := Fin.exists_cons v
      rw [mass_cons]
      intro h
      have hm (b : Bool) : (b, ⟨a-z.natAbs, w⟩) ∈
          (univ : Finset Bool) ×ˢ ((range (a+1)).sigma fun m => vectors k m) :=
        mem_product.mpr ⟨mem_univ _, mem_sigma.mpr ⟨mem_range.mpr (show a-z.natAbs < a+1 by omega),
          ih.mpr (show mass w ≤ a-z.natAbs by omega)⟩⟩
      have he : a - (a - z.natAbs) = z.natAbs := by omega
      rcases Int.natAbs_eq z with hp | hn
      · refine ⟨_, hm true, ?_⟩
        simp only [if_true, he, ← hp]
      · refine ⟨_, hm false, ?_⟩
        simp only [Bool.false_eq_true, if_false, he, ← hn]

lemma geometric_bound (k a : ℕ) :
    (∑ m ∈ range (a+1), 2^(m + 2*k)) ≤ (2 : ℕ)^(a + 2*k + 1) := by
  induction a with
  | zero =>
    rw [sum_range_succ, sum_range_zero, zero_add, pow_succ]
    omega
  | succ a ih =>
    rw [sum_range_succ, show a + 1 + 2*k = a + 2*k + 1 by omega,
      pow_succ 2 (a + 2*k + 1)]
    omega

theorem card_vectors (k a : ℕ) : (vectors k a).card ≤ 2^(a + 2*k) := by
  induction k generalizing a with
  | zero =>
    rw [vectors, card_singleton]
    exact Nat.one_le_pow _ _ (by omega)
  | succ k ih =>
    rw [vectors]
    apply card_image_le.trans
    rw [card_product, card_univ, Fintype.card_bool, card_sigma]
    calc
      _ ≤ 2 * ∑ m ∈ range (a+1), 2^(m + 2*k) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun m _ => ih m)
      _ ≤ 2 * 2^(a + 2*k + 1) := Nat.mul_le_mul_left _ (geometric_bound k a)
      _ = 2^(a + 2*(k+1)) := by rw [← pow_succ']; congr 1

theorem card_carries (hk : k ≤ a) : ((vectors k a).erase 0).card ≤ 2^(3*a) :=
  card_erase_le.trans ((card_vectors k a).trans (Nat.pow_le_pow_right (by omega) (by omega)))

/-! ### One point avoiding all the carry polynomials -/

/-- For outgoing carries `v i = t (i+1)`, this is the polynomial with
constant term `t 1`. For genuine carries its last coefficient is zero. -/
noncomputable def carryPoly (p : ℕ) (v : Fin k → ℤ) : Polynomial (ZMod p) :=
  ∑ i : Fin k, Polynomial.monomial i.val (v i : ZMod p)

theorem coeff_carryPoly (p : ℕ) (v : Fin k → ℤ) (i : Fin k) :
    (carryPoly p v).coeff i.val = (v i : ZMod p) := by
  rw [carryPoly, Polynomial.finset_sum_coeff, sum_eq_single_of_mem i (mem_univ _),
    Polynomial.coeff_monomial_same]
  intro j _ hn
  exact Polynomial.coeff_monomial_of_ne _ (fun h => hn (Fin.ext h.symm))

theorem degree_carryPoly (p : ℕ) (v : Fin k → ℤ) : (carryPoly p v).natDegree ≤ k :=
  Polynomial.natDegree_sum_le_of_forall_le _ _
    (fun i _ => (Polynomial.natDegree_monomial_le _).trans i.isLt.le)

theorem carryPoly_ne_zero {v : Fin k → ℤ} (hp : a < p) (hm : mass v ≤ a) (hv : v ≠ 0) :
    carryPoly p v ≠ 0 := by
  intro hz
  apply hv
  funext i
  change v i = 0
  have hcoef := coeff_carryPoly p v i
  rw [hz, Polynomial.coeff_zero] at hcoef
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcoef.symm
  have hle : (v i).natAbs ≤ mass v :=
    single_le_sum (f := fun j => (v j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  by_contra hn
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at hd'
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd'
  omega

def Avoids (a : ℕ) (θ : ZMod p) : Prop :=
  ∀ k ≤ a, ∀ v : Fin k → ℤ, mass v ≤ a → v ≠ 0 → (carryPoly p v).eval θ ≠ 0

/-- Lower endpoint of the auxiliary prime interval. -/
def primeFloor (a : ℕ) : ℕ := 2^(4*a) * (a+1)

lemma primeFloor_gt (a : ℕ) : a < primeFloor a :=
  lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_mul_of_pos_left _ (by
    exact pow_pos (by omega : 0 < (2 : ℕ)) (4*a)))

section Roots

variable (p : ℕ) [Fact p.Prime]

noncomputable def badRoots (k a : ℕ) : Finset (ZMod p) :=
  ((vectors k a).erase 0).biUnion fun v => (carryPoly p v).roots.toFinset

theorem card_badRoots (hk : k ≤ a) : (badRoots p k a).card ≤ 2^(3*a) * a := by
  unfold badRoots
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _v ∈ (vectors k a).erase 0, a := by
      apply sum_le_sum
      intro v _
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans ((degree_carryPoly p v).trans hk))
    _ = ((vectors k a).erase 0).card * a := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_carries hk)

/-- Even the union for all lengths up to `a` fits below the prime. -/
theorem card_all_badRoots (a : ℕ) :
    ((range (a+1)).biUnion fun k => badRoots p k a).card < primeFloor a := by
  apply lt_of_le_of_lt card_biUnion_le
  calc
    _ ≤ ∑ _k ∈ range (a+1), 2^(3*a) * a :=
      sum_le_sum fun k hk => card_badRoots p (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = (a+1) * (2^(3*a) * a) := by rw [sum_const, smul_eq_mul, card_range]
    _ < (a+1) * (2^(3*a) * 2^a) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (show a < 2^a from Nat.lt_two_pow_self)
        (pow_pos (by omega) _)) (by omega)
    _ = primeFloor a := by
      rw [← pow_add, show 3*a+a = 4*a by omega, mul_comm, primeFloor]

theorem exists_avoiding (hp : primeFloor a < p) : ∃ θ : ZMod p, Avoids a θ := by
  have hu : ((range (a+1)).biUnion fun k => badRoots p k a).card <
      (univ : Finset (ZMod p)).card := by
    rw [card_univ, ZMod.card]
    exact (card_all_badRoots p a).trans hp
  obtain ⟨θ, _, hn⟩ := exists_mem_notMem_of_card_lt_card hu
  refine ⟨θ, ?_⟩
  intro k hk v hm hv he
  apply hn
  refine mem_biUnion.mpr ⟨k, mem_range.mpr (Nat.lt_succ_of_le hk), ?_⟩
  unfold badRoots
  refine mem_biUnion.mpr ⟨v, mem_erase.mpr ⟨hv, mem_vectors.mpr hm⟩, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots
    (carryPoly_ne_zero ((primeFloor_gt a).trans hp) hm hv)]
  exact he

end Roots

/-- Bertrand's theorem supplies a prime in the asserted interval, and one
choice of evaluation point works simultaneously for all dimensions. -/
theorem exists_prime_point (a : ℕ) :
    ∃ p : ℕ, p.Prime ∧ primeFloor a < p ∧ p ≤ 2 * primeFloor a ∧ ∃ θ : ZMod p, Avoids a θ := by
  obtain ⟨p, hprime, hp, hu⟩ := Nat.exists_prime_lt_and_le_two_mul (primeFloor a)
    (Nat.ne_of_gt ((Nat.zero_le a).trans_lt (primeFloor_gt a)))
  letI : Fact p.Prime := ⟨hprime⟩
  exact ⟨p, hprime, hp, hu, exists_avoiding p hp⟩

/-! ### The separating linear congruence -/

/-- Coefficients chosen so that `B c_j - c_(j+1) = θ^j`. -/
def coeff (B : ℤ) (θ : ZMod p) : ℕ → ZMod p
  | 0 => 0
  | j+1 => B * coeff B θ j - θ^j

def linearHash (B : ℤ) (θ : ZMod p) (x : Fin k → ℤ) : ZMod p :=
  ∑ i, coeff B θ i.val * (x i : ZMod p)

theorem hash_difference (θ : ZMod p) {x y : Fin k → ℤ} {t : Fin (k+1) → ℤ}
    (h0 : t 0 = 0) (hl : t (Fin.last k) = 0)
    (hrel : ∀ i : Fin k, y i - x i = B * t i.succ - t i.castSucc) :
    linearHash B θ y - linearHash B θ x = (carryPoly p (Fin.tail t)).eval θ := by
  let f : Fin (k+1) → ZMod p := fun i => coeff B θ i.val * (t i : ZMod p)
  have ht := telescope f (by simp [f, h0]) (by simp [f, hl])
  calc
    _ = ∑ i : Fin k, ((t i.succ : ZMod p) * θ^i.val + (f i.succ - f i.castSucc)) := by
      rw [linearHash, linearHash, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [← mul_sub, ← Int.cast_sub, hrel, Int.cast_sub, Int.cast_mul]
      simp only [f, Fin.val_succ, Fin.val_castSucc, coeff]
      ring
    _ = _ := by
      rw [sum_add_distrib, ht, add_zero, carryPoly, Polynomial.eval_finset_sum]
      simp only [Polynomial.eval_monomial, Fin.tail]

/-- Equality of both the represented integer and the hash forces equality
of the digit vectors in the ball. -/
theorem separates {θ : ZMod p} (hθ : Avoids a θ) (hB : 2 ≤ B) (hk : k ≤ a)
    {x y : Fin k → ℤ} (hx : Ball a B x) (hy : Ball a B y)
    (he : value B x = value B y) (hh : linearHash B θ x = linearHash B θ y) :
    x = y := by
  obtain ⟨t, h0, hl, hrel, _, hm⟩ := bounded_carries hB hx hy he
  by_contra hne
  obtain ⟨i, _, hi⟩ := carry_start h0 hrel hne
  have hv : Fin.tail t ≠ 0 := fun h => hi (congrFun h i)
  apply hθ k hk (Fin.tail t) hm hv
  rw [← hash_difference θ h0 hl hrel, hh, sub_self]

theorem exists_separating (a : ℕ) :
    ∃ p : ℕ, p.Prime ∧ primeFloor a < p ∧ p ≤ 2 * primeFloor a ∧
      ∃ θ : ZMod p, ∀ B : ℤ, 2 ≤ B → ∀ k ≤ a, ∀ x y : Fin k → ℤ,
        Ball a B x → Ball a B y → value B x = value B y →
        linearHash B θ x = linearHash B θ y → x = y := by
  obtain ⟨p, hp, hl, hu, θ, hθ⟩ := exists_prime_point a
  exact ⟨p, hp, hl, hu, θ, fun _ hB _ hk _ _ => separates hθ hB hk⟩

/-- In dimension one no congruence is needed. -/
theorem one_digit {x y : Fin 1 → ℤ} (he : value B x = value B y) : x = y := by
  rw [value_succ, value_succ] at he
  simp [value] at he
  funext i
  have hi : i = 0 := by omega
  rw [hi, he]

/-! ### A single supported vector and its coordinate moments -/

/-- Exact integral radius of the ball on any one coordinate. -/
def radius (a : ℕ) (B : ℤ) : ℕ := Nat.sqrt (a * (B-1).natAbs^2 / 4)

noncomputable def digitRange (a : ℕ) (B : ℤ) : Finset ℤ :=
  Icc (-(radius a B : ℤ)) (radius a B : ℤ)

theorem card_digitRange (a : ℕ) (B : ℤ) :
    (digitRange a B).card = 2 * radius a B + 1 := by
  rw [digitRange, Int.card_Icc]
  omega

theorem mem_digitRange {z : ℤ} :
    z ∈ digitRange a B ↔ 4 * z^2 ≤ (a : ℤ) * (B-1)^2 := by
  rw [digitRange, mem_Icc, ← abs_le, ← Int.natCast_natAbs, Int.ofNat_le, radius, Nat.le_sqrt',
    Nat.le_div_iff_mul_le (by omega), ← Int.ofNat_le, Int.natCast_mul, Int.natCast_mul,
    Int.natCast_pow, Int.natCast_pow, Int.natAbs_sq, Int.natAbs_sq, Nat.cast_ofNat,
    mul_comm (z^2)]

theorem digit_mem {x : Fin k → ℤ} (hx : Ball a B x) (i : Fin k) :
    x i ∈ digitRange a B := by
  have hs : x i ^ 2 ≤ normSq x :=
    single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  exact mem_digitRange.mpr ((mul_le_mul_of_nonneg_left hs (by omega : (0:ℤ) ≤ 4)).trans hx)

/-- The finite summation domain selected by a hash residue. -/
noncomputable def bucket (a k : ℕ) (B : ℤ) (θ h : ZMod p) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset (fun _ : Fin k => digitRange a B)).filter fun x =>
    4 * normSq x ≤ (a : ℤ) * (B-1)^2 ∧ linearHash B θ x = h

@[simp] theorem mem_bucket {θ h : ZMod p} {x : Fin k → ℤ} :
    x ∈ bucket a k B θ h ↔ Ball a B x ∧ linearHash B θ x = h := by
  rw [bucket, mem_filter, Fintype.mem_piFinset]
  exact and_iff_right_of_imp (fun hx i => digit_mem hx.1 i)

section Moments

variable {F : Type*} [Field F]
variable {s : Finset (Fin k → ℤ)} {w : (Fin k → ℤ) → F} {x : Fin k → ℤ}

/-- The support assertion needed for the coordinate ratios. -/
def Single (s : Finset (Fin k → ℤ)) (w : (Fin k → ℤ) → F) (x : Fin k → ℤ) : Prop :=
  x ∈ s ∧ w x ≠ 0 ∧ ∀ y ∈ s, w y ≠ 0 → y = x

/-- Exactly one vector in the bucket has nonzero weight if every supported
vector represents the same integer and at least one is present. -/
theorem single_in_bucket {θ : ZMod p} (hθ : Avoids a θ) (hB : 2 ≤ B) (hk : k ≤ a)
    (hx : Ball a B x) (hw : w x ≠ 0)
    (honly : ∀ y : Fin k → ℤ, Ball a B y → w y ≠ 0 → value B y = value B x) :
    Single (bucket a k B θ (linearHash B θ x)) w x := by
  refine ⟨mem_bucket.mpr ⟨hx, rfl⟩, hw, ?_⟩
  intro y hy hn
  obtain ⟨hball, he⟩ := mem_bucket.mp hy
  exact separates hθ hB hk hball hx (honly y hball hn) he

theorem Single.weighted (hs : Single s w x) (f : (Fin k → ℤ) → F) :
    (∑ y ∈ s, f y * w y) = f x * w x := by
  apply sum_eq_single_of_mem x hs.1
  intro y hy hne
  have hz : w y = 0 := by
    by_contra hn
    exact hne (hs.2.2 y hy hn)
  rw [hz, mul_zero]

theorem Single.sum (hs : Single s w x) : (∑ y ∈ s, w y) = w x := by
  simpa only [one_mul] using hs.weighted (fun _ => 1)

theorem Single.nonzero (hs : Single s w x) : (∑ y ∈ s, w y) ≠ 0 := by
  rw [hs.sum]
  exact hs.2.1

/-- The numerator and denominator sum over precisely the same domain. -/
def ratio (s : Finset (Fin k → ℤ)) (w : (Fin k → ℤ) → F) (γ : Fˣ) (i : Fin k) : F :=
  (∑ y ∈ s, (↑(γ ^ (y i)) : F) * w y) / ∑ y ∈ s, w y

theorem Single.ratio_eq (hs : Single s w x) (γ : Fˣ) (i : Fin k) :
    ratio s w γ i = (↑(γ ^ (x i)) : F) := by
  unfold ratio
  rw [hs.weighted (fun y => (↑(γ ^ (y i)) : F)), hs.sum, mul_div_cancel_right₀ _ hs.2.1]

/-- A sufficiently large finite field contains a unit with the required
order. Its characteristic need not agree with the auxiliary prime. -/
theorem exists_unit (F : Type*) [Field F] [Finite F]
    (hf : 2 * radius a B + 1 < Nat.card F) :
    ∃ γ : Fˣ, 2 * radius a B < orderOf γ := by
  obtain ⟨γ, he⟩ : ∃ γ : Fˣ, orderOf γ = Nat.card Fˣ := IsCyclic.exists_ofOrder_eq_natCard
  rw [Nat.card_units] at he
  exact ⟨γ, by omega⟩

theorem power_injective {γ : Fˣ} (hγ : 2 * radius a B < orderOf γ) {z z' : ℤ}
    (hz : z ∈ digitRange a B) (hz' : z' ∈ digitRange a B)
    (heq : (↑(γ ^ z) : F) = ↑(γ ^ z')) : z = z' := by
  have hd := orderOf_dvd_sub_iff_zpow_eq_zpow.mpr (Units.ext heq)
  have hm := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at hm
  rw [digitRange, mem_Icc] at hz hz'
  by_contra hne
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hm
  omega

/-- Every coordinate is uniquely specified among the allowed integers
by the ratio of the two moments. -/
theorem Single.recover {γ : Fˣ} (hs : Single s w x) (hx : Ball a B x)
    (hγ : 2 * radius a B < orderOf γ) (i : Fin k) (z : ℤ) :
    (z ∈ digitRange a B ∧ (↑(γ ^ z) : F) = ratio s w γ i) ↔ z = x i := by
  rw [hs.ratio_eq]
  constructor
  · rintro ⟨hz, he⟩
    exact power_injective hγ hz (digit_mem hx i) he
  · rintro rfl
    exact ⟨digit_mem hx i, rfl⟩

theorem Single.unique_digits {γ : Fˣ} (hs : Single s w x) (hx : Ball a B x)
    (hγ : 2 * radius a B < orderOf γ) (i : Fin k) :
    ∃! z ∈ digitRange a B, (↑(γ ^ z) : F) = ratio s w γ i :=
  ⟨x i, (hs.recover hx hγ i _).mpr rfl, fun z hz => (hs.recover hx hγ i z).mp hz⟩

end Moments

/-! ### Correct centers and validation -/

lemma coord_scale {x : Fin k → ℤ} (hB : 2 ≤ B) (hx : Ball a B x) (i : Fin k) :
    2 * |x i| ≤ (a : ℤ) * (B-1) := by
  have hm := mem_digitRange.mp (digit_mem hx i)
  apply (sq_le_sq₀ (mul_nonneg (by omega) (abs_nonneg _))
    (mul_nonneg (Int.natCast_nonneg a) (by omega))).mp
  rw [mul_pow, sq_abs, mul_pow]
  have hu := mul_le_mul_of_nonneg_right (Int.le_self_sq (a : ℤ)) (sq_nonneg (B-1))
  nlinarith only [hm, hu]

theorem projection_bound {x : Fin k → ℤ} (hB : 2 ≤ B) (hx : Ball a B x) :
    2 * |value B x| ≤ (a : ℤ) * (B^k - 1) := by
  have hc := coord_scale hB hx
  clear hx
  induction k with
  | zero => simp [value]
  | succ k ih =>
    have ht : ∀ i, 2 * |Fin.tail x i| ≤ (a : ℤ) * (B-1) := fun i => hc i.succ
    have h := abs_add_le (x 0) (B * value B (Fin.tail x))
    have hb : 0 ≤ B := by omega
    rw [abs_mul, abs_of_nonneg hb] at h
    rw [value_succ, pow_succ]
    nlinarith only [h, hc 0, mul_le_mul_of_nonneg_left (ih ht) hb]

theorem projection_lt {x : Fin k → ℤ} (ha : 1 ≤ a) (hB : 2 ≤ B) (hx : Ball a B x) :
    |value B x| < (a : ℤ) * B^k := by
  have h := projection_bound hB hx
  rw [mul_sub, mul_one] at h
  have := abs_nonneg (value B x)
  omega

variable {r i C : ℤ}

theorem equal_on_ball {x y : Fin k → ℤ} (ha : 1 ≤ a) (hB : 2 ≤ B)
    (hr : 2 * (a : ℤ) * B^k ≤ r) (hx : Ball a B x) (hy : Ball a B y)
    (hd : r ∣ (C + value B x) - (C + value B y)) : value B x = value B y := by
  rw [add_sub_add_left_eq_sub] at hd
  rw [mul_assoc] at hr
  have hh := (abs_sub (value B x) (value B y)).trans_lt
    (add_lt_add (projection_lt ha hB hx) (projection_lt ha hB hy))
  obtain ⟨hl, hu⟩ := abs_lt.mp hh
  rcases lt_trichotomy (value B x) (value B y) with h | h | h
  · have := Int.le_of_dvd (by omega : 0 < -(value B x - value B y)) (dvd_neg.mpr hd)
    omega
  · exact h
  · have := Int.le_of_dvd (by omega : 0 < value B x - value B y) hd
    omega

section Validation

variable {F : Type*} [Field F] {θ h : ZMod p} {γ : Fˣ} {w : ℤ → F}

def atCenter (B C : ℤ) (w : ℤ → F) (x : Fin k → ℤ) : F := w (C + value B x)

/-- Verification includes membership, nonzero support at the claimed
integer, a nonzero denominator, and all digit equations. A nonzero sum
alone is not used to certify a digit vector. -/
structure Checked (a : ℕ) (B C : ℤ) (θ h : ZMod p) (w : ℤ → F) (γ : Fˣ)
    (x : Fin k → ℤ) : Prop where
  mem : x ∈ bucket a k B θ h
  hit : w (C + value B x) ≠ 0
  nonzero : (∑ y ∈ bucket a k B θ h, atCenter B C w y) ≠ 0
  digits : ∀ j : Fin k, (↑(γ ^ x j) : F) =
    ratio (bucket a k B θ h) (atCenter B C w) γ j

theorem Checked.unique {x y : Fin k → ℤ} (hγ : 2 * radius a B < orderOf γ)
    (hx : Checked a B C θ h w γ x) (hy : Checked a B C θ h w γ y) : x = y := by
  funext j
  exact power_injective hγ (digit_mem (mem_bucket.mp hx.mem).1 j)
    (digit_mem (mem_bucket.mp hy.mem).1 j) ((hx.digits j).trans (hy.digits j).symm)

/-- A represented hit in a short projection interval determines a bucket
with exactly one supported vector. Every digit is then characterized by
its moment equation in the finite signed interval. -/
theorem covered_recovery (ha : 1 ≤ a) (hB : 2 ≤ B) (ho : Odd B)
    (hk : k ≤ a) (hr : 2 * (a : ℤ) * B^k ≤ r) (hθ : Avoids a θ)
    (hγ : 2 * radius a B < orderOf γ) (hc : 2 * |i-C| ≤ B^k-1)
    (hi : w i ≠ 0) (hw : ∀ j, w j ≠ 0 → r ∣ j-i) :
    ∃ h : ZMod p, ∃ x : Fin k → ℤ, C + value B x = i ∧
      Single (bucket a k B θ h) (atCenter B C w) x ∧ Checked a B C θ h w γ x ∧
      ∀ j : Fin k, ∀ z : ℤ, (z ∈ digitRange a B ∧ (↑(γ ^ z) : F) =
        ratio (bucket a k B θ h) (atCenter B C w) γ j) ↔ z = x j := by
  obtain ⟨x, hx, hv⟩ := exists_balanced (by omega : 1 ≤ B) ho hc
  have he : C + value B x = i := by omega
  have hb := balanced_mem (by omega : 1 ≤ B) hk hx
  have hn : atCenter B C w x ≠ 0 := by rwa [atCenter, he]
  have hs : Single (bucket a k B θ (linearHash B θ x)) (atCenter B C w) x := by
    apply single_in_bucket hθ hB hk hb hn
    intro y hy hh
    apply equal_on_ball (C := C) ha hB hr hy hb
    rw [he]
    exact hw _ hh
  exact ⟨_, x, he, hs, ⟨hs.1, hn, hs.nonzero, fun j => (hs.ratio_eq γ j).symm⟩,
    hs.recover hb hγ⟩

/-- A validated candidate can be reduced modulo the period, including a
candidate obtained from negative indices. -/
theorem Checked.mod_eq {x : Fin k → ℤ} (hx : Checked a B C θ h w γ x)
    (hi : 0 ≤ i) (hi' : i < r) (hw : ∀ j, w j ≠ 0 → r ∣ j-i) :
    (C + value B x) % r = i := by
  have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (hw _ hx.hit))
  rwa [Int.emod_eq_of_lt hi hi'] at he

/-- The base, dimension and center of a query can all vary. -/
structure Window where
  base : ℤ
  dim : ℕ
  center : ℤ

def results (a : ℕ) (θ : ZMod p) (w : ℤ → F) (Γ : ℤ → Fˣ) (S : Set Window) : Set ℤ :=
  {j | ∃ D ∈ S, ∃ h : ZMod p, ∃ x : Fin D.dim → ℤ,
    Checked a D.base D.center θ h w (Γ D.base) x ∧ D.center + value D.base x = j}

/-- Even if some other centers have multiple supported integers, the
least verified result is the period when one center covers it. -/
theorem least_checked (ha : 1 ≤ a) (hθ : Avoids a θ) (hw : ∀ j, w j ≠ 0 ↔ r ∣ j)
    (Γ : ℤ → Fˣ) (S : Set Window)
    (hpos : ∀ D ∈ S, 2 ≤ D.base ∧ (a : ℤ) * D.base^D.dim ≤ D.center)
    (hcover : ∃ D ∈ S, Odd D.base ∧ D.dim ≤ a ∧ 2 * (a : ℤ) * D.base^D.dim ≤ r ∧
      2 * radius a D.base < orderOf (Γ D.base) ∧ 2 * |r-D.center| ≤ D.base^D.dim-1) :
    IsLeast (results a θ w Γ S) r := by
  obtain ⟨D, hD, ho, hk, hr, hγ, hc⟩ := hcover
  obtain ⟨h, x, he, _, hv, _⟩ := covered_recovery ha (hpos D hD).1 ho hk hr hθ hγ hc
    ((hw r).mpr (dvd_refl _)) (fun j hj => dvd_sub ((hw j).mp hj) (dvd_refl _))
  refine ⟨⟨D, hD, h, x, hv, he⟩, ?_⟩
  rintro j ⟨E, hE, _, y, hy, rfl⟩
  obtain ⟨hB, hC⟩ := hpos E hE
  obtain ⟨hl, _⟩ := abs_lt.mp (projection_lt ha hB (mem_bucket.mp hy.mem).1)
  exact Int.le_of_dvd (by omega) ((hw _).mp hy.hit)

end Validation

/-! ### Covering the possible periods by interlaced scales -/

lemma interval_chain {lo hi : ℕ} (f g : ℕ → ℤ) (hle : lo ≤ hi)
    (hl : f lo ≤ r) (hu : r ≤ g hi)
    (hstep : ∀ n, lo ≤ n → n < hi → f (n+1) ≤ g n) :
    ∃ n, lo ≤ n ∧ n ≤ hi ∧ f n ≤ r ∧ r ≤ g n := by
  induction hi, hle using Nat.le_induction with
  | base => exact ⟨lo, le_rfl, le_rfl, hl, hu⟩
  | succ n hn ih =>
    by_cases h : r ≤ g n
    · obtain ⟨t, ht, ht', hf, hg⟩ := ih h (fun m hm hm' => hstep m hm (by omega))
      exact ⟨t, ht, (by omega), hf, hg⟩
    · have hb := hstep n hn (by omega)
      exact ⟨n+1, by omega, le_rfl, by omega, hu⟩

/-- The radix `(3^j)^g`. The same formula at `j = a` gives the ratio bound. -/
def radix (g j : ℕ) : ℤ := 3^(g*j)

def scale (a g j k : ℕ) : ℤ := 8 * (a : ℤ) * (radix g j)^k

lemma radix_one (g j : ℕ) : 1 ≤ radix g j := one_le_pow₀ (by omega)

lemma radix_two {g j : ℕ} (hg : 1 ≤ g) (hj : 1 ≤ j) : 2 ≤ radix g j := by
  have h := pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ 3) (show 1 ≤ g*j from Nat.mul_pos hg hj)
  rw [pow_one] at h
  exact le_trans (by omega : (2 : ℤ) ≤ 3) h

lemma radix_odd (g j : ℕ) : Odd (radix g j) := (show Odd (3 : ℤ) from ⟨1, rfl⟩).pow

lemma radix_power (g j k : ℕ) : (radix g j)^k = (3 : ℤ)^(g*(j*k)) := by
  rw [radix, ← pow_mul, mul_assoc]

lemma scale_between_lengths {lo hi : ℕ} (hgap : 2*lo ≤ hi) (hk : 1 ≤ k) (a g : ℕ) :
    scale a g lo (k+1) ≤ scale a g hi k := by
  unfold scale
  apply mul_le_mul_of_nonneg_left _ (by omega)
  rw [radix_power, radix_power]
  apply pow_le_pow_right₀ (by omega)
  apply Nat.mul_le_mul_left
  nlinarith only [Nat.mul_le_mul_right k hgap, Nat.mul_le_mul_left lo hk]

lemma scale_next_radix (g j : ℕ) (hk : k ≤ a) :
    scale a g (j+1) k ≤ scale a g j k * radix g a := by
  unfold scale
  rw [mul_assoc (8 * (a : ℤ))]
  apply mul_le_mul_of_nonneg_left _ (by omega)
  rw [radix_power, radix_power, radix, ← pow_add, ← Nat.mul_add, Nat.add_mul, Nat.one_mul]
  exact pow_le_pow_right₀ (by omega) (Nat.mul_le_mul_left _ (Nat.add_le_add_left hk _))

/-- No assumption about sorting the scales is needed. Overlap for adjacent
lengths and the one-step bound at fixed length suffice. -/
theorem grid_cover {lo hi : ℕ} (g : ℕ) (ha : 1 ≤ a) (hgap : 2*lo ≤ hi)
    (hl : scale a g lo 1 ≤ r) (hu : r ≤ scale a g hi a) :
    ∃ j k, lo ≤ j ∧ j ≤ hi ∧ 1 ≤ k ∧ k ≤ a ∧
      scale a g j k ≤ r ∧ r ≤ scale a g j k * radix g a := by
  obtain ⟨k, hk, hk', hb, ht⟩ := interval_chain (scale a g lo) (scale a g hi) ha hl hu
    (fun _ hn _ => scale_between_lengths hgap hn a g)
  have hpos : 0 ≤ scale a g hi k :=
    mul_nonneg (by omega) (pow_nonneg (zero_le_one.trans (radix_one g hi)) k)
  have htop := ht.trans (le_mul_of_one_le_right hpos (radix_one g a))
  obtain ⟨j, hj, hj', hr, hr'⟩ := interval_chain (lo := lo) (hi := hi)
    (fun n => scale a g n k) (fun n => scale a g n k * radix g a) (by omega) hb htop
    (fun n _ _ => scale_next_radix g n hk')
  exact ⟨j, k, hj, hj', hk, hk', hr, hr'⟩

lemma nearest_multiple {t : ℤ} (ht : 1 ≤ t) (ho : Odd t) (i : ℤ) :
    ∃ A : ℤ, 2 * |i-A*t| ≤ t-1 := by
  obtain ⟨b, hb⟩ := ho
  have he := Int.mul_ediv_add_emod (i+b) t
  have hn := Int.emod_nonneg (i+b) (by omega : t ≠ 0)
  have hr := Int.emod_lt_of_pos (i+b) (by omega : 0 < t)
  have ha : |i-t*((i+b)/t)| ≤ b := abs_le.mpr (by omega)
  exact ⟨(i+b)/t, by rw [mul_comm ((i+b)/t)]; omega⟩

theorem grid_center {g j : ℕ} (ha : 1 ≤ a) (hl : scale a g j k ≤ r)
    (hu : r ≤ scale a g j k * radix g a) :
    ∃ A : ℤ, 4 * (a : ℤ) ≤ A ∧ A ≤ 8 * (a : ℤ) * radix g a + 1 ∧
      2 * |r - A * (radix g j)^k| ≤ (radix g j)^k - 1 := by
  have ht : 1 ≤ (radix g j)^k := one_le_pow₀ (radix_one g j)
  obtain ⟨A, hc⟩ := nearest_multiple ht (radix_odd g j).pow r
  have hd := le_abs_self (r - A * (radix g j)^k)
  have hd' := neg_le_abs (r - A * (radix g j)^k)
  have hm := mul_le_mul_of_nonneg_right (by omega : 1 ≤ (a : ℤ)) (by omega : 0 ≤ (radix g j)^k)
  unfold scale at hl hu
  refine ⟨A, ?_, ?_, hc⟩
  · apply le_of_mul_le_mul_right _ (show 0 < (radix g j)^k by omega)
    nlinarith only [hc, hd, hl, ht, hm]
  · apply le_of_mul_le_mul_right _ (show 0 < (radix g j)^k by omega)
    nlinarith only [hc, hd', hu, ht]

theorem residue_center {g j : ℕ} (hi : 0 ≤ i) (hi' : i < r)
    (hu : r ≤ scale a g j k * radix g a) :
    ∃ A : ℤ, 0 ≤ A ∧ A ≤ (r+(radix g j)^k-1)/(radix g j)^k ∧
      A ≤ 8 * (a : ℤ) * radix g a + 1 ∧
      2 * |i - A * (radix g j)^k| ≤ (radix g j)^k - 1 := by
  have ht : 1 ≤ (radix g j)^k := one_le_pow₀ (radix_one g j)
  obtain ⟨A, hc⟩ := nearest_multiple ht (radix_odd g j).pow i
  have hd := le_abs_self (i - A * (radix g j)^k)
  have hd' := neg_le_abs (i - A * (radix g j)^k)
  refine ⟨A, ?_, ?_, ?_, hc⟩
  · by_contra hn
    have h := mul_le_mul_of_nonneg_right (by omega : A ≤ -1) (by omega : 0 ≤ (radix g j)^k)
    rw [neg_one_mul] at h
    omega
  · rw [Int.le_ediv_iff_mul_le (by omega)]
    omega
  · unfold scale at hu
    apply le_of_mul_le_mul_right _ (show 0 < (radix g j)^k by omega)
    nlinarith only [hc, hd', hu, ht, hi']

/-- All initial windows for the first-positive-multiple test. Their
definition uses the scale parameters only. -/
def windows (a g lo hi : ℕ) : Set Window :=
  {D | ∃ j k : ℕ, ∃ A : ℤ, lo ≤ j ∧ j ≤ hi ∧ 1 ≤ k ∧ k ≤ a ∧
    4 * (a : ℤ) ≤ A ∧ A ≤ 8 * (a : ℤ) * radix g a + 1 ∧
    D = ⟨radix g j, k, A * (radix g j)^k⟩}

/-- The combination of the scale cover, the common congruence, and the
single-vector moments. The support rule and the order bound on the field
units are explicit hypotheses. -/
theorem grid_least {F : Type*} [Field F] {θ : ZMod p} {g lo hi : ℕ}
    (ha : 1 ≤ a) (hg : 1 ≤ g) (hlo : 1 ≤ lo) (hgap : 2*lo ≤ hi)
    (hl : scale a g lo 1 ≤ r) (hu : r ≤ scale a g hi a) (hθ : Avoids a θ)
    (w : ℤ → F) (hw : ∀ j, w j ≠ 0 ↔ r ∣ j)
    (Γ : ℤ → Fˣ) (hΓ : ∀ j, lo ≤ j → j ≤ hi →
      2 * radius a (radix g j) < orderOf (Γ (radix g j))) :
    IsLeast (results a θ w Γ (windows a g lo hi)) r := by
  apply least_checked ha hθ hw
  · rintro D ⟨j, k, A, hj, _, _, _, hA, _, rfl⟩
    have hp : 0 ≤ (radix g j)^k := pow_nonneg (zero_le_one.trans (radix_one g j)) _
    exact ⟨radix_two hg (hlo.trans hj),
      mul_le_mul_of_nonneg_right (show (a : ℤ) ≤ A by omega) hp⟩
  · obtain ⟨j, k, hj, hj', hk, hk', hr, hr'⟩ := grid_cover g ha hgap hl hu
    obtain ⟨A, hA, hA', hc⟩ := grid_center ha hr hr'
    have hp : 0 ≤ (radix g j)^k := pow_nonneg (zero_le_one.trans (radix_one g j)) _
    have hr2 : 2 * (a : ℤ) * (radix g j)^k ≤ r :=
      (mul_le_mul_of_nonneg_right (by omega : 2 * (a : ℤ) ≤ 8 * (a : ℤ)) hp).trans hr
    exact ⟨⟨radix g j, k, A * (radix g j)^k⟩,
      ⟨j, k, A, hj, hj', hk, hk', hA, hA', rfl⟩,
      radix_odd g j, hk', hr2, hΓ j hj hj', hc⟩

end ECIdentity.CarryHash

#print axioms ECIdentity.CarryHash.ball_of_bound
#print axioms ECIdentity.CarryHash.balanced_mem
#print axioms ECIdentity.CarryHash.telescope
#print axioms ECIdentity.CarryHash.carry_energy
#print axioms ECIdentity.CarryHash.distance_bound
#print axioms ECIdentity.CarryHash.mass_le_normSq
#print axioms ECIdentity.CarryHash.carry_bounds
#print axioms ECIdentity.CarryHash.bounded_carries
#print axioms ECIdentity.CarryHash.mass_cons
#print axioms ECIdentity.CarryHash.mem_vectors
#print axioms ECIdentity.CarryHash.geometric_bound
#print axioms ECIdentity.CarryHash.card_vectors
#print axioms ECIdentity.CarryHash.card_carries
#print axioms ECIdentity.CarryHash.coeff_carryPoly
#print axioms ECIdentity.CarryHash.degree_carryPoly
#print axioms ECIdentity.CarryHash.carryPoly_ne_zero
#print axioms ECIdentity.CarryHash.primeFloor_gt
#print axioms ECIdentity.CarryHash.card_badRoots
#print axioms ECIdentity.CarryHash.card_all_badRoots
#print axioms ECIdentity.CarryHash.exists_avoiding
#print axioms ECIdentity.CarryHash.exists_prime_point
#print axioms ECIdentity.CarryHash.hash_difference
#print axioms ECIdentity.CarryHash.separates
#print axioms ECIdentity.CarryHash.exists_separating
#print axioms ECIdentity.CarryHash.one_digit
#print axioms ECIdentity.CarryHash.card_digitRange
#print axioms ECIdentity.CarryHash.mem_digitRange
#print axioms ECIdentity.CarryHash.digit_mem
#print axioms ECIdentity.CarryHash.mem_bucket
#print axioms ECIdentity.CarryHash.single_in_bucket
#print axioms ECIdentity.CarryHash.Single.weighted
#print axioms ECIdentity.CarryHash.Single.sum
#print axioms ECIdentity.CarryHash.Single.nonzero
#print axioms ECIdentity.CarryHash.Single.ratio_eq
#print axioms ECIdentity.CarryHash.exists_unit
#print axioms ECIdentity.CarryHash.power_injective
#print axioms ECIdentity.CarryHash.Single.recover
#print axioms ECIdentity.CarryHash.Single.unique_digits
#print axioms ECIdentity.CarryHash.coord_scale
#print axioms ECIdentity.CarryHash.projection_bound
#print axioms ECIdentity.CarryHash.projection_lt
#print axioms ECIdentity.CarryHash.equal_on_ball
#print axioms ECIdentity.CarryHash.Checked.unique
#print axioms ECIdentity.CarryHash.covered_recovery
#print axioms ECIdentity.CarryHash.Checked.mod_eq
#print axioms ECIdentity.CarryHash.least_checked
#print axioms ECIdentity.CarryHash.interval_chain
#print axioms ECIdentity.CarryHash.radix_one
#print axioms ECIdentity.CarryHash.radix_two
#print axioms ECIdentity.CarryHash.radix_odd
#print axioms ECIdentity.CarryHash.radix_power
#print axioms ECIdentity.CarryHash.scale_between_lengths
#print axioms ECIdentity.CarryHash.scale_next_radix
#print axioms ECIdentity.CarryHash.grid_cover
#print axioms ECIdentity.CarryHash.nearest_multiple
#print axioms ECIdentity.CarryHash.grid_center
#print axioms ECIdentity.CarryHash.residue_center
#print axioms ECIdentity.CarryHash.grid_least
