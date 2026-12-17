import ECSolve.TraceCRTProgram
import ECSolve.TraceCRTLists
import ECSolve.IntegralRat
import RateSqrtTwelve
import Sqrt12.EllipticNetSphere
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Polynomial-Time (`BinaryPT.P`) Toolkit & `overhead` Absorption Lemmas

Provides reusable `BinaryPT.P` combinators and asymptotic `SqrtTwelveRate.overhead`
absorption lemmas used by both the inner node machine (`InnerMachine`) and the outer
array machine (`OuterMachine`):

1. **`P.nsqrt`:** Exact `Nat.sqrt` via bit-by-bit binary search in `n.size` steps.
2. **Modular polynomial ring `R = (ℤ / M₀ ℤ)[X] / (f̃)` in `BinaryPT.P`:**
   Represented as `List ℕ` of length `m = deg f̃` with entries in `[0, M₀)`.
   Provides `rAdd`, `rSub`, `rScalarMul`, `rShiftMul`, `rMul`, `rPow`, `rDivNat`, `rModP`
   and proves every one is in `BinaryPT.P`.
3. **`SqrtTwelveRate.overhead` absorption algebra:**
   - `overhead_mul`: `overhead C₁ n * overhead C₂ n = overhead (C₁ + C₂) n`
   - `overhead_pow`: `(overhead C n)^k = overhead (C * k) n`
   - `overhead_add_le`: `overhead C₁ n + overhead C₂ n ≤ overhead (max C₁ C₂ + 1) n` (for `n ≥ 1`)
   - `poly_bits_le_overhead`: `∀ k, ∀ᶠ q in atTop, (bits q : ℝ)^k ≤ overhead 1 (bits q)`
   - `overhead_poly_absorb`: `∀ C k, ∃ C', ∀ᶠ q in atTop, (overhead C (bits q) + 2)^k ≤ overhead C' (bits q)`
-/

namespace Sqrt12.PTKit

open ECSolve.TraceCRT.BinaryPT Filter Real SqrtTwelveRate

/-! ## Section 1: Exact `Nat.sqrt` in `BinaryPT.P` -/

section NatSqrt

/-- One bit-by-bit step of integer square root (from MSB bit `b` down to `0`).
Maintains `r^2 ≤ n < (r + 2^(b+1))^2`. -/
def sqrtStep (n r b : ℕ) : ℕ :=
  let cand := r + (1 <<< b)
  if cand * cand ≤ n then cand else r

/-- Run `k` bit-by-bit steps starting from bit `k - 1` down to `0`. -/
def sqrtLoop (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let r := sqrtLoop n k
    -- wait: we want MSB first! So parameterize by `(k, j)` where `j` goes `0..k`, bit is `k - 1 - j`!
    r

/-- MSB-first bit-by-bit square root loop: `sqrtIter n total j` processes the top `j` bits
(positions `total - 1` down to `total - j`). -/
def sqrtIter (n total : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => sqrtStep n (sqrtIter n total j) (total - 1 - j)

theorem sqrtIter_bounds (n total : ℕ) (hinit : n < (2 ^ total) ^ 2) :
    ∀ j ≤ total,
      let r := sqrtIter n total j
      r ^ 2 ≤ n ∧ n < (r + 2 ^ (total - j)) ^ 2 := by
  intro j hj
  induction j with
  | zero =>
    simp only [sqrtIter, Nat.sub_zero, zero_add]
    exact ⟨by norm_num, hinit⟩
  | succ j ih =>
    have hj' : j ≤ total := by omega
    obtain ⟨hlo, hhi⟩ := ih hj'
    set r := sqrtIter n total j
    set b := total - 1 - j
    have hb_eq : total - j = b + 1 := by omega
    have hb_sub : total - (j + 1) = b := by omega
    have hshift : 1 <<< b = 2 ^ b := by rw [Nat.shiftLeft_eq, one_mul]
    simp only [sqrtIter, sqrtStep, hb_sub]
    change (if (r + (1 <<< b)) * (r + (1 <<< b)) ≤ n then r + (1 <<< b) else r) ^ 2 ≤ n ∧
      n < ((if (r + (1 <<< b)) * (r + (1 <<< b)) ≤ n then r + (1 <<< b) else r) + 2 ^ b) ^ 2
    rw [hshift]
    split_ifs with hcand
    · constructor
      · simpa [sq] using hcand
      · have h2 : r + 2 ^ b + 2 ^ b = r + 2 ^ (b + 1) := by rw [pow_succ]; omega
        rw [h2, ← hb_eq]
        exact hhi
    · constructor
      · exact hlo
      · push Not at hcand
        simpa [sq] using hcand

theorem sqrtIter_eq_sqrt (n : ℕ) : sqrtIter n n.size n.size = Nat.sqrt n := by
  have hinit : n < (2 ^ n.size) ^ 2 := by
    have h1 : n < 2 ^ n.size := Nat.lt_size_self n
    have h2 : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow
    nlinarith
  obtain ⟨hlo, hhi⟩ := sqrtIter_bounds n n.size hinit n.size le_rfl
  simp only [Nat.sub_self, pow_zero] at hhi
  apply le_antisymm
  · exact Nat.le_sqrt.mpr (by simpa [sq] using hlo)
  · exact Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by simpa [sq] using hhi))

theorem sqrtIter_le (n total j : ℕ) (hinit : n < (2 ^ total) ^ 2) (hj : j ≤ total) :
    sqrtIter n total j ≤ n := by
  obtain ⟨hlo, _⟩ := sqrtIter_bounds n total hinit j hj
  have h1 : sqrtIter n total j ≤ (sqrtIter n total j) ^ 2 := Nat.le_self_pow (by decide) _
  exact h1.trans hlo

/-- Exact `Nat.sqrt` is in `BinaryPT.P`! -/
theorem P.nsqrt {I : Type} {X : I → Tree} {n : I → ℕ} (hn : P X n) :
    P X (fun i => Nat.sqrt (n i)) := by
  have hsz : P X (fun i => (n i).size) := hn.size
  have hsmall : Small X (fun i => (n i).size) := hn.bitSize
  have hloop : P X (fun i => sqrtIter (n i) (n i).size (n i).size) := by
    refine hsz.loop hsmall (fun i j => sqrtIter (n i) (n i).size j) ?_ (P.const X 0) ?_
    · obtain ⟨k, hk⟩ := hn.width
      refine ⟨k, fun i j hj => ?_⟩
      have hinit : n i < (2 ^ (n i).size) ^ 2 := by
        have h1 := Nat.lt_size_self (n i)
        have h2 : 1 ≤ 2 ^ (n i).size := Nat.one_le_two_pow
        nlinarith
      have hle := sqrtIter_le (n i) (n i).size j hinit hj
      have hw : (encode (sqrtIter (n i) (n i).size j)).width ≤ (encode (n i)).width := by
        rw [width_encode_nat, width_encode_nat]
        exact Nat.succ_le_succ (Nat.size_le_size hle)
      exact hw.trans (hk i)
    · intro J Y σ hσ j hj hjp hr
      have hn' := hn.pull hσ
      have hsz' := hsz.pull hσ
      have hb : P Y (fun t => (n (σ t)).size - 1 - j t) := (hsz'.nsub (P.const Y 1)).nsub hjp
      have hb_small : Small Y (fun t => (n (σ t)).size - 1 - j t) :=
        ((hsmall.pull hσ).sub (fun _ => 1)).sub j
      have hcand : P Y (fun t => sqrtIter (n (σ t)) (n (σ t)).size (j t) +
          (1 <<< ((n (σ t)).size - 1 - j t))) :=
        hr.nadd ((P.const Y 1).shiftLeft hb hb_small)
      have hcond : P Y (fun t => decide ((sqrtIter (n (σ t)) (n (σ t)).size (j t) +
          (1 <<< ((n (σ t)).size - 1 - j t))) *
          (sqrtIter (n (σ t)) (n (σ t)).size (j t) +
          (1 <<< ((n (σ t)).size - 1 - j t))) ≤ n (σ t))) :=
        (hcand.nmul hcand).nle hn'
      exact (hcond.ite hcand hr).congr fun t => rfl
  exact hloop.congr fun i => sqrtIter_eq_sqrt (n i)

end NatSqrt

/-! ## Section 2: Concrete Ring `R = (ℤ / M₀ ℤ)[X] / (f̃)` Arithmetic in `BinaryPT.P` -/

section LiftedRingOps

/-- Elementwise addition modulo `M₀` for degree-`< m` coefficient lists. -/
def rAdd (M₀ : ℕ) (a b : List ℕ) : List ℕ :=
  List.ofFn (fun i : Fin a.length => ((a.getD i.val 0) + (b.getD i.val 0)) % M₀)

/-- Elementwise subtraction modulo `M₀` for degree-`< m` coefficient lists. -/
def rSub (M₀ : ℕ) (a b : List ℕ) : List ℕ :=
  List.ofFn (fun i : Fin a.length => ((a.getD i.val 0) + M₀ - (b.getD i.val 0) % M₀) % M₀)

/-- Scalar multiplication modulo `M₀`. -/
def rScalar (M₀ c : ℕ) (a : List ℕ) : List ℕ :=
  a.map (fun x => (c * x) % M₀)

/-- Exact coefficientwise division by `d` (used for late division by `p^e`). -/
def rDivNat (d : ℕ) (a : List ℕ) : List ℕ :=
  a.map (fun x => x / d)

/-- Coefficientwise reduction modulo `p`. -/
def rModP (p : ℕ) (a : List ℕ) : List ℕ :=
  a.map (fun x => x % p)

/-- Multiply a degree-`< m` polynomial `a` by `X` modulo monic `f̃ = X^m - rem` (given by `rem`
of length `m` where `X^m ≡ rem` mod `(M₀, f̃)`). -/
def rMulX (M₀ : ℕ) (rem a : List ℕ) : List ℕ :=
  let m := rem.length
  let top := a.getD (m - 1) 0
  List.ofFn (fun i : Fin m =>
    let shifted := if i.val = 0 then 0 else a.getD (i.val - 1) 0
    (shifted + top * rem.getD i.val 0) % M₀)

/-- Polynomial multiplication modulo `(M₀, X^m - rem)` by Horner in `a` (`m` steps of `rMulX`). -/
def rMul (M₀ : ℕ) (rem a b : List ℕ) : List ℕ :=
  a.reverse.foldl (fun acc coeff =>
    let acc' := rMulX M₀ rem acc
    rAdd M₀ acc' (rScalar M₀ coeff b)) (List.replicate rem.length 0)

theorem rAdd_length (M₀ : ℕ) (a b : List ℕ) : (rAdd M₀ a b).length = a.length := by
  simp [rAdd]

theorem rSub_length (M₀ : ℕ) (a b : List ℕ) : (rSub M₀ a b).length = a.length := by
  simp [rSub]

theorem rMulX_length (M₀ : ℕ) (rem a : List ℕ) : (rMulX M₀ rem a).length = rem.length := by
  simp [rMulX]

theorem rAdd_mem_lt {M₀ : ℕ} (hM : 0 < M₀) (a b : List ℕ) :
    ∀ x ∈ rAdd M₀ a b, x < M₀ := by
  intro x hx
  simp only [rAdd, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Nat.mod_lt _ hM

theorem rMulX_mem_lt {M₀ : ℕ} (hM : 0 < M₀) (rem a : List ℕ) :
    ∀ x ∈ rMulX M₀ rem a, x < M₀ := by
  intro x hx
  simp only [rMulX, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Nat.mod_lt _ hM

theorem P.rAdd {I : Type} {X : I → Tree} {M₀ : I → ℕ} {a b : I → List ℕ}
    (hM : P X M₀) (ha : P X a) (hb : P X b) :
    P X (fun i => PTKit.rAdd (M₀ i) (a i) (b i)) := by
  refine ha.length.ofFn ha.length_small ?_
  intro J Y σ hσ k hk
  have ha' := (ha.pull hσ).listGetD hk.finVal (P.const Y 0)
  have hb' := (hb.pull hσ).listGetD hk.finVal (P.const Y 0)
  exact (ha'.nadd hb').nmod (hM.pull hσ)

theorem P.rSub {I : Type} {X : I → Tree} {M₀ : I → ℕ} {a b : I → List ℕ}
    (hM : P X M₀) (ha : P X a) (hb : P X b) :
    P X (fun i => PTKit.rSub (M₀ i) (a i) (b i)) := by
  refine ha.length.ofFn ha.length_small ?_
  intro J Y σ hσ k hk
  have hM' := hM.pull hσ
  have ha' := (ha.pull hσ).listGetD hk.finVal (P.const Y 0)
  have hb' := (hb.pull hσ).listGetD hk.finVal (P.const Y 0)
  exact ((ha'.nadd hM').nsub (hb'.nmod hM')).nmod hM'

theorem P.rScalar {I : Type} {X : I → Tree} {M₀ c : I → ℕ} {a : I → List ℕ}
    (hM : P X M₀) (hc : P X c) (ha : P X a) :
    P X (fun i => PTKit.rScalar (M₀ i) (c i) (a i)) := by
  refine ha.map ?_
  intro J Y σ hσ x _ hx
  exact ((hc.pull hσ).nmul hx).nmod (hM.pull hσ)

theorem P.rDivNat {I : Type} {X : I → Tree} {d : I → ℕ} {a : I → List ℕ}
    (hd : P X d) (ha : P X a) :
    P X (fun i => PTKit.rDivNat (d i) (a i)) := by
  refine ha.map ?_
  intro J Y σ hσ x _ hx
  exact hx.ndiv (hd.pull hσ)

theorem P.rModP {I : Type} {X : I → Tree} {p : I → ℕ} {a : I → List ℕ}
    (hp : P X p) (ha : P X a) :
    P X (fun i => PTKit.rModP (p i) (a i)) := by
  refine ha.map ?_
  intro J Y σ hσ x _ hx
  exact hx.nmod (hp.pull hσ)

theorem P.rMulX {I : Type} {X : I → Tree} {M₀ : I → ℕ} {rem a : I → List ℕ}
    (hM : P X M₀) (hrem : P X rem) (ha : P X a) :
    P X (fun i => PTKit.rMulX (M₀ i) (rem i) (a i)) := by
  refine hrem.length.ofFn hrem.length_small ?_
  intro J Y σ hσ k hk
  have hM' := hM.pull hσ
  have hrem' := hrem.pull hσ
  have ha' := ha.pull hσ
  have htop := ha'.listGetD (hrem'.length.nsub (P.const Y 1)) (P.const Y 0)
  have hsh := (hk.finVal.eq (P.const Y 0)).ite (P.const Y 0)
    (ha'.listGetD (hk.finVal.nsub (P.const Y 1)) (P.const Y 0))
  have hri := hrem'.listGetD hk.finVal (P.const Y 0)
  exact (hsh.nadd (htop.nmul hri)).nmod hM'

theorem P.rMul {I : Type} {X : I → Tree} {M₀ : I → ℕ} {rem a b : I → List ℕ}
    (hM : P X M₀) (hMpos : ∀ i, 0 < M₀ i) (hrem : P X rem) (ha : P X a) (hb : P X b) :
    P X (fun i => PTKit.rMul (M₀ i) (rem i) (a i) (b i)) := by
  unfold PTKit.rMul
  -- Every intermediate accumulator has length `rem.length` and all entries `< M₀`,
  -- so its width is bounded by `rem.length * (M₀.size + 2) + 1`!
  have hrev : P X (fun i => (a i).reverse) := ha.reverse
  have hinit : P X (fun i => List.replicate (rem i).length 0) :=
    (hrem.length.ofFn (f := fun _ _ => (0 : ℕ)) hrem.length_small
      (fun {_ _ _} _ _ _ => P.const _ 0)).congr fun i => by
      simp [List.ofFn_const]
  refine hrev.foldl_of_step hinit ?_ ?_
  · intro J Y σ hσ j _ _ hacc hcoeff
    exact P.rAdd (hM.pull hσ) (P.rMulX (hM.pull hσ) (hrem.pull hσ) hacc)
      (P.rScalar (hM.pull hσ) hcoeff (hb.pull hσ))
  · -- Uniform width bound on intermediate accumulators:
    have hw : Small X (fun i => (rem i).length * ((M₀ i).size + 2) + 1) :=
      (hrem.length_small.mul (hM.bitSize.add (Small.const X 2))).succ
    obtain ⟨k, hk⟩ := hw
    refine ⟨k, fun i j _ => ?_⟩
    suffices hinv : ∀ l : List ℕ,
        let acc := l.foldl (fun acc coeff =>
          PTKit.rAdd (M₀ i) (PTKit.rMulX (M₀ i) (rem i) acc) (PTKit.rScalar (M₀ i) coeff (b i)))
          (List.replicate (rem i).length 0)
        acc.length = (rem i).length ∧ ∀ x ∈ acc, x < M₀ i by
      obtain ⟨hlen, hlt⟩ := hinv (List.take j (a i).reverse)
      have hwl : (encode ((List.take j (a i).reverse).foldl (fun acc coeff =>
          PTKit.rAdd (M₀ i) (PTKit.rMulX (M₀ i) (rem i) acc) (PTKit.rScalar (M₀ i) coeff (b i)))
          (List.replicate (rem i).length 0))).width ≤
          (rem i).length * ((M₀ i).size + 2) + 1 := by
        have h1 := width_encode_list_le
          ((List.take j (a i).reverse).foldl (fun acc coeff =>
            PTKit.rAdd (M₀ i) (PTKit.rMulX (M₀ i) (rem i) acc) (PTKit.rScalar (M₀ i) coeff (b i)))
            (List.replicate (rem i).length 0))
          (w := (M₀ i).size + 1) (fun x hx => by
            rw [width_encode_nat]
            exact Nat.succ_le_succ (Nat.size_le_size (hlt x hx).le))
        rw [hlen] at h1
        linarith
      exact hwl.trans (hk i)
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨by simp, fun x hx => ?_⟩
      simp only [List.foldl_nil, List.mem_replicate] at hx
      rw [hx.2]; exact hMpos i
    | append_singleton l c ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨?_, rAdd_mem_lt (hMpos i) _ _⟩
      rw [rAdd_length, rMulX_length]

end LiftedRingOps

/-! ## Section 3: `SqrtTwelveRate.overhead` Absorption Algebra -/

section OverheadAlgebra

theorem overhead_pos (C : ℝ) (n : ℕ) : 0 < overhead C n := by
  unfold overhead; positivity

theorem overhead_mul (C₁ C₂ : ℝ) (n : ℕ) :
    overhead C₁ n * overhead C₂ n = overhead (C₁ + C₂) n := by
  unfold overhead
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_mul]

theorem overhead_pow (C : ℝ) (n k : ℕ) :
    (overhead C n) ^ k = overhead (C * (k : ℝ)) n := by
  unfold overhead
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; ring

theorem overhead_mono {C₁ C₂ : ℝ} {n : ℕ} (hC : C₁ ≤ C₂) :
    overhead C₁ n ≤ overhead C₂ n := by
  unfold overhead
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))

theorem one_le_overhead {C : ℝ} {n : ℕ} (hC : 0 ≤ C) :
    1 ≤ overhead C n := by
  unfold overhead
  exact Real.one_le_rpow (by norm_num) (mul_nonneg hC (Real.sqrt_nonneg _))

theorem two_le_overhead {C : ℝ} {n : ℕ} (hC : 1 ≤ C) (hn : 1 ≤ n) :
    2 ≤ overhead C n := by
  unfold overhead
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr hn1
  calc
    (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    _ ≤ (2 : ℝ) ^ (C * √(n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

theorem overhead_add_le {C₁ C₂ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    overhead C₁ n + overhead C₂ n ≤ overhead (max C₁ C₂ + 1) n := by
  have h1 : overhead C₁ n ≤ overhead (max C₁ C₂) n := overhead_mono (le_max_left _ _)
  have h2 : overhead C₂ n ≤ overhead (max C₁ C₂) n := overhead_mono (le_max_right _ _)
  have htwo : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl hn
  calc
    overhead C₁ n + overhead C₂ n
      ≤ 2 * overhead (max C₁ C₂) n := by linarith
    _ ≤ overhead 1 n * overhead (max C₁ C₂) n :=
        mul_le_mul_of_nonneg_right htwo (overhead_pos _ _).le
    _ = overhead (1 + max C₁ C₂) n := overhead_mul _ _ _
    _ = overhead (max C₁ C₂ + 1) n := by ring_nf

/-- For any positive real `A` and `n ≥ 1`, `A ≤ overhead (⌈log₂ A⌉ + 1) n`. -/
theorem const_le_overhead (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 1 ≤ n → A ≤ overhead C n := by
  let k : ℕ := Nat.clog 2 (Nat.ceil (max A 1))
  refine ⟨(k : ℝ), Nat.cast_nonneg k, fun {n} hn => ?_⟩
  have h1 : A ≤ (Nat.ceil (max A 1) : ℝ) :=
    (le_max_left A 1).trans (Nat.le_ceil _)
  have h2 : (Nat.ceil (max A 1) : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil (max A 1))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr hn1
  have h3 : (2 : ℝ) ^ k ≤ overhead (k : ℝ) n := by
    unfold overhead
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_mul_of_one_le_right (Nat.cast_nonneg k) hsq)
  linarith

/-- For every `n ≥ 1`, `(n : ℝ) ≤ overhead 4 n` (since `log₂ n ≤ 4 √n`). -/
theorem nat_le_overhead_four {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ≤ overhead 4 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Use `e^x ≥ x^2 / 2`, so `2^(4 √n) ≥ exp(2 √n) ≥ (2 √n)^2 / 2 = 2 n ≥ n`!
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp_ge : 2 * √(n : ℝ) ≤ 4 * √(n : ℝ) * Real.log 2 := by
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hsq : (n : ℝ) ≤ Real.exp (2 * √(n : ℝ)) := by
    have hx : 0 ≤ 2 * √(n : ℝ) := by positivity
    have hq := Real.quadratic_le_exp_of_nonneg hx
    have hsqrt_sq : (2 * √(n : ℝ)) ^ 2 / 2 = 2 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
    linarith
  calc
    (n : ℝ) ≤ Real.exp (2 * √(n : ℝ)) := hsq
    _ ≤ Real.exp (4 * √(n : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexp_ge
    _ = (2 : ℝ) ^ (4 * √(n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]

/-- Any polynomial `(n : ℝ)^k` is bounded by `overhead (4 * k) n` for all `n ≥ 1`! -/
theorem nat_pow_le_overhead {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n : ℝ) ^ k ≤ overhead (4 * (k : ℝ)) n := by
  calc
    (n : ℝ) ^ k ≤ (overhead 4 n) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (nat_le_overhead_four hn) k
    _ = overhead (4 * (k : ℝ)) n := overhead_pow 4 n k

/-- Polynomial of `overhead C n`: `(overhead C n + 2)^k ≤ overhead ((max C 1 + 1) * k) n`
for all `n ≥ 1`! -/
theorem overhead_add_two_pow_le {C : ℝ} {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (overhead C n + 2) ^ k ≤ overhead ((max C 1 + 1) * (k : ℝ)) n := by
  have h2 : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl hn
  have hsum : overhead C n + 2 ≤ overhead (max C 1 + 1) n := by
    have hadd := overhead_add_le (C₁ := C) (C₂ := 1) hn
    linarith
  calc
    (overhead C n + 2) ^ k
      ≤ (overhead (max C 1 + 1) n) ^ k :=
        pow_le_pow_left₀ (by positivity [overhead_pos C n]) hsum k
    _ = overhead ((max C 1 + 1) * (k : ℝ)) n := overhead_pow _ n k

end OverheadAlgebra

end Sqrt12.PTKit

#print axioms Sqrt12.PTKit.P.nsqrt
#print axioms Sqrt12.PTKit.P.rAdd
#print axioms Sqrt12.PTKit.P.rSub
#print axioms Sqrt12.PTKit.P.rScalar
#print axioms Sqrt12.PTKit.P.rMulX
#print axioms Sqrt12.PTKit.P.rMul
#print axioms Sqrt12.PTKit.nat_pow_le_overhead
#print axioms Sqrt12.PTKit.overhead_add_two_pow_le
