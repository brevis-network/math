import BinaryHecke.Cocycle
import BinaryHecke.Residues

/-!
# Extraction by Kummer theory and Weil reciprocity

This is an independent route to the table in `Residues`. It works with
the individual geometric points of the two orbits over the splitting
field. No ray class character is needed. The scalar ring need not be
reduced. In the application its characteristic is a prime power.

* `Roots` records a Kummer radical and the local action on that radical
  and two of its translates. The old representation and its derivative
  are the ones used in `Cocycle`.
* `Specializations` records the arithmetic Frobenius and specialization
  data at points on the twist.
* `Weil` records the equality of two products supplied by Weil reciprocity
  and the Frobenius orbit of the test function values.

These are hypotheses on geometric data. The construction of the cover,
existence of a Kummer radical, local valuation theory, approximation and
Weil reciprocity for curves lie outside the scope of this file.
-/

namespace BinaryHecke.Reciprocity

open Cocycle

variable {G B V E K I R : Type*}
  [Group G] [Group B] [CommGroup V] [MulDistribMulAction G V]
  [AddCommGroup E] [CommGroup K] [CommRing R]

/-- Pull back the degree-one trace derivative along the covering isogeny
before applying this operation. Repeated zeros count with multiplicity. -/
def paired (d : E → R) (U : E) : R := d U + d (-U) - 2*d 0

/-- Compatibility with the Lang map on the anti-rational points. -/
theorem paired_lang (δ : E → R) (U : E) :
    paired (fun x => δ (-(2 • x))) U = Residues.difference δ U := by
  simp [paired, Residues.difference]

/-- The upper entry is additive on powers of an element acting trivially. -/
theorem upper_pow {ρ : G →* (M R)ˣ} {D : G → M R} (hD : Deriv ρ D)
    (g : G) (hg : ρ g = 1) (m : ℕ) :
    upper ρ D (g^m) = (m:R) * upper ρ D g := by
  induction m with
  | zero =>
    have h := hD.upper_add 1 1 (map_one ρ)
    rw [one_mul] at h
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  | succ m ih =>
    rw [pow_succ', hD.upper_add _ _ hg, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- Degree extension from the quadratic constants to degree `2*m`. -/
theorem upper_frob {ρ : G →* (M R)ˣ} {D : G → M R} (hD : Deriv ρ D)
    (g : G) (hg : (ρ g).val = swap R) (m : ℕ) :
    upper ρ D (g^(2*m)) = (m:R) * dtrace D g := by
  have h2 : ρ (g^2) = 1 := by
    apply Units.ext
    rw [sq, map_mul, Units.val_mul, hg, swap_sq, Units.val_one]
  rw [pow_mul, upper_pow hD _ h2, hD.upper_sq g hg]

section Local

/-- Let `π` cut out the function field of the cover with all constants
extended to the splitting field. The radical `w` lies in the multiplicative
group `V` of a separable closure. The map `ζ` denotes exponentiation by
a primitive root. On the generic point, `h` adds the generator Q and `s`
acts only on the constants, by the square of arithmetic Frobenius.

The points indexed by `j` are P+jQ and -P+jQ. At each point a tame generator
is normalized using `ζ`. The integers `p` and `n` are the orders of the
Kummer function there. The order of its translate under `h` has index j+1.
On the negative orbit, the order of its transform under `s` has index
j+2, since the inverse of the squared Frobenius adds 2Q there. -/
structure Roots (π : G →* B) (ρ : G →* (M R)ˣ) (D : G → M R) (q : ℕ)
    (V : Type*) [CommGroup V] [MulDistribMulAction G V] where
  trivial : ∀ g, π g = 1 → ρ g = 1
  u : Rˣ
  square : u.val ^ 2 = (q:R)
  h : G
  s : G
  translation : (ρ h).val = diag u
  constants : ρ s = 1
  ζ : R → V
  inj : Function.Injective ζ
  fixed : ∀ x, h • ζ x = ζ x
  twist : ∀ x, s • ζ x = ζ ((q:R)^2 * x)
  w : V
  radical : ∀ g, π g = 1 → g • w = ζ (upper ρ D g) * w
  zp : ℕ → G
  zn : ℕ → G
  kp : ∀ j, π (zp j) = 1
  kn : ∀ j, π (zn j) = 1
  p : ℕ → ℤ
  n : ℕ → ℤ
  pos : ∀ j, zp j • w = ζ (p j) * w
  neg : ∀ j, zn j • w = ζ (n j) * w
  pos_h : ∀ j, zp j • h • w = ζ (p (j+1)) * (h • w)
  neg_h : ∀ j, zn j • h • w = ζ (n (j+1)) * (h • w)
  neg_s : ∀ j, zn j • s • w = ζ (n (j+2)) * (s • w)

namespace Roots

variable {π : G →* B} {ρ : G →* (M R)ˣ} {D : G → M R} {q : ℕ}
  (T : Roots π ρ D q V)

include T in
theorem prime_to_q : IsUnit (q:R) := T.square ▸ (T.u.isUnit.pow 2)

theorem pos_upper (j : ℕ) : (T.p j : R) = upper ρ D (T.zp j) := by
  apply T.inj
  apply mul_right_cancel (b := T.w)
  rw [← T.pos, T.radical _ (T.kp j)]

theorem neg_upper (j : ℕ) : (T.n j : R) = upper ρ D (T.zn j) := by
  apply T.inj
  apply mul_right_cancel (b := T.w)
  rw [← T.neg, T.radical _ (T.kn j)]

private theorem transformed (a z : G) (hz : π z = 1) :
    z • a • T.w = (a • T.ζ (upper ρ D (a⁻¹*z*a))) * (a • T.w) := by
  have hc : π (a⁻¹*z*a) = 1 := by
    rw [map_mul, map_mul, hz, mul_one, map_inv, inv_mul_cancel]
  rw [← smul_mul', ← T.radical _ hc, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel, one_mul]

private theorem translation_step (hD : Deriv ρ D) (z : G) (hz : π z = 1)
    (x : R) (hx : z • T.h • T.w = T.ζ x * (T.h • T.w)) :
    (q:R)*x = upper ρ D z := by
  rw [T.transformed _ z hz, T.fixed] at hx
  have he := T.inj (mul_right_cancel hx)
  have hc : ρ (T.h⁻¹*z*T.h) = 1 := by
    rw [map_mul, map_mul, T.trivial z hz, mul_one, map_inv, inv_mul_cancel]
  have ht := hD.upper_conj T.h _ T.translation hc
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right,
    he, T.square] at ht
  exact ht.symm

theorem pos_step (hD : Deriv ρ D) (j : ℕ) :
    (q:R) * (T.p (j+1) : R) = (T.p j : R) := by
  rw [T.pos_upper j]
  exact T.translation_step hD _ (T.kp j) _ (T.pos_h j)

theorem neg_step (hD : Deriv ρ D) (j : ℕ) :
    (q:R) * (T.n (j+1) : R) = (T.n j : R) := by
  rw [T.neg_upper j]
  exact T.translation_step hD _ (T.kn j) _ (T.neg_h j)

theorem neg_twist (hD : Deriv ρ D) (j : ℕ) :
    (T.n (j+2) : R) = (q:R)^2 * (T.n j : R) := by
  have he := T.neg_s j
  rw [T.transformed _ _ (T.kn j), T.twist] at he
  have hc := T.inj (mul_right_cancel he)
  have hi : ρ T.s⁻¹ = 1 := by rw [map_inv, T.constants, inv_one]
  rw [← hc, T.neg_upper j]
  have ht := hD.coc_conj T.s⁻¹ _ (T.trivial _ (T.kn j))
  rw [inv_inv, act_trivial ρ hi] at ht
  rw [upper, ht, upper]

/-- The two actions together force the entire negative orbit to vanish
even at higher prime powers. -/
theorem neg_zero (hD : Deriv ρ D) (hq : IsUnit ((q:R)^4-1)) (j : ℕ) :
    (T.n j : R) = 0 := by
  apply hq.mul_left_cancel
  rw [mul_zero, sub_mul, one_mul, sub_eq_zero]
  calc
    _ = (q:R)^2 * ((q:R)^2 * (T.n j : R)) := by ring
    _ = (T.n j : R) := by
      rw [← T.neg_twist hD j, sq, mul_assoc, T.neg_step hD (j+1), T.neg_step hD j]

/-- Positive coefficients are the inversely weighted Frobenius orbit. -/
theorem pos_shape (hD : Deriv ρ D) (j : ℕ) :
    (q:R)^j * (T.p j : R) = upper ρ D (T.zp 0) := by
  induction j with
  | zero => rw [pow_zero, one_mul, T.pos_upper]
  | succ j ih => rw [pow_succ, mul_assoc, T.pos_step hD j, ih]

end Roots
end Local

section Logarithms

variable {L : K → R}

private theorem log_one (hL : ∀ x y, L (x*y) = L x + L y) : L 1 = 0 := by
  simpa using Residues.log_pow hL 1 0

private theorem log_inv (hL : ∀ x y, L (x*y) = L x + L y) (x : K) :
    L x⁻¹ = -L x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hL, inv_mul_cancel, log_one hL]

theorem log_zpow (hL : ∀ x y, L (x*y) = L x + L y) (x : K) (z : ℤ) :
    L (x^z) = (z:R) * L x := by
  cases z with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
      using Residues.log_pow hL x n
  | negSucc n =>
    rw [zpow_negSucc, log_inv hL, Residues.log_pow hL, Int.cast_negSucc, neg_mul]

private theorem log_range (hL : ∀ x y, L (x*y) = L x + L y) (f : ℕ → K)
    (c : R) (hc : ∀ j, L (f j) = c) (n : ℕ) :
    L (∏ j ∈ Finset.range n, f j) = (n:R)*c := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.prod_empty, log_one hL, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [Finset.prod_range_succ, hL, ih, hc, Nat.cast_succ, add_mul, one_mul]

/-- Two surjective logarithms on a finite cyclic group differ by a unit
even when the target ring has zero divisors. -/
theorem change_log [Finite K] [IsCyclic K] {L₀ : K → R}
    (h₀ : ∀ x y, L₀ (x*y) = L₀ x + L₀ y) (s₀ : Function.Surjective L₀)
    (hL : ∀ x y, L (x*y) = L x + L y) (sL : Function.Surjective L) :
    ∃ a : R, IsUnit a ∧ ∀ x, L₀ x = a * L x := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_monoid_generator (α := K)
  obtain ⟨x,hx⟩ := sL 1
  obtain ⟨i,hi⟩ := hz x
  rw [← hi, Residues.log_pow hL] at hx
  have he (y : K) : L₀ y = ((i:R) * L₀ z) * L y := by
    obtain ⟨j,hj⟩ := hz y
    rw [← hj, Residues.log_pow h₀, Residues.log_pow hL]
    calc
      _ = ((j:R)*L₀ z) * ((i:R)*L z) := by rw [hx, mul_one]
      _ = _ := by ring
  obtain ⟨y,hy⟩ := s₀ 1
  exact ⟨_, IsUnit.of_mul_eq_one (L y) ((he y).symm.trans hy), he⟩

end Logarithms

section Evaluation

variable {π : G →* B} {ρ : G →* (M R)ˣ} {D : G → M R} {q m : ℕ}

/-- Specialize a Kummer root at the points U. In the application
`r` is the local prime power, `k` is the complementary factor of
`q^(2*m)-1`, and `embed` includes the multiplicative group of the
splitting field into the separable closure. A specialization is only
used on the radical and its root-of-unity multiples. An arbitrary
extension supplies its values away from those local units.

The map `frob` chooses an arithmetic Frobenius at the image of U using
the lift U itself. The function `d` is the normalized degree-one trace
derivative pulled back to U. Neither injectivity of this pullback nor a
specific formula for the covering isogeny is assumed. -/
structure Specializations (T : Roots π ρ D q V) (m : ℕ) (d : E → R)
    (K : Type*) [CommGroup K] where
  r : ℕ
  k : ℕ
  char : (r:R) = 0
  size : q^(2*m) = r*k + 1
  embed : K →* V
  log : K → R
  log_mul : ∀ x y, log (x*y) = log x + log y
  onto : Function.Surjective log
  power : ∀ x, T.ζ (log x) = (embed x)^k
  frob : E → G
  exchange : ∀ U, (ρ (frob U)).val = swap R
  degree : ∀ U, π ((frob U)^(2*m)) = 1
  trace : ∀ U, d U = dtrace D (frob U)
  a : E → K
  ev : E → V → V
  root : ∀ U, (ev U T.w)^r = embed (a U)
  roots_of_unity : ∀ U x, ev U (T.ζ x * T.w) = T.ζ x * ev U T.w
  arithmetic : ∀ U, ev U (((frob U)^(2*m)) • T.w) = (ev U T.w)^(q^(2*m))

namespace Specializations

variable {T : Roots π ρ D q V} {d : E → R} (S : Specializations T m d K)

omit [AddCommGroup E] in
/-- A residue-field Frobenius acts by the residue-field cardinality
power. Cancelling the nonzero value of the radical recovers a logarithm. -/
theorem log_eval (U : E) :
    S.log (S.a U) = upper ρ D ((S.frob U)^(2*m)) := by
  have h := S.arithmetic U
  rw [T.radical _ (S.degree U), S.roots_of_unity, S.size, pow_succ,
    pow_mul (S.ev U T.w), S.root, ← S.power] at h
  exact T.inj (mul_right_cancel h.symm)

omit [AddCommGroup E] in
theorem log_trace (hD : Deriv ρ D) (U : E) :
    S.log (S.a U) = (m:R) * d U := by
  rw [S.log_eval, upper_frob hD _ (S.exchange U), S.trace]

theorem log_pair (hD : Deriv ρ D) (U : E) :
    S.log (S.a U * S.a (-U) / S.a 0 ^ 2) = (m:R) * paired d U := by
  rw [div_eq_mul_inv, S.log_mul, S.log_mul, log_inv S.log_mul, Residues.log_pow S.log_mul,
    S.log_trace hD, S.log_trace hD, S.log_trace hD, Nat.cast_two, paired]
  ring

end Specializations
end Evaluation

section Products

variable {π : G →* B} {ρ : G →* (M R)ˣ} {D : G → M R} {q m : ℕ}
  {T : Roots π ρ D q V} {d : E → R} {S : Specializations T m d K}
  {U : I → E} {f : I → K}

/-- At index i, `f i` is the value of the test function at P. Positive
values lie in its Frobenius orbit. No restriction is imposed on the
negative values. Weil reciprocity for the test divisor
[U]+[-U]-2[O] supplies the product equality after moving the Kummer
function away from its support. Orders outside the two orbits are
multiples of `r`, so their norms contribute an `r`-th power. -/
structure Weil (S : Specializations T m d K) (U : I → E) (f : I → K) where
  pos : I → ℕ → K
  neg : I → ℕ → K
  start : ∀ i, pos i 0 = f i
  orbit : ∀ i j, pos i (j+1) = (pos i j)^q
  rest : I → K
  equality : ∀ i,
    S.a (U i) * S.a (-(U i)) / S.a 0 ^ 2 =
      (∏ j ∈ Finset.range (2*m), (pos i j)^(T.p j) * (neg i j)^(T.n j)) * (rest i)^S.r

namespace Weil

variable (W : Weil S U f)

theorem pos_value (i : I) (j : ℕ) : W.pos i j = (f i)^(q^j) := by
  induction j with
  | zero => rw [pow_zero, pow_one, W.start]
  | succ j ih => rw [W.orbit, ih, pow_succ, pow_mul]

theorem log_factor (hD : Deriv ρ D) (hq : IsUnit ((q:R)^4 - 1)) (i : I) (j : ℕ) :
    S.log ((W.pos i j)^(T.p j) * (W.neg i j)^(T.n j)) =
      upper ρ D (T.zp 0) * S.log (f i) := by
  rw [S.log_mul, log_zpow S.log_mul, log_zpow S.log_mul, T.neg_zero hD hq,
    zero_mul, add_zero, W.pos_value, Residues.log_pow S.log_mul, Nat.cast_pow,
    ← mul_assoc, mul_comm (T.p j : R), T.pos_shape hD]

include W in
/-- Equating both products yields a scalar shared by every input.
The factor 2 comes from the constant extension degree. -/
theorem formula (hD : Deriv ρ D) (hq : IsUnit ((q:R)^4 - 1))
    (hm : IsUnit (m:R)) (i : I) :
    paired d (U i) = 2 * upper ρ D (T.zp 0) * S.log (f i) := by
  apply hm.mul_left_cancel
  rw [← S.log_pair hD, W.equality, S.log_mul, Residues.log_pow S.log_mul, S.char,
    zero_mul, add_zero, log_range S.log_mul _ _ (W.log_factor hD hq i),
    Nat.cast_mul, Nat.cast_two]
  ring

include W in
/-- The inertia value only needs to be nonzero in the residue field of
a local coefficient ring, which is precisely the unit test below. -/
theorem anti_table [Finite K] [IsCyclic K] (hD : Deriv ρ D)
    (hq : IsUnit ((q:R)^4 - 1)) (hm : IsUnit (m:R))
    (h2 : IsUnit (2:R)) (hz : IsUnit (upper ρ D (T.zp 0)))
    (L : K → R) (hL : ∀ x y, L (x*y) = L x + L y) (onto : Function.Surjective L) :
    ∃ v : R, IsUnit v ∧ ∀ i, paired d (U i) = v * L (f i) := by
  obtain ⟨a,ha,he⟩ := change_log S.log_mul S.onto hL onto
  refine ⟨_, (h2.mul hz).mul ha, fun i => ?_⟩
  rw [W.formula hD hq hm, he, mul_assoc (2 * upper ρ D (T.zp 0))]

end Weil
end Products

section Composite

open CRT

/-- The same global unit works for all inputs. The Galois data and
Kummer functions occur only in the hypotheses, one copy at each prime
power. This theorem does not require producing them algorithmically. -/
theorem composite_anti_table {N q m : ℕ} [NeZero N] [Finite K] [IsCyclic K]
    (hq : 1 < q) (hm : 0 < m) (hmq : m ≤ q^4)
    (large : ∀ p : N.primeFactors, q^4 < (p:ℕ))
    (π : G →* B) (U : I → E) (d : E → ZMod N) (f : I → K)
    (ρ : ∀ p : N.primeFactors, G →* (M (ZMod (modN p)))ˣ)
    (D : ∀ p : N.primeFactors, G → M (ZMod (modN p)))
    (der : ∀ p, Deriv (ρ p) (D p))
    (T : ∀ p, Roots π (ρ p) (D p) q V)
    (S : ∀ p, Specializations (T p) m ((red p) ∘ d) K)
    (W : ∀ p, Weil (S p) U f)
    (hz : ∀ p, residue p (upper (ρ p) (D p) ((T p).zp 0)) ≠ 0)
    (L : K → ZMod N) (hL : ∀ x y, L (x*y) = L x + L y) (onto : Function.Surjective L) :
    ∃ v : ZMod N, IsUnit v ∧ ∀ i, paired d (U i) = v * L (f i) := by
  apply glue_proportional (fun i => paired d (U i)) (fun i => L (f i))
  intro p
  have small (a : ℕ) (ha : 0 < a) (haq : a ≤ q^4) : IsUnit (a : ZMod (modN p)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (prime p) (exp_pos p)).mpr
      (Nat.not_dvd_of_pos_of_lt ha (lt_of_le_of_lt haq (large p)))
  have hbig : 2^4 ≤ q^4 := Nat.pow_le_pow_left hq 4
  have h4 := small (q^4 - 1) (by omega) (by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one] at h4
  have h2 := small 2 (by decide) (by omega)
  rw [Nat.cast_two] at h2
  obtain ⟨v,hv,he⟩ := (W p).anti_table (der p) h4 (small m hm hmq) h2
    ((unit_iff p _).mpr (hz p)) ((red p) ∘ L)
    (fun x y => by simp only [Function.comp_apply, hL, map_add])
    ((red_surjective p).comp onto)
  refine ⟨v, (unit_iff p _).mp hv, fun i => ?_⟩
  simpa only [paired, Function.comp_apply, map_sub, map_add, map_mul, map_ofNat] using he i

/-- Passing back to unnormalized degree-one Hecke operators multiplies
the common factor by a unit, typically the chosen square root of q. -/
theorem rescale {d d' : E → R} {U : I → E} {x : I → R}
    {c : R} (hc : IsUnit c) (hd : ∀ t, d' t = c * d t)
    (h : ∃ v : R, IsUnit v ∧ ∀ i, paired d (U i) = v * x i) :
    ∃ v : R, IsUnit v ∧ ∀ i, paired d' (U i) = v * x i := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨_, hc.mul hv, fun i => ?_⟩
  rw [mul_assoc, ← he, paired, paired, hd, hd, hd]
  ring

end Composite

end BinaryHecke.Reciprocity
