import DLog.Polyspace.FacePaths
import DLog.Polyspace.FaceMoments

/-!
# Modular evaluation of the face recurrence

The calculation uses pairs of residues with the rule i² = -1. Only odd
integer denominators are inverted. The modulus is a power of two and the
coefficient ring may contain zero divisors.

We first scale every local entry by the same power of two. The middle-face
algorithm then works entirely over the finite ring. At the root we add the
requested rows *before* clearing the denominator. This matters when only
the final sum has a known size bound.

The principal theorem `computeTaylor_eq` identifies the result of the
executable `computeTaylor` with the complex Lebesgue integral. It selects
linear-system witnesses by deterministic elimination and tabulates the
modular matrices. The underlying ternary scan and binary recursion have
the operation and stack bounds `scan_cost` and `tableRun_cost`. The bound
`compute_bits_le` controls the modulus length given bounds on the
individual input and transition entries. `Stored.entries` counts the
entries of each materialized matrix. The counters refer to the abstract
tree, independent of compiler allocation and garbage collection.
-/

namespace ModularIntegral

open Finset

section OddDenominators

/-- Rationals whose reduced denominator is odd. -/
def oddRing : Subring ℚ where
  carrier := {q | Odd q.den}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' {q} h := by simpa only [Set.mem_ofPred_eq, Rat.neg_den] using h
  add_mem' {x y} hx hy :=
    Odd.of_dvd_nat (Odd.mul hx hy) (Rat.add_den_dvd x y)
  mul_mem' {x y} hx hy :=
    Odd.of_dvd_nat (Odd.mul hx hy) (Rat.mul_den_dvd x y)

theorem odd_unit (K : ℕ) (x : oddRing) : IsUnit ((x : ℚ).den : ZMod (2^K)) :=
  (ZMod.isUnit_iff_coprime _ _).2 <| (Odd.coprime_two_right x.property).pow_right K

/-- The value of a fraction is computed using only an odd inverse. -/
def residue (K : ℕ) (x : oddRing) : ZMod (2^K) :=
  ((x : ℚ).num : ZMod (2^K)) * ((x : ℚ).den : ZMod (2^K))⁻¹

theorem residue_mul_den (K : ℕ) (x : oddRing) :
    residue K x * (x : ℚ).den = (x : ℚ).num := by
  rw [residue, mul_assoc, mul_comm _ ((x : ℚ).den : ZMod (2^K)),
    ZMod.mul_inv_of_unit _ (odd_unit K x), mul_one]

theorem residue_add (K : ℕ) (x y : oddRing) :
    residue K (x+y) = residue K x + residue K y := by
  apply (odd_unit K (x+y)).mul_right_cancel
  rw [residue_mul_den]
  apply (odd_unit K y).mul_right_cancel
  apply (odd_unit K x).mul_right_cancel
  have h := congrArg (fun z : ℤ => (z : ZMod (2^K))) (Rat.add_num_den' x y)
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add] at h
  rw [Subring.coe_add, mul_right_comm, h]
  rw [← residue_mul_den K x, ← residue_mul_den K y]
  ring

theorem residue_mul (K : ℕ) (x y : oddRing) :
    residue K (x*y) = residue K x * residue K y := by
  apply (odd_unit K (x*y)).mul_right_cancel
  rw [residue_mul_den]
  apply (odd_unit K y).mul_right_cancel
  apply (odd_unit K x).mul_right_cancel
  have h := congrArg (fun z : ℤ => (z : ZMod (2^K))) (Rat.mul_num_den' x y)
  simp only [Int.cast_mul, Int.cast_natCast] at h
  rw [Subring.coe_mul, mul_right_comm, h]
  rw [← residue_mul_den K x, ← residue_mul_den K y]
  ring

/-- Reduction modulo a power of two on the odd-denominator subring. -/
def modOdd (K : ℕ) : oddRing →+* ZMod (2^K) where
  toFun := residue K
  map_zero' := by simp [residue]
  map_one' := by simp [residue]
  map_add' := residue_add K
  map_mul' := residue_mul K

/-- Scaling a rational clears the two-part of its denominator. -/
theorem scaled_odd (x : ℚ) {h : ℕ} (hx : x.den.factorization 2 ≤ h) :
    Odd ((2:ℚ)^h * x).den := by
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd x.den_ne_zero
  have hk : k ≤ h := le_trans ((Nat.prime_two.pow_dvd_iff_le_factorization
    x.den_ne_zero).1 ⟨m, hkm⟩) hx
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have he : (2:ℚ)^h * x = Rat.divInt (2^(h-k) * x.num) m := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hm0)]
    push_cast
    rw [← Rat.mul_den_eq_num x, hkm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add]
    ring
  rw [he]
  exact hm.of_dvd_nat <| Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

/-- A binary length bound always suffices for the local scan. -/
theorem valuation_le (x : ℚ) : x.den.factorization 2 ≤ Nat.clog 2 x.den :=
  Nat.factorization_le_of_le_pow (Nat.le_pow_clog (by decide : 1 < 2) _)

end OddDenominators

section Pairs

/-- Pairs with the multiplication law of Gaussian integers, including
when the coefficient ring is not a field. -/
abbrev Pair (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) 0

abbrev Exact := Pair ℚ
abbrev Local := Pair oddRing
abbrev Mod (K : ℕ) := Pair (ZMod (2^K))
abbrev Whole := Pair ℤ

instance irreducible : Fact (∀ x : ℚ, x ^ 2 ≠ -1 + 0 * x) :=
  ⟨by intro x h; nlinarith [sq_nonneg x]⟩

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Apply a homomorphism to both components. -/
def onPair (f : R →+* S) : Pair R →+* Pair S where
  toFun z := ⟨f z.re, f z.im⟩
  map_zero' := by ext <;> simp
  map_one' := QuadraticAlgebra.ext (map_one f) (map_zero f)
  map_add' := by intros; ext <;> simp
  map_mul' := by intros; ext <;> simp

def embed : Local →+* Exact := onPair oddRing.subtype
def red (K : ℕ) : Local →+* Mod K := onPair (modOdd K)
def whole : Whole →+* Exact := onPair (Int.castRingHom ℚ)
def localWhole : Whole →+* Local := onPair (Int.castRingHom oddRing)
def modWhole (K : ℕ) : Whole →+* Mod K := onPair (Int.castRingHom _)

theorem embed_injective : Function.Injective embed := by
  intro x y he
  ext
  · exact congrArg QuadraticAlgebra.re he
  · exact congrArg QuadraticAlgebra.im he

@[simp] theorem embed_localWhole (z : Whole) : embed (localWhole z) = whole z := by
  ext <;> simp [embed, localWhole, whole, onPair]

@[simp] theorem red_localWhole (K : ℕ) (z : Whole) :
    red K (localWhole z) = modWhole K z := by
  ext <;> simp [red, localWhole, modWhole, onPair]

/-- The image of a local entry at the required scale. The zero branch
lies outside the theorem's domain. -/
def scaleRat (h : ℕ) (x : ℚ) : oddRing :=
  if hx : Odd ((2:ℚ)^h * x).den then ⟨(2:ℚ)^h * x, hx⟩ else 0

def scale (h : ℕ) (x : Exact) : Local :=
  ⟨scaleRat h x.re, scaleRat h x.im⟩

/-- The scan uses divisibility tests by powers of two only. In particular
it never factors the odd part of a denominator. -/
def twoPart (x : ℚ) := Nat.findGreatest (fun e => 2^e ∣ x.den) (Nat.clog 2 x.den)

theorem twoPart_eq (x : ℚ) : twoPart x = x.den.factorization 2 := by
  refine Nat.findGreatest_eq_iff.mpr ⟨valuation_le x, fun _ => ?_, ?_⟩
  · exact (Nat.prime_two.pow_dvd_iff_le_factorization x.den_ne_zero).mpr le_rfl
  · exact fun _ he _ h => he.not_ge ((Nat.prime_two.pow_dvd_iff_le_factorization x.den_ne_zero).mp h)

def shift (x : Exact) : ℕ :=
  max (twoPart x.re) (twoPart x.im)

theorem shift_le (x : Exact) : shift x ≤ max (Nat.clog 2 x.re.den) (Nat.clog 2 x.im.den) :=
  by simpa only [shift, twoPart_eq] using max_le_max (valuation_le x.re) (valuation_le x.im)

theorem embed_scale {x : Exact} {h : ℕ} (hx : shift x ≤ h) :
    embed (scale h x) = (2:Exact)^h * x := by
  simp only [shift, twoPart_eq, max_le_iff] at hx
  obtain ⟨hr, hi⟩ := hx
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]
  ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast] <;>
    simp [embed, scale, scaleRat, onPair, scaled_odd _ hr, scaled_odd _ hi]

end Pairs

section Recovery

/-- Number of modular bits for total scale 2^u and final denominator D. -/
def bits (D u : ℕ) := u + Nat.clog 2 D + 4

theorem guard (D u : ℕ) : 4 * 2^u * D < 2^(bits D u) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) D
  calc
    _ ≤ 4 * 2^u * 2^(Nat.clog 2 D) := Nat.mul_le_mul_left _ h
    _ = 4 * 2^(u + Nat.clog 2 D) := by rw [pow_add, mul_assoc]
    _ < _ := by
      unfold bits
      rw [pow_add (2:ℕ) _ 4, mul_comm 4]
      exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)

/-- Center first, then divide in the rationals. The common scale does
not have to be a unit of the modular ring. -/
def recoverRat (D u : ℕ) (x : ZMod (2^(bits D u))) : ℚ :=
  (x.valMinAbs : ℚ) / ((2:ℚ)^u * D)

theorem recoverRat_eq {D : ℕ} (hD : 0 < D) (u : ℕ)
    {x : ℚ} (hx : |x| ≤ 2) (z : ℤ) (hz : (D:ℚ) * x = z) :
    recoverRat D u ((2:ZMod (2^(bits D u)))^u * z) = x := by
  let y : ℤ := (2:ℤ)^u * z
  have hy : (y:ℚ) = (2:ℚ)^u * D * x := by
    dsimp only [y]
    push_cast
    rw [← hz, mul_assoc]
  have bound : |y| * 2 < (↑(2^(bits D u) : ℕ) : ℤ) := by
    have small : |(y:ℚ)| * 2 < (2:ℚ)^(bits D u) := by
      rw [hy, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℚ)^u * D)]
      calc
        _ ≤ (2:ℚ)^u * D * 2 * 2 := by gcongr
        _ = 4 * 2^u * D := by ring
        _ < _ := by exact_mod_cast guard D u
    exact_mod_cast small
  have val : ((2:ZMod (2^(bits D u)))^u * z).valMinAbs = y := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨by simp [y], ?_⟩
    rw [Set.mem_Ioc]
    have h' := abs_lt.mp (show |y*2| < (↑(2^(bits D u) : ℕ) : ℤ) by
      rw [abs_mul, abs_of_pos (by decide : (0:ℤ) < 2)]; exact bound)
    exact ⟨h'.1, h'.2.le⟩
  rw [recoverRat, val, hy, mul_comm _ x, mul_div_cancel_right₀ _ (by positivity)]

def recover (D u : ℕ) (x : Mod (bits D u)) : Exact :=
  ⟨recoverRat D u x.re, recoverRat D u x.im⟩

theorem recover_eq {D : ℕ} (hD : 0 < D) (u : ℕ)
    {x : Exact} (hx : |x.re| ≤ 2 ∧ |x.im| ≤ 2)
    (z : Whole) (hz : (D:Exact) * x = whole z) :
    recover D u ((2:Mod (bits D u))^u * modWhole _ z) = x := by
  have hr := congrArg QuadraticAlgebra.re hz
  have hi := congrArg QuadraticAlgebra.im hz
  simp [whole, onPair] at hr hi
  rw [show (2:Mod (bits D u))^u = ↑(2^u:ℕ) by simp]
  ext <;> simp only [recover, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast] <;> simp [modWhole, onPair]
  · exact recoverRat_eq hD u hx.1 z.re hr
  · exact recoverRat_eq hD u hx.2 z.im hi

end Recovery

section Matrices

open FacePaths

variable {ι κ τ : Type*} [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Fintype τ]

abbrev Edges (ι κ : Type*) :=
  Finset ι → Finset ι → ι → Bool → Matrix κ κ Exact

abbrev Vertices (ι κ : Type*) := Finset ι → κ → Exact

/-- A check on local entries only. Intermediate products never enter this bound. -/
structure Admissible (w : Edges ι κ) (v : Vertices ι κ) (J : Finset ι) (h : ℕ) : Prop where
  edge : ∀ A ⊆ J, ∀ B ⊆ A, ∀ i ∈ J \ A, ∀ b r c, shift (w A B i b r c) ≤ h
  vertex : ∀ B ⊆ J, ∀ r, shift (v B r) ≤ h

/-- A formula for the maximum found by a scan over local data. -/
def required (w : Edges ι κ) (v : Vertices ι κ) (J : Finset ι) : ℕ :=
  max (J.powerset.sup fun A => A.powerset.sup fun B =>
    (J \ A).sup fun i => univ.sup fun b => univ.sup fun r => univ.sup fun c =>
      shift (w A B i b r c))
    (J.powerset.sup fun B => univ.sup fun r => shift (v B r))

omit [DecidableEq κ] in
theorem required_le_iff {w : Edges ι κ} {v : Vertices ι κ} {J : Finset ι} {h : ℕ} :
    required w v J ≤ h ↔ Admissible w v J h := by
  simp only [required, max_le_iff, Finset.sup_le_iff, mem_powerset, mem_univ, forall_const]
  exact ⟨fun e => ⟨e.1, e.2⟩, fun e => ⟨e.edge, e.vertex⟩⟩

def localEdge (w : Edges ι κ) (h : ℕ) (A B : Finset ι) (i : ι) (b : Bool) :
    Matrix κ κ Local := (w A B i b).map (scale h)

def localVertex (v : Vertices ι κ) (h : ℕ) (B : Finset ι) : Matrix κ κ Local :=
  columns (fun r => scale h (v B r))

/-- This traversal scales and reduces each matrix as it is requested. -/
def run (K h : ℕ) (w : Edges ι κ) (v : Vertices ι κ) (J : Finset ι) :=
  cube (fun A B i b => (red K).mapMatrix (localEdge w h A B i b))
       (fun B => (red K).mapMatrix (localVertex v h B)) J

theorem run_cost (K h : ℕ) (w : Edges ι κ) (v : Vertices ι κ) (J : Finset ι) :
    (run K h w v J).work + 1 ≤ 2 ^ (5 * J.card + 2) ∧
    (run K h w v J).stack ≤ 5 * J.card + 2 := cube_cost _ _ _

private theorem scale_entry {S : Type*} [Semiring S] (s : ℕ) (M : Matrix κ κ S) (r c : κ) :
    ((2:Matrix κ κ S)^s * M) r c = (2:S)^s * M r c := by
  have aux (a : ℕ) : ((a:Matrix κ κ S) * M) r c = (a:S) * M r c := by
    rw [← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using aux (2^s)

variable {w : Edges ι κ} {v : Vertices ι κ} {J : Finset ι} {h D : ℕ}
    {q : Finset ι → Finset ι → κ → Exact}

/-- In the local ring, the path evaluation still has its exact value
times one scale per fixed coordinate and one per vertex. -/
theorem scaled_column (hr : ColumnRecurrence w q J) (hv : ∀ B ⊆ J, v B = q J B)
    (hs : Admissible w v J h) (r c : κ) :
    embed ((cube (localEdge w h) (localVertex v h) J).val r c) =
      (2:Exact)^(h * (J.card+1)) * q ∅ ∅ r := by
  have hw : ∀ A ⊆ J, ∀ B ⊆ A, ∀ i ∈ J \ A, ∀ b,
      embed.mapMatrix (localEdge w h A B i b) =
         (2:Matrix κ κ Exact)^h * w A B i b := by
    intro A hA B hB i hi b
    apply Matrix.ext
    intro r c
    rw [scale_entry]
    exact embed_scale (hs.edge A hA B hB i hi b r c)
  have hv' : ∀ B ⊆ J, embed.mapMatrix (localVertex v h B) =
      (2:Matrix κ κ Exact)^h * columns (q J B) := by
    intro B hB
    apply Matrix.ext
    intro r c
    rw [scale_entry, ← hv B hB]
    exact embed_scale (hs.vertex B hB r)
  have hm : embed.mapMatrix (cube (localEdge w h) (localVertex v h) J).val =
      (2:Matrix κ κ Exact)^(h * (J.card+1)) * columns (q ∅ ∅) := by
    rw [cube_map]
    have hz := cube_scale w (fun B => columns (q J B)) J (2^h)
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, cube_correct hr.toRecurrence] at hz
    exact (cube_congr hw hv').trans hz
  have hh := congrArg (fun M : Matrix κ κ Exact => M r c) hm
  simpa only [scale_entry, RingHom.mapMatrix_apply, Matrix.map_apply, columns_apply] using hh

/-- Multiplying by D after the row sum avoids any denominator condition
on individual entries at the root. -/
theorem modular_sum (hr : ColumnRecurrence w q J) (hv : ∀ B ⊆ J, v B = q J B)
    (hs : Admissible w v J h) (rows : τ → κ) (col : κ) (K : ℕ)
    (z : Whole) (hz : (D:Exact) * (∑ i, q ∅ ∅ (rows i)) = whole z) :
    (D:Mod K) * (∑ i, (run K h w v J).val (rows i) col) =
      (2:Mod K)^(h * (J.card+1)) * modWhole K z := by
  have hclear : (D:Local) *
      (∑ i, (cube (localEdge w h) (localVertex v h) J).val (rows i) col) =
      (2:Local)^(h * (J.card+1)) * localWhole z := by
    apply embed_injective
    rw [map_mul, map_natCast, map_sum, map_mul, map_pow, map_ofNat, embed_localWhole]
    simp_rw [scaled_column hr hv hs]
    rw [← mul_sum, mul_left_comm, hz]
  have ht := congrArg (red K) hclear
  have he : ∀ i, red K ((cube (localEdge w h) (localVertex v h) J).val (rows i) col) =
      (run K h w v J).val (rows i) col := by
    intro i
    change ((red K).mapMatrix (cube (localEdge w h) (localVertex v h) J).val) _ _ = _
    rw [cube_map]
    rfl
  simpa only [map_mul, map_pow, map_natCast, map_ofNat, map_sum, he, red_localWhole] using ht

/-- Postprocessing of one modular evaluation. Only local
edge and vertex data, the final denominator, and the scale are inputs.
The exact solution q of the recurrence is absent. -/
def evaluate (w : Edges ι κ) (v : Vertices ι κ) (J : Finset ι)
    (rows : τ → κ) (col : κ) (h D : ℕ) : Exact :=
  let u := h * (J.card + 1)
  let t := run (bits D u) h w v J
  recover D u (D * (∑ i, t.val (rows i) col))

theorem evaluate_exact (hr : ColumnRecurrence w q J) (hv : ∀ B ⊆ J, v B = q J B)
    (hs : Admissible w v J h) (rows : τ → κ) (col : κ) (hD : 0 < D)
    (hden : ∃ z, (D:Exact) * (∑ i, q ∅ ∅ (rows i)) = whole z)
    (hsmall : |(∑ i, q ∅ ∅ (rows i)).re| ≤ 2 ∧ |(∑ i, q ∅ ∅ (rows i)).im| ≤ 2) :
    evaluate w v J rows col h D = ∑ i, q ∅ ∅ (rows i) := by
  obtain ⟨z, hz⟩ := hden
  dsimp only [evaluate]
  rw [modular_sum hr hv hs rows col _ z hz]
  exact recover_eq hD _ hsmall z hz

end Matrices

section Taylor

open FaceMoments MeasureTheory

/-- Interpret a pair of rationals as a complex number. -/
def asComplex : Exact →+* ℂ where
  toFun x := ⟨x.re, x.im⟩
  map_zero' := by apply Complex.ext <;> simp
  map_one' := by apply Complex.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' := by intros; apply Complex.ext <;> simp
  map_mul' := by intros; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

theorem components_le {x : Exact} (h : ‖asComplex x‖ ≤ 2) :
    |x.re| ≤ 2 ∧ |x.im| ≤ 2 := by
  have hr : |(x.re:ℝ)| ≤ 2 := (Complex.abs_re_le_norm _).trans h
  have hi : |(x.im:ℝ)| ≤ 2 := (Complex.abs_im_le_norm _).trans h
  exact ⟨by exact_mod_cast hr, by exact_mod_cast hi⟩

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

/-- The polynomial integrated in the Taylor step, written at a real point. -/
noncomputable def taylor (p : MvPolynomial ι Exact) (N : ℕ) (x : ι → ℝ) : ℂ :=
  ∑ j ∈ range (N+1), (MvPolynomial.eval (fun i => (x i:ℂ))
    (MvPolynomial.map asComplex p)) ^ j / j.factorial

/-- Apply the finite-ring traversal to a padded quadratic moment recurrence.
The rows read at the root need only enumerate orders 0 through N. The bound
on the Taylor polynomial controls the final sum, without imposing magnitude
bounds on single moments, paths or elimination coefficients. -/
theorem evaluate_taylor
    (A : Matrix ι ι Exact) (b : ι → Exact) (c : Exact)
    (Q N h : ℕ) (hQ : 0 < Q) (g : MvPolynomial ι Whole)
    (hg : MvPolynomial.map whole g = MvPolynomial.C (Q:Exact) * polynomial A b c)
    (hsmall : ∀ x ∈ Set.Icc (0:ι → ℝ) 1, ‖taylor (polynomial A b c) N x‖ ≤ 2)
    {w : Edges ι κ} {v : Vertices ι κ} {q : Finset ι → Finset ι → κ → Exact}
    (hr : FacePaths.ColumnRecurrence w q univ) (hv : ∀ B ⊆ univ, v B = q univ B)
    (hs : Admissible w v univ h) (rows : Fin (N+1) → κ) (col : κ)
    (hrow : ∀ j, q ∅ ∅ (rows j) = moment (polynomial A b c) j.val) :
    asComplex (evaluate w v univ rows col h (denominator Q N (Fintype.card ι))) =
      ∫ x in Set.Icc (0:ι → ℝ) 1, taylor (polynomial A b c) N x := by
  have hsum : (∑ j, q ∅ ∅ (rows j)) =
      ∑ j ∈ range (N+1), moment (polynomial A b c) j := by
    simp_rw [hrow]
    exact Fin.sum_univ_eq_sum_range _ _
  have hden := taylor_denominator whole A b c Q N g hg
  rw [← hsum] at hden
  have hd : 0 < denominator Q N (Fintype.card ι) := by
    unfold denominator
    exact Nat.mul_pos (Nat.mul_pos (pow_pos hQ _) (Nat.factorial_pos _))
      (pow_pos (Nat.factorial_pos _) _)
  have he : asComplex (∑ j, q ∅ ∅ (rows j)) =
      ∫ x in Set.Icc (0:ι → ℝ) 1, taylor (polynomial A b c) N x := by
    rw [hsum]
    exact taylor_integral asComplex _ _
  have hnorm : ‖asComplex (∑ j, q ∅ ∅ (rows j))‖ ≤ 2 := by
    rw [he]
    have hvol : volume (Set.Icc (0:ι → ℝ) 1) = 1 := by
      simp [Real.volume_Icc_pi]
    refine (norm_setIntegral_le_of_norm_le_const (μ := volume)
      (by rw [hvol]; exact ENNReal.one_lt_top) hsmall).trans ?_
    simp [Measure.real_def, hvol]
  rw [evaluate_exact hr hv hs rows col hd hden (components_le hnorm)]
  exact he

end Taylor

section ScaleScan

open FacePaths

variable {ι κ : Type*} [LinearOrder ι] [Fintype κ]

/-- Stream the three face choices of each coordinate. The three callbacks
leave the coordinate free, fix it to zero or fix it to one. -/
def sweep : List ι → (Finset ι → Finset ι → ℕ) → Run ℕ
  | [], f => leaf (f ∅ ∅)
  | i :: xs, f => join max (sweep xs f)
      (join max (sweep xs (fun A B => f (insert i A) B))
        (sweep xs (fun A B => f (insert i A) (insert i B))))

theorem sweep_le (xs : List ι) (f : Finset ι → Finset ι → ℕ) (h : ℕ) :
    (sweep xs f).val ≤ h ↔ ∀ A ⊆ xs.toFinset, ∀ B ⊆ A, f A B ≤ h := by
  induction xs generalizing f with
  | nil => simp [sweep, leaf]
  | cons i xs ih =>
    simp only [sweep, join, max_le_iff, ih, List.toFinset_cons]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩ A ha B hb
      have ha' := subset_insert_iff.mp ha
      by_cases hi : i ∈ A
      · by_cases hi' : i ∈ B
        · simpa only [insert_erase hi, insert_erase hi'] using
            h₃ _ ha' _ (erase_subset_erase i hb)
        · have hb' : B ⊆ A.erase i :=
            fun j hj => mem_erase.mpr ⟨by rintro rfl; contradiction, hb hj⟩
          simpa only [insert_erase hi] using h₂ _ ha' _ hb'
      · exact h₁ A (by simpa [hi] using ha') B hb
    · intro he
      exact ⟨fun A ha B hb => he _ (ha.trans (subset_insert _ _)) _ hb,
        fun A ha B hb => he _ (insert_subset_insert i ha) _ (hb.trans (subset_insert _ _)),
        fun A ha B hb => he _ (insert_subset_insert i ha) _ (insert_subset_insert i hb)⟩

/-- Counting one unit per callback and per binary maximum. -/
theorem sweep_cost (xs : List ι) (f : Finset ι → Finset ι → ℕ) :
    (sweep xs f).work + 1 = 2 * 3^xs.length ∧ (sweep xs f).stack = 2 * xs.length + 1 := by
  induction xs generalizing f with
  | nil => simp [sweep, leaf]
  | cons i xs ih =>
    have h₁ := ih f
    have h₂ := ih (fun A B => f (insert i A) B)
    have h₃ := ih (fun A B => f (insert i A) (insert i B))
    simp only [sweep, join, List.length_cons, pow_succ]
    omega

/-- The callback takes maxima over one face's outgoing edges and, at
a vertex, its terminal entries. It never enumerates a list of paths. -/
def scan (w : Edges ι κ) (v : Vertices ι κ) (J : Finset ι) : Run ℕ :=
  sweep (J.sort (· ≤ ·)) fun A B =>
    max ((J \ A).sup fun i => univ.sup fun b => univ.sup fun r => univ.sup fun c =>
        shift (w A B i b r c))
      (if A = J then univ.sup fun r => shift (v B r) else 0)

theorem scan_eq (w : Edges ι κ) (v : Vertices ι κ) (J : Finset ι) :
    (scan w v J).val = required w v J := by
  apply eq_of_forall_ge_iff
  intro h
  rw [required_le_iff, scan, sweep_le, sort_toFinset]
  constructor
  · intro he
    constructor
    · intro A hA B hB i hi b r c
      have hh := (max_le_iff.mp (he A hA B hB)).1
      simp only [Finset.sup_le_iff, mem_univ, forall_const] at hh
      exact hh i hi b r c
    · intro B hB r
      have hh := (max_le_iff.mp (he J (Subset.refl _) B hB)).2
      simp only [if_true, Finset.sup_le_iff, mem_univ, forall_const] at hh
      exact hh r
  · intro he A hA B hB
    apply max_le
    · simp only [Finset.sup_le_iff, mem_univ, forall_const]
      exact he.edge A hA B hB
    · split
      · simp only [Finset.sup_le_iff, mem_univ, forall_const]
        exact he.vertex B (hB.trans hA)
      · exact Nat.zero_le _

theorem scan_admissible (w : Edges ι κ) (v : Vertices ι κ) (J : Finset ι) :
    Admissible w v J (scan w v J).val := by
  rw [scan_eq, ← required_le_iff]

theorem scan_cost (w : Edges ι κ) (v : Vertices ι κ) (J : Finset ι) :
    (scan w v J).work + 1 = 2 * 3^J.card ∧ (scan w v J).stack = 2 * J.card + 1 := by
  unfold scan
  have he := sweep_cost (J.sort (· ≤ ·))
  simp only [length_sort] at he
  exact he _

end ScaleScan

section Quadratic

open FaceMoments MeasureTheory

variable {σ K : Type*} [LinearOrder σ] [Field K] [CharZero K]

theorem moment_recurrence (M : ℕ) (A : Matrix σ σ K) (hA : A.IsSymm) (b : σ → K)
    (c : K) (J : Finset σ) :
    FacePaths.ColumnRecurrence (indexedTransition M A hA b c J) (indexedColumn M A b c J) J := by
  intro S T _ ht hs
  exact indexed_recurrence M hA b c ht hs

theorem exact_root [Fintype σ] (M : ℕ) (A : Matrix σ σ K) (hA : A.IsSymm)
    (b : σ → K) (c : K) :
    let t := FacePaths.cube (indexedTransition M A hA b c univ)
      (fun T => FacePaths.columns (vertexColumn M A b c T)) univ
    (∀ i j, t.val i j = column M (polynomial A b c) i) ∧
      t.work + 1 ≤ 2 ^ (5 * Fintype.card σ + 2) ∧ t.stack ≤ 5 * Fintype.card σ + 2 := by
  have h := FacePaths.column_spec (moment_recurrence M A hA b c univ)
      (vertexColumn M A b c) (fun T _ => (indexed_vertex M A b c univ T).symm)
  simpa only [indexed_root, card_univ] using h

variable [Fintype σ]

/-- Here the rational data determine both modular parameters, with
the mathematical linear-system witnesses of FaceMoments. The executable
version below replaces the witness selection by pivoted elimination. -/
noncomputable def integrate (A : Matrix σ σ Exact) (hA : A.IsSymm)
    (b : σ → Exact) (c : Exact) (Q N : ℕ) : Exact :=
  let M := N + Fintype.card σ
  let w := indexedTransition M A hA b c univ
  let v := vertexColumn M A b c
  let D := denominator Q N (Fintype.card σ)
  evaluate w v univ (fun j : Fin (N+1) => (⟨j.val, by dsimp [M]; omega⟩ : Fin (M+1)))
    0 (scan w v univ).val D

/-- Main correctness statement for the scaled middle-face integration.
The polynomial g merely certifies that Q clears the input coefficients.
No assumption on the transitions, the resulting moments, the modular
precision or the decoded value occurs in this statement. -/
theorem integrate_eq (A : Matrix σ σ Exact) (hA : A.IsSymm)
    (b : σ → Exact) (c : Exact) (Q N : ℕ) (hQ : 0 < Q) (g : MvPolynomial σ Whole)
    (hg : MvPolynomial.map whole g = MvPolynomial.C (Q:Exact) * polynomial A b c)
    (hsmall : ∀ x ∈ Set.Icc (0:σ → ℝ) 1, ‖taylor (polynomial A b c) N x‖ ≤ 2) :
    asComplex (integrate A hA b c Q N) =
      ∫ x in Set.Icc (0:σ → ℝ) 1, taylor (polynomial A b c) N x := by
  let M := N + Fintype.card σ
  unfold integrate
  refine evaluate_taylor A b c Q N _ hQ g hg hsmall (moment_recurrence M A hA b c univ)
    (fun B _ => (indexed_vertex M A b c univ B).symm) (scan_admissible _ _ _) _ _ ?_
  intro j
  rw [indexed_root, column, if_pos (by dsimp [M]; omega)]

end Quadratic

section InputDenominator

open FaceMoments MvPolynomial MeasureTheory

variable {σ : Type*}

/-- A valid coefficient denominator, without any integer factorization. -/
noncomputable def common (p : MvPolynomial σ Exact) : ℕ :=
  ∏ m ∈ p.support, (coeff m p).re.den * (coeff m p).im.den

theorem common_pos (p : MvPolynomial σ Exact) : 0 < common p :=
  prod_pos fun _ _ => Nat.mul_pos (Rat.pos _) (Rat.pos _)

private theorem clear_rat {Q : ℕ} {x : ℚ} (hx : x.den ∣ Q) :
    ((x.num * (↑(Q / x.den) : ℤ) : ℤ) : ℚ) = Q * x := by
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num, mul_assoc,
    ← Nat.cast_mul, Nat.mul_div_cancel' hx, mul_comm]

theorem common_clears (p : MvPolynomial σ Exact) :
    ∃ g : MvPolynomial σ Whole,
      MvPolynomial.map whole g = C (common p : Exact) * p := by
  let Q := common p
  let z (x : ℚ) : ℤ := x.num * (↑(Q / x.den) : ℤ)
  let a (m : σ →₀ ℕ) : Whole := ⟨z (coeff m p).re, z (coeff m p).im⟩
  refine ⟨∑ m ∈ p.support, monomial m (a m), ?_⟩
  have he (m : σ →₀ ℕ) (hm : m ∈ p.support) :
      whole (a m) = (common p : Exact) * coeff m p := by
    have hd : (coeff m p).re.den * (coeff m p).im.den ∣ Q :=
      dvd_prod_of_mem (fun d => (coeff d p).re.den * (coeff d p).im.den) hm
    ext <;> simp only [whole, onPair, a, z, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, Int.coe_castRingHom, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
      mul_zero, zero_mul, add_zero]
    · exact clear_rat ((dvd_mul_right _ _).trans hd)
    · exact clear_rat ((dvd_mul_left _ _).trans hd)
  rw [map_sum]
  calc
    _ = ∑ m ∈ p.support, C (common p : Exact) * monomial m (coeff m p) := by
          refine sum_congr rfl fun m hm => ?_
          rw [map_monomial, he m hm, C_mul_monomial]
    _ = _ := by rw [← mul_sum, ← p.as_sum]

/-- The modular middle-face computation returns the exact integral
without any externally supplied scale or denominator. -/
theorem integrate_common [Fintype σ] [LinearOrder σ] (A : Matrix σ σ Exact) (hA : A.IsSymm)
    (b : σ → Exact) (c : Exact) (N : ℕ)
    (hsmall : ∀ x ∈ Set.Icc (0:σ → ℝ) 1, ‖taylor (polynomial A b c) N x‖ ≤ 2) :
    asComplex (integrate A hA b c (common (polynomial A b c)) N) =
      ∫ x in Set.Icc (0:σ → ℝ) 1, taylor (polynomial A b c) N x := by
  obtain ⟨g, hg⟩ := common_clears (polynomial A b c)
  exact integrate_eq A hA b c _ N (common_pos _) g hg hsmall

end InputDenominator

section Precision

open FaceMoments MvPolynomial

/-- A bound on the two input denominators, expressed in bits. -/
def Fits (L : ℕ) (x : Exact) : Prop := x.re.den ≤ 2^L ∧ x.im.den ≤ 2^L

theorem Fits.shift_le {L : ℕ} {x : Exact} (h : Fits L x) : shift x ≤ L :=
  (ModularIntegral.shift_le x).trans (max_le (Nat.clog_le_of_le_pow h.1)
    (Nat.clog_le_of_le_pow h.2))

variable {σ κ : Type*}

theorem scan_le [LinearOrder σ] [Fintype κ] {L : ℕ}
    {w : Edges σ κ} {v : Vertices σ κ} {J : Finset σ}
    (hw : ∀ A ⊆ J, ∀ B ⊆ A, ∀ i ∈ J \ A, ∀ b r c, Fits L (w A B i b r c))
    (hv : ∀ B ⊆ J, ∀ r, Fits L (v B r)) :
    (scan w v J).val ≤ L := by
  rw [scan_eq, required_le_iff]
  exact ⟨fun A ha B hb i hi b r c => (hw A ha B hb i hi b r c).shift_le,
    fun B hb r => (hv B hb r).shift_le⟩

theorem common_le {p : MvPolynomial σ Exact} {L : ℕ}
    (h : ∀ m ∈ p.support, Fits L (coeff m p)) :
    common p ≤ 2^(2 * L * p.support.card) := by
  calc
    _ ≤ ∏ _m ∈ p.support, (2^L * 2^L : ℕ) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun m hm => Nat.mul_le_mul (h m hm).1 (h m hm).2
    _ = _ := by rw [prod_const, ← pow_add, ← pow_mul, two_mul]

private theorem constant_terms (c : Exact) :
    (C c : MvPolynomial σ Exact).support.card ≤ 1 := by
  classical
  rw [support_C]
  split <;> simp

variable [Fintype σ]

private theorem linear_terms (v : σ → Exact) :
    (lin v).support.card ≤ Fintype.card σ := by
  classical
  unfold lin
  refine (card_le_card support_sum).trans ?_
  have h : ∀ i ∈ (univ : Finset σ),
      (C (v i) * X i : MvPolynomial σ Exact).support.card ≤ 1 := by
    intro i _
    refine (card_le_card (support_mul _ _)).trans (card_add_le.trans ?_)
    rw [support_X, card_singleton, mul_one]
    exact constant_terms _
  simpa only [card_univ, mul_one] using card_biUnion_le_card_mul univ
    (fun i => (C (v i) * X i : MvPolynomial σ Exact).support) 1 h

/-- Only the input quadratic is expanded to form the denominator.
Its support has at most s²+s+1 monomials. -/
theorem quadratic_terms (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact) :
    (polynomial A b c).support.card ≤ (Fintype.card σ)^2 + Fintype.card σ + 1 := by
  classical
  have hq : (quad A).support.card ≤ (Fintype.card σ)^2 := by
    unfold quad
    refine (card_le_card support_sum).trans ?_
    rw [sq, ← card_univ]
    refine card_biUnion_le_card_mul _ _ _ ?_
    intro i _
    refine (card_le_card (support_mul _ _)).trans (card_add_le.trans ?_)
    rw [support_X, card_singleton, one_mul, card_univ]
    exact linear_terms _
  unfold polynomial
  refine (card_le_card support_add).trans ((card_union_le _ _).trans
    (Nat.add_le_add ?_ (constant_terms _)))
  exact (card_le_card support_add).trans
    ((card_union_le _ _).trans (Nat.add_le_add hq (linear_terms _)))

private theorem factorial_bound (j : ℕ) : j.factorial ≤ 2^(j*j) := by
  rw [pow_mul]
  exact (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le j)

theorem denominator_bits {Q l N a : ℕ} (hQ : Q ≤ 2^a) :
    Nat.clog 2 (denominator Q N l) ≤ a*N + N*N + (2*N+1)*(2*N+1)*l := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, pow_add, pow_mul 2 a N, pow_mul 2 ((2*N+1)*(2*N+1)) l]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left hQ _) (factorial_bound _))
    (Nat.pow_le_pow_left (factorial_bound _) _)

/-- K is polynomial in the dimension, the Taylor cutoff and the bit bounds
for the input coefficients and local entries. The number of paths and the
product of local denominators do not occur in this estimate. -/
theorem precision_le [LinearOrder σ] [Fintype κ]
    (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact) (N L H : ℕ)
    (w : Edges σ κ) (v : Vertices σ κ)
    (hin : ∀ m ∈ (polynomial A b c).support, Fits L (coeff m (polynomial A b c)))
    (hw : ∀ S ⊆ univ, ∀ T ⊆ S, ∀ i ∈ univ \ S, ∀ t r k, Fits H (w S T i t r k))
    (hv : ∀ T ⊆ univ, ∀ r, Fits H (v T r)) :
    let s := Fintype.card σ
    let D := denominator (common (polynomial A b c)) N s
    bits D ((scan w v univ).val * (s+1)) ≤
      H * (s+1) + (2*L*(s^2+s+1)*N + N*N + (2*N+1)*(2*N+1)*s) + 4 := by
  have hcoeff := (common_le hin).trans
    (Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
      (Nat.mul_le_mul_left _ (quadratic_terms A b c)))
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_right _ (scan_le hw hv)) (denominator_bits hcoeff)) _

end Precision

section Example

/-- A two-variable scalar recurrence with nonzero imaginary parts,
an odd denominator, a nontrivial dyadic scale and a negative final
real part. Its eight ordered terms all equal (1/2+i/3)²(-1/8+3i/5). -/
private def smoke : ℕ × ℕ × ℕ × ℚ × ℚ :=
  let w : Edges (Fin 2) (Fin 1) := fun _ _ _ _ _ _ => ⟨1/2, 1/3⟩
  let v : Vertices (Fin 2) (Fin 1) := fun _ _ => ⟨-1/8, 3/5⟩
  let s := scan w v univ
  let z := evaluate w v univ (id : Fin 1 → Fin 1) 0 s.val 180
  (s.val, s.work, s.stack, z.re, z.im)

#guard smoke == (3, 17, 5, -313/180, 1/3)

/-- The order-three Taylor integral for p(x)=a x and p(x)=a x², with
a=-1/2+i/3. The first case uses the raised-order kernel recurrence and
the second uses the diagonal image recurrence. The expected values
come from summing a^j/(j! (k j + 1)) for k=1 and k=2. -/
private def sample (singular : Bool) : ℕ × ℚ × ℚ :=
  let a : Exact := ⟨-1/2, 1/3⟩
  let w : Edges (Fin 1) (Fin 5) := fun _ _ _ upper j k =>
    if j.val = 4 then 0
    else if singular then
      if k.val = j.val + 1 then
        if upper then ⟨-18/13, -12/13⟩ else ⟨18/13, 12/13⟩
      else 0
    else if upper && k == j then ⟨1/(1 + 2*(j.val : ℚ)), 0⟩ else 0
  let v : Vertices (Fin 1) (Fin 5) := fun B j =>
    let u := (if 0 ∈ B then a else 0) ^ j.val
    ⟨u.re/j.val.factorial, u.im/j.val.factorial⟩
  let h := (scan w v univ).val
  let y := evaluate w v univ (fun j : Fin 4 => j.castSucc) 0 h (6^3 * 6 * 5040)
  (h, y.re, y.im)

#guard sample true == (7, 1339/1728, 311/2592)
#guard sample false == (7, 95/112, 1879/22680)

end Example

/-! ## Constructive local witnesses and tabulated modular arithmetic

The preceding `integrate` also specifies the algorithm for the original
mathematical choice of witnesses. Here we find the witnesses by ordinary
elimination. We work with a fixed list of columns and clear each pivot
column in every row. On the return path a successful solve back-substitutes
one coordinate, and an inconsistent system lifts a normalized row
dependence through the same elimination.
-/

section Elimination

open scoped Matrix

variable {σ : Type*} [Fintype σ] [LinearOrder σ]

/-- Select a nonzero coordinate in the prescribed order. -/
def pivot (v : σ → Exact) : Option σ :=
  (univ.sort (· ≤ ·)).find? fun i => decide (v i ≠ 0)

theorem pivot_none {v : σ → Exact} (h : pivot v = none) (i : σ) : v i = 0 := by
  simp only [pivot, List.find?_eq_none, decide_eq_true_eq, not_not] at h
  exact h i (by simp)

theorem pivot_ne {v : σ → Exact} {i : σ} (h : pivot v = some i) : v i ≠ 0 := by
  unfold pivot at h
  have hs := List.find?_some h
  exact of_decide_eq_true hs

omit [Fintype σ] in
private theorem lookup_table {α : Type*} (v : σ → α) (i : σ) {xs : List σ} (hi : i ∈ xs) :
    (xs.map (fun j => (j, v j))).lookup i = some (v i) := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    by_cases ha : i = a
    · simp [ha]
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr ha, ih (by simpa [ha] using hi)]

/-- Tabulate each intermediate row once, avoiding recursive evaluation
of the same Schur complement inside later entries. -/
@[macro_inline] def tab {α : Type*} [Zero α] (v : σ → α) : σ → α :=
  let xs := (univ.sort (· ≤ ·)).map fun i => (i, v i)
  fun i => (xs.lookup i).getD 0

theorem tab_eq {α : Type*} [Zero α] (v : σ → α) : tab v = v := by
  funext i
  dsimp only [tab]
  rw [lookup_table v i (by simp)]
  rfl

@[macro_inline] def matTab (A : Matrix σ σ Exact) : Matrix σ σ Exact :=
  Matrix.of (tab fun i => tab (A i))

theorem matTab_eq (A : Matrix σ σ Exact) : matTab A = A := by
  apply Matrix.ext
  intro i j
  simp [matTab, tab_eq]

def projected (A : Matrix σ σ Exact) (i : σ) (u : σ → Exact) :
    Matrix σ σ Exact := Matrix.of fun k l => A k l - u k * A i l

omit [Fintype σ] [LinearOrder σ] in
theorem projected_row (A : Matrix σ σ Exact) (i : σ) (u : σ → Exact) (k : σ) :
    projected A i u k = A k - u k • A i := rfl

omit [Fintype σ] [LinearOrder σ] in
theorem projected_col (A : Matrix σ σ Exact) (i : σ) (u : σ → Exact) (l : σ) :
    (fun k => projected A i u k l) = (fun k => A k l) - A i l • u := by
  funext k
  simp [projected, mul_comm]

/-- A solution of A x = b or a normalized certificate that b is
outside the column space. The right summand carries the certificate. -/
def eliminate : List σ → Matrix σ σ Exact → (σ → Exact) →
    (σ → Exact) ⊕ (σ → Exact)
  | [], _, b =>
    match pivot b with
    | none => .inl 0
    | some i => .inr (Pi.single i (b i)⁻¹)
  | j :: js, A, b =>
    match pivot (fun k => A k j) with
    | none => eliminate js A b
    | some i =>
      let u := tab fun k => A k j / A i j
      let B := matTab (projected A i u)
      let d := tab (b - b i • u)
      match eliminate js B d with
      | .inl x => .inl (tab (x + Pi.single j ((b i - A i ⬝ᵥ x) / A i j)))
      | .inr y => .inr (tab (y - Pi.single i (y ⬝ᵥ u)))

def Valid (js : List σ) (A : Matrix σ σ Exact) (b : σ → Exact) :
    (σ → Exact) ⊕ (σ → Exact) → Prop
  | .inl x => ∀ i, A i ⬝ᵥ x = b i
  | .inr y => y ⬝ᵥ b = 1 ∧ ∀ j ∈ js, y ⬝ᵥ (fun k => A k j) = 0

/-- The left output solves all equations. The right output is orthogonal
to the processed columns and pairs to one with the right-hand side. -/
theorem eliminate_valid (js : List σ) (A : Matrix σ σ Exact) (b : σ → Exact) :
    Valid js A b (eliminate js A b) := by
  induction js generalizing A b with
  | nil =>
    rw [eliminate]
    split
    · next h =>
      intro i
      rw [dotProduct_zero, pivot_none h]
    · next i h =>
      refine ⟨?_, by simp⟩
      rw [single_dotProduct, inv_mul_cancel₀ (pivot_ne h)]
  | cons j js ih =>
    rw [eliminate]
    split
    · next hp =>
      have hh := ih A b
      cases e : eliminate js A b with
      | inl x =>
        rw [e] at hh
        exact hh
      | inr y =>
        rw [e] at hh
        obtain ⟨h₁, h₂⟩ := hh
        refine ⟨h₁, ?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · have hz : (fun i => A i k) = 0 := funext (pivot_none hp)
          rw [hz, dotProduct_zero]
        · exact h₂ k hk
    · next i hi =>
      have hp : A i j ≠ 0 := pivot_ne (v := fun k => A k j) hi
      let u := fun k => A k j / A i j
      let B := projected A i u
      let d := b - b i • u
      have hh := ih B d
      simp only [tab_eq, matTab_eq]
      change Valid (j::js) A b (match eliminate js B d with
        | .inl x => .inl (x + Pi.single j ((b i - A i ⬝ᵥ x) / A i j))
        | .inr y => .inr (y - Pi.single i (y ⬝ᵥ u)))
      cases e : eliminate js B d with
      | inl x =>
        rw [e] at hh
        change ∀ k, A k ⬝ᵥ (x + Pi.single j ((b i - A i ⬝ᵥ x) / A i j)) = b k
        intro k
        have hk := hh k
        rw [dotProduct_add, dotProduct_single]
        change projected A i u k ⬝ᵥ x = (b - b i • u) k at hk
        rw [projected_row, sub_dotProduct, smul_dotProduct, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hk
        dsimp only [u] at hk
        field_simp at hk ⊢
        linear_combination hk
      | inr y =>
        rw [e] at hh
        obtain ⟨h₁, h₂⟩ := hh
        simp only [Valid]
        refine ⟨?_, ?_⟩
        · rw [sub_dotProduct, single_dotProduct, mul_comm]
          simpa only [d, dotProduct_sub, dotProduct_smul, smul_eq_mul] using h₁
        · intro k hk
          rw [sub_dotProduct, single_dotProduct, mul_comm]
          have e' : y ⬝ᵥ (fun l => B l k) = 0 := by
            rcases List.mem_cons.mp hk with rfl | hk
            · have hzero : (fun l => B l k) = 0 := by
                funext l
                simp only [B, projected, Matrix.of_apply, u, div_mul_cancel₀ _ hp, sub_self,
                  Pi.zero_apply]
              rw [hzero, dotProduct_zero]
            · exact h₂ k hk
          rw [show B = projected A i u from rfl, projected_col, dotProduct_sub, dotProduct_smul,
            smul_eq_mul] at e'
          exact e'

omit [Fintype σ] in
private theorem clear_support (i : σ) (x w : σ → Exact)
    (hx : ∀ k, k ≠ i → x k = 0 → w k = 0) :
    ∀ k, x k = 0 → (w - Pi.single i (w i) : σ → Exact) k = 0 := by
  intro k hk
  by_cases h : k = i
  · simp [h]
  · simp [Pi.single_eq_of_ne h, hx k h hk]

private theorem orthogonal_single (i : σ) (a w : σ → Exact) (ha : a i ≠ 0)
    (he : w - Pi.single i (w i) = 0) (hw : w ⬝ᵥ a = 0) : w = 0 := by
  have hm := sub_eq_zero.mp he
  have hzero : w i = 0 := by
    rw [hm, single_dotProduct] at hw
    exact (mul_eq_zero.mp hw).resolve_right ha
  rw [hm, hzero]
  simp

private def Sparse (js : List σ) (A : Matrix σ σ Exact) (b : σ → Exact) :
    (σ → Exact) ⊕ (σ → Exact) → Prop
  | .inl x => ∀ w : σ → Exact, (∀ i, x i = 0 → w i = 0) →
      (∀ i, A i ⬝ᵥ w = 0) → w = 0
  | .inr y => ∀ w : σ → Exact, (∀ i, y i = 0 → w i = 0) → w ⬝ᵥ b = 0 →
      (∀ j ∈ js, w ⬝ᵥ (fun k => A k j) = 0) → w = 0

/-- On a successful solve, the columns indexed by its support are
independent. On failure, the rows indexed by the certificate's support
are independent after augmentation with the right-hand side. -/
theorem eliminate_sparse (js : List σ) (A : Matrix σ σ Exact) (b : σ → Exact) :
    match eliminate js A b with
    | .inl x => ∀ w : σ → Exact, (∀ i, x i = 0 → w i = 0) →
        (∀ i, A i ⬝ᵥ w = 0) → w = 0
    | .inr y => ∀ w : σ → Exact, (∀ i, y i = 0 → w i = 0) → w ⬝ᵥ b = 0 →
        (∀ j ∈ js, w ⬝ᵥ (fun k => A k j) = 0) → w = 0 := by
  change Sparse js A b (eliminate js A b)
  induction js generalizing A b with
  | nil =>
    rw [eliminate]
    split
    · intro w hw _
      exact funext fun k => hw k rfl
    · next i h =>
      intro w hw hb _
      refine orthogonal_single i b w (pivot_ne h) ?_ hb
      funext k
      by_cases hk : k = i
      · simp [hk]
      · have he := hw k (Pi.single_eq_of_ne hk _)
        simp [Pi.single_eq_of_ne hk, he]
  | cons j js ih =>
    rw [eliminate]
    split
    · have hh := ih A b
      cases e : eliminate js A b with
      | inl x =>
        rw [e] at hh
        exact hh
      | inr y =>
        rw [e] at hh
        intro w hw hb ha
        exact hh w hw hb (fun k hk => ha k (List.mem_cons_of_mem _ hk))
    · next i hi =>
      have hp : A i j ≠ 0 := pivot_ne (v := fun k => A k j) hi
      let u := fun k => A k j / A i j
      let B := projected A i u
      let d := b - b i • u
      have hh := ih B d
      simp only [tab_eq, matTab_eq]
      split
      · next x e =>
        rw [show eliminate js B d = .inl x from e] at hh
        intro w hw ha
        have hx : ∀ k, k ≠ j → x k = 0 → w k = 0 := by
          intro k hk hz
          apply hw
          simp [Pi.single_eq_of_ne hk, hz]
        have he : w - Pi.single j (w j) = 0 := by
          apply hh _ (clear_support j x w hx)
          intro k
          have hkj : B k j = 0 := by
            simp [B, projected, u, div_mul_cancel₀ _ hp]
          rw [dotProduct_sub, dotProduct_single, hkj, zero_mul, sub_zero,
            show B = projected A i u from rfl, projected_row, sub_dotProduct,
            smul_dotProduct, ha, ha, smul_zero, sub_zero]
        exact orthogonal_single j (A i) w hp he ((dotProduct_comm _ _).trans (ha i))
      · next y e =>
        rw [show eliminate js B d = .inr y from e] at hh
        intro w hw hb ha
        have hj := ha j List.mem_cons_self
        have hu : w ⬝ᵥ u = 0 := by
          have he : u = (A i j)⁻¹ • (fun k => A k j) := by
            funext k
            simp [u, div_eq_mul_inv, mul_comm]
          rw [he, dotProduct_smul, hj, smul_zero]
        have hui : u i = 1 := div_self hp
        have hy : ∀ k, k ≠ i → y k = 0 → w k = 0 := by
          intro k hk hz
          apply hw
          simp [Pi.single_eq_of_ne hk, hz]
        have he : w - Pi.single i (w i) = 0 := by
          apply hh _ (clear_support i y w hy)
          · have hd : d i = 0 := by simp [d, hui]
            rw [sub_dotProduct, single_dotProduct, hd, mul_zero, sub_zero,
              show d = b - b i • u from rfl, dotProduct_sub, dotProduct_smul,
              hu, hb, smul_zero, sub_zero]
          · intro l hl
            have hil : B i l = 0 := by simp [B, projected, hui]
            rw [sub_dotProduct, single_dotProduct, hil, mul_zero, sub_zero,
              show B = projected A i u from rfl, projected_col, dotProduct_sub,
              dotProduct_smul, hu, smul_zero, sub_zero]
            exact ha l (List.mem_cons_of_mem _ hl)
        exact orthogonal_single i (fun k => A k j) w hp he hj

/-- Solving all columns gives one of the two witnesses of the moment formulas. -/
theorem eliminate_symmetric (A : Matrix σ σ Exact) (hA : A.IsSymm) (b : σ → Exact) :
    match eliminate (univ.sort (· ≤ ·)) A b with
    | .inl x => ∀ i, 2 * (A *ᵥ ((2:Exact)⁻¹ • x)) i = b i
    | .inr y => A *ᵥ y = 0 ∧ y ⬝ᵥ b = 1 := by
  have hh := eliminate_valid (univ.sort (· ≤ ·)) A b
  cases e : eliminate (univ.sort (· ≤ ·)) A b with
  | inl x =>
    rw [e] at hh
    intro i
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ two_ne_zero]
    exact hh i
  | inr y =>
    rw [e] at hh
    obtain ⟨h₁, h₂⟩ := hh
    refine ⟨?_, h₁⟩
    funext i
    change A i ⬝ᵥ y = 0
    rw [dotProduct_comm, show A i = (fun k => A k i) from funext (fun k => hA.apply k i)]
    exact h₂ i (by simp)

end Elimination

section Explicit

open FaceMoments
open scoped Matrix

variable {σ : Type*} [LinearOrder σ] [Fintype σ]

/-- The square matrices use rows constructed by the two elimination cases. -/
def solvedRow (M : ℕ) (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact)
    (j : Fin (M+1)) : Row σ Exact M :=
  if j.val + Fintype.card σ ≤ M then
    match eliminate (univ.sort (· ≤ ·)) A b with
    | .inl x =>
      let z := (2:Exact)⁻¹ • x
      imageRow M z (2*c - z ⬝ᵥ b) j.val
    | .inr y => kernelRow M y j.val
  else 0

theorem solvedRow_correct [Nonempty σ] (M : ℕ) (A : Matrix σ σ Exact) (hA : A.IsSymm)
    (b : σ → Exact) (c : Exact) (j : Fin (M+1)) :
    solvedRow M A b c j (boundary M (polynomial A b c)) =
      column M (polynomial A b c) j := by
  unfold solvedRow column
  split
  · next hj =>
    have hv := eliminate_symmetric A hA b
    cases e : eliminate (univ.sort (· ≤ ·)) A b with
    | inl x =>
      rw [e] at hv
      exact imageRow_correct hA hv c M j.val hj
    | inr y =>
      rw [e] at hv
      exact kernelRow_correct hA hv.1 hv.2 c M j.val hj
  · rfl

def solvedMatrix (M : ℕ) (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact)
    (i : σ) (side : Bool) : Matrix (Fin (M+1)) (Fin (M+1)) Exact :=
  Matrix.of fun j k => solvedRow M A b c j (Pi.single (i, side, k) 1)

theorem solvedMatrix_correct [Nonempty σ] (M : ℕ) (A : Matrix σ σ Exact) (hA : A.IsSymm)
    (b : σ → Exact) (c : Exact) :
    let p := polynomial A b c
    column M p = ∑ i,
      ((solvedMatrix M A b c i false) *ᵥ column M (fixCoord i 0 p) +
        (solvedMatrix M A b c i true) *ᵥ column M (fixCoord i 1 p)) := by
  funext j
  rw [← solvedRow_correct M A hA b c j, row_expansion]
  simp only [Finset.sum_apply, Pi.add_apply, Matrix.mulVec, dotProduct, solvedMatrix,
    Matrix.of_apply, boundary, Bool.false_eq_true, if_true, if_false]

omit [Fintype σ] in
def transitions (M : ℕ) (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact)
    (J S T : Finset σ) (i : σ) (side : Bool) : Matrix (Fin (M+1)) (Fin (M+1)) Exact :=
  if hi : i ∈ J \ S then
    solvedMatrix M (activeMatrix A J S) (activeLinear A b J S T)
      (activeConstant A b c T) ⟨i,hi⟩ side
  else 0

omit [Fintype σ] in
theorem transitions_correct (M : ℕ) (A : Matrix σ σ Exact) (hA : A.IsSymm)
    (b : σ → Exact) (c : Exact) (J : Finset σ) :
    FacePaths.ColumnRecurrence (transitions M A b c J) (indexedColumn M A b c J) J := by
  intro S T _ ht hs
  let := nonempty_coe_sort.mpr hs
  have he : (activeMatrix A J S).IsSymm := hA.submatrix _
  apply Eq.trans (solvedMatrix_correct M (activeMatrix A J S) he
    (activeLinear A b J S T) (activeConstant A b c T))
  rw [← sum_coe_sort (J \ S)]
  refine sum_congr rfl fun i _ => ?_
  rw [transitions, transitions, dif_pos i.property, dif_pos i.property,
    ← lower_column M hA b c i, ← upper_column M hA b c ht i]
  rfl

end Explicit

section Tables

open FacePaths

variable {κ σ τ R : Type*} [Fintype κ] [LinearOrder κ] [Semiring R]

/-- A completed matrix is represented by a list of labelled rows, each
of which is a list of labelled entries. Only the lists survive after each
operation. A lookup reads the lists and never invokes an operand. -/
abbrev Rows (κ R : Type*) := List (κ × List (κ × R))

@[noinline] def materialize (M : Matrix κ κ R) : Rows κ R :=
  let xs := (univ.sort (· ≤ ·))
  xs.map fun i => (i, xs.map fun j => (j, M i j))

def lookup (xs : Rows κ R) : Matrix κ κ R :=
  Matrix.of fun i j => (((xs.lookup i).getD []).lookup j).getD 0

theorem lookup_materialize (M : Matrix κ κ R) : lookup (materialize M) = M := by
  apply Matrix.ext
  intro i j
  simp only [lookup, materialize, Matrix.of_apply]
  rw [lookup_table (fun i => (univ.sort (· ≤ ·)).map fun j => (j, M i j)) i (by simp)]
  change (((univ.sort (· ≤ ·)).map fun j => (j, M i j)).lookup j).getD 0 = M i j
  rw [lookup_table (M i) j (by simp)]
  rfl

structure Stored (κ R : Type*) [Fintype κ] [LinearOrder κ] [Semiring R] where
  rows : Rows κ R
  canonical : materialize (lookup rows) = rows

/-- An entry lookup uses only the stored rows. -/
def Stored.read (x : Stored κ R) : Matrix κ κ R := lookup x.rows

def readEquiv : Stored κ R ≃ Matrix κ κ R where
  toFun := Stored.read
  invFun M := ⟨materialize M, by rw [lookup_materialize]⟩
  left_inv x := by
    have he : Function.Injective (Stored.rows (κ := κ) (R := R)) := by
      rintro ⟨a, _⟩ ⟨b, _⟩ hh
      simp only [Stored.mk.injEq]
      exact hh
    exact he x.canonical
  right_inv M := lookup_materialize M

instance : Semiring (Stored κ R) := readEquiv.semiring

def storeHom : Matrix κ κ R →+* Stored κ R := readEquiv.ringEquiv.symm.toRingHom

theorem read_store (M : Matrix κ κ R) : (storeHom M).read = M :=
  lookup_materialize M

variable [LinearOrder σ]

/-- The finite-ring traversal with explicit tables even at the internal nodes. -/
def tableRun (K h : ℕ) (w : Edges σ κ) (v : Vertices σ κ) (J : Finset σ) :=
  cube (fun A B i b => storeHom ((red K).mapMatrix (localEdge w h A B i b)))
       (fun B => storeHom ((red K).mapMatrix (localVertex v h B))) J

theorem tableRun_cost (K h : ℕ) (w : Edges σ κ) (v : Vertices σ κ) (J : Finset σ) :
    (tableRun K h w v J).work + 1 ≤ 2 ^ (5 * J.card + 2) ∧
    (tableRun K h w v J).stack ≤ 5 * J.card + 2 := cube_cost _ _ _

theorem tableRun_eq (K h : ℕ) (w : Edges σ κ) (v : Vertices σ κ) (J : Finset σ) :
    (tableRun K h w v J).val.read = (run K h w v J).val := by
  rw [← read_store (run K h w v J).val, run, cube_map]
  rfl

def tableValue [Fintype τ] (w : Edges σ κ) (v : Vertices σ κ) (J : Finset σ)
    (rows : τ → κ) (col : κ) (h D : ℕ) : Exact :=
  let u := h * (J.card + 1)
  let t := tableRun (bits D u) h w v J
  recover D u (D * (∑ i, t.val.read (rows i) col))

theorem tableValue_eq [Fintype τ] (w : Edges σ κ) (v : Vertices σ κ) (J : Finset σ)
    (rows : τ → κ) (col : κ) (h D : ℕ) :
    tableValue w v J rows col h D = evaluate w v J rows col h D := by
  simp only [tableValue, evaluate, tableRun_eq]

end Tables

section Calculation

open FaceMoments

variable {σ : Type*} [Fintype σ] [LinearOrder σ]

/-- Execute the matrix recurrence with a supplied common denominator. -/
def compute (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact) (Q N : ℕ) : Exact :=
  let M := N + Fintype.card σ
  let w := transitions M A b c univ
  let v := vertexColumn M A b c
  let D := Q ^ N * N.factorial * ((2*N+1).factorial) ^ (Fintype.card σ)
  tableValue w v univ (fun j : Fin (N+1) => (⟨j.val, by dsimp [M]; omega⟩ : Fin (M+1)))
    0 (scan w v univ).val D

open MeasureTheory

theorem compute_eq (A : Matrix σ σ Exact) (hA : A.IsSymm)
    (b : σ → Exact) (c : Exact) (Q N : ℕ) (hQ : 0 < Q) (g : MvPolynomial σ Whole)
    (hg : MvPolynomial.map whole g = MvPolynomial.C (Q:Exact) * polynomial A b c)
    (hsmall : ∀ x ∈ Set.Icc (0:σ → ℝ) 1, ‖taylor (polynomial A b c) N x‖ ≤ 2) :
    asComplex (compute A b c Q N) =
      ∫ x in Set.Icc (0:σ → ℝ) 1, taylor (polynomial A b c) N x := by
  let M := N + Fintype.card σ
  dsimp only [compute]
  rw [tableValue_eq]
  refine evaluate_taylor A b c Q N _ hQ g hg hsmall (transitions_correct M A hA b c univ)
    (fun B _ => (indexed_vertex M A b c univ B).symm) (scan_admissible _ _ _) _ _ ?_
  intro j
  rw [indexed_root, column, if_pos (by dsimp [M]; omega)]

end Calculation

section Entrypoint

open FaceMoments MvPolynomial MeasureTheory

variable {σ : Type*}

/-- The constant, linear and quadratic input coefficients. -/
def input (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact) :
    Option (σ ⊕ (σ × σ)) → Exact
  | none => c
  | some (.inl i) => b i
  | some (.inr (i,j)) => A i j

variable [Fintype σ]

def inputDen (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact) : ℕ :=
  ∏ i, (input A b c i).re.den * (input A b c i).im.den

theorem inputDen_pos (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact) :
    0 < inputDen A b c :=
  prod_pos fun _ _ => Nat.mul_pos (Rat.pos _) (Rat.pos _)

theorem inputDen_le {A : Matrix σ σ Exact} {b : σ → Exact} {c : Exact} {L : ℕ}
    (h : ∀ i, Fits L (input A b c i)) :
    inputDen A b c ≤ 2^(2 * L * (Fintype.card σ + Fintype.card σ * Fintype.card σ + 1)) := by
  calc
    _ ≤ ∏ _i : Option (σ ⊕ (σ × σ)), (2^L * 2^L : ℕ) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => Nat.mul_le_mul (h i).1 (h i).2
    _ = _ := by
      rw [prod_const, ← pow_add, ← pow_mul, two_mul, card_univ,
        Fintype.card_option, Fintype.card_sum, Fintype.card_prod]

theorem input_clears_of_dvd (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact)
    (Q : ℕ) (h : ∀ i, (input A b c i).re.den ∣ Q ∧ (input A b c i).im.den ∣ Q) :
    ∃ g : MvPolynomial σ Whole,
      MvPolynomial.map whole g = C (Q : Exact) * polynomial A b c := by
  let z (x : ℚ) : ℤ := x.num * (↑(Q / x.den) : ℤ)
  let a (x : Exact) : Whole := ⟨z x.re, z x.im⟩
  have he (i) : whole (a (input A b c i)) = (Q:Exact) * input A b c i := by
    ext <;> simp only [whole, onPair, a, z, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, Int.coe_castRingHom, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast,
      mul_zero, zero_mul, add_zero]
    · exact clear_rat (h i).1
    · exact clear_rat (h i).2
  have h₁ : whole (a c) = (Q:Exact) * c := he none
  have h₂ (i : σ) : whole (a (b i)) = (Q:Exact) * b i := he (.some (.inl i))
  have h₃ (i j : σ) : whole (a (A i j)) = (Q:Exact) * A i j := he (.some (.inr (i,j)))
  refine ⟨(∑ i, X i * ∑ j, C (a (A i j)) * X j) + (∑ i, C (a (b i)) * X i) +
    C (a c), ?_⟩
  simp only [map_add, map_sum, map_mul, map_X, map_C, h₁, h₂, h₃, polynomial,
    quad, lin, mul_add, mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · refine sum_congr rfl fun i _ => ?_
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc, mul_left_comm]
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc]

theorem inputDen_clears (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact) :
    ∃ g : MvPolynomial σ Whole,
      MvPolynomial.map whole g = C (inputDen A b c : Exact) * polynomial A b c := by
  apply input_clears_of_dvd
  intro i
  have hd : (input A b c i).re.den * (input A b c i).im.den ∣ inputDen A b c :=
    dvd_prod_of_mem (fun d => (input A b c d).re.den * (input A b c d).im.den) (mem_univ i)
  exact ⟨(dvd_mul_right _ _).trans hd, (dvd_mul_left _ _).trans hd⟩

variable [LinearOrder σ]

/-- The executable algorithm takes just the quadratic coefficients and
the Taylor degree. Symmetry and the uniform bound are proof conditions. -/
def computeTaylor (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact) (N : ℕ) : Exact :=
  compute A b c (inputDen A b c) N

/-- End-to-end identity for a single rational quadratic on the unit cube.
Only symmetry and a uniform bound on its Taylor sum are required. -/
theorem computeTaylor_eq (A : Matrix σ σ Exact) (hA : A.IsSymm) (b : σ → Exact)
    (c : Exact) (N : ℕ)
    (hsmall : ∀ x ∈ Set.Icc (0:σ → ℝ) 1, ‖taylor (polynomial A b c) N x‖ ≤ 2) :
    asComplex (computeTaylor A b c N) =
      ∫ x in Set.Icc (0:σ → ℝ) 1, taylor (polynomial A b c) N x := by
  obtain ⟨g, hg⟩ := inputDen_clears A b c
  exact compute_eq A hA b c _ N (inputDen_pos _ _ _) g hg hsmall

end Entrypoint

open FaceMoments

section MatricesPrec

variable {κ R : Type*} [Fintype κ] [LinearOrder κ] [Semiring R]

/-- Every retained table has exactly the prescribed number of labelled
rows and columns. No previous path products are stored with its entries. -/
theorem Stored.size (x : Stored κ R) :
    x.rows.length = Fintype.card κ ∧
    ∀ row ∈ x.rows, row.2.length = Fintype.card κ := by
  rw [← x.canonical]
  simp [materialize]

theorem Stored.entries (x : Stored κ R) :
    (x.rows.map (fun row => row.2.length)).sum = (Fintype.card κ)^2 := by
  rw [← x.canonical]
  simp [materialize, sq, Function.comp_def]

end MatricesPrec

section PrecisionExec

variable {σ : Type*} [Fintype σ] [LinearOrder σ]

/-- The bound for the modulus actually selected by computeTaylor,
given bounds for individual local entries. -/
theorem compute_bits_le (A : Matrix σ σ Exact) (b : σ → Exact) (c : Exact) (N L H : ℕ)
    (hin : ∀ i, Fits L (input A b c i))
    (hw : ∀ S ⊆ univ, ∀ T ⊆ S, ∀ i ∈ univ \ S, ∀ t r k,
      Fits H (transitions (N + Fintype.card σ) A b c univ S T i t r k))
    (hv : ∀ T ⊆ univ, ∀ r, Fits H (vertexColumn (N + Fintype.card σ) A b c T r)) :
    let s := Fintype.card σ
    let D := denominator (inputDen A b c) N s
    let w := transitions (N + s) A b c univ
    let v := vertexColumn (N + s) A b c
    bits D ((scan w v univ).val * (s+1)) ≤
      H * (s+1) + (2*L*(s+s*s+1)*N + N*N + (2*N+1)*(2*N+1)*s) + 4 := by
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_right _ (scan_le hw hv)) (denominator_bits (inputDen_le hin))) _

end PrecisionExec

/-- Repeat the one-dimensional tests with all steps, including witness
selection and denominator construction, performed by the algorithm. -/
private def checkSample (lin : Bool) : ℚ × ℚ :=
  let a : Exact := ⟨-1/2, 1/3⟩
  let A : Matrix (Fin 1) (Fin 1) Exact := fun _ _ => if lin then 0 else a
  let b : Fin 1 → Exact := fun _ => if lin then a else 0
  let y := computeTaylor A b 0 3
  (y.re, y.im)
#guard checkSample true == (1339/1728, 311/2592)
#guard checkSample false == (95/112, 1879/22680)

/-- Two-variable tests cover pivot exchange for x y, a rank-one translated
square (x+y+1)²/8, and the rank-one kernel case (x+y)²/4+(x-y)/2. -/
private def twoVariable (caseNo : ℕ) : ℚ × ℚ :=
  let A : Matrix (Fin 2) (Fin 2) Exact := match caseNo with
    | 0 => fun i j => if i = j then 0 else ⟨1/2, 0⟩
    | 1 => fun _ _ => ⟨1/8, 0⟩
    | _ => fun _ _ => ⟨1/4, 0⟩
  let b : Fin 2 → Exact := match caseNo with
    | 0 => fun _ => 0
    | 1 => fun _ => ⟨1/4, 0⟩
    | _ => fun i => if i = 0 then ⟨1/2, 0⟩ else ⟨-1/2, 0⟩
  let c : Exact := if caseNo = 1 then ⟨1/8,0⟩ else 0
  let y := computeTaylor A b c (if caseNo = 2 then 1 else 2)
  (y.re, y.im)

#guard twoVariable 0 == (47/36, 0)
#guard twoVariable 1 == (3221/1920, 0)
#guard twoVariable 2 == (31/24, 0)

end ModularIntegral

-- Checks on public declarations.
