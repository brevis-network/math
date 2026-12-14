import BinaryHermite.NormalizeBasic
import BinaryHermite.Primitive
import BinaryHecke.Verify
import BinaryKummer.Projection

/-!
# From Hermite power recovery to arbitrary discrete logarithms

The decoder accepts an unknown nonzero scalar multiplying all powers.
Consequently a table for the unscaled shifts `α + z` is sufficient when
its decoder parameter is `α⁻¹`. The logarithms of the norms are completed
by small prime-power digit computations. Raising an input to these logs
gives the decoder a multiple of the desired exponent by the norm exponent.
Integer division is exact before any modular congruence is solved.
-/

namespace BinaryHermite.Normalize

open BinaryLog BinaryKummer

variable {K : Type*} [Field K] {Ω : Finset K} {α β : K}
  {N M S L B : ℕ} {recover : (K → K) → ℕ}

/-- Sample bases after projecting by the norm exponent. -/
def bases (Ω : Finset K) (α : K) (B : ℕ) (i : Ω) : K := (α + i.val)^B

theorem shift_eq (hα : α ≠ 0) (z : K) : α * (1 + α⁻¹*z) = α + z := by
  rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]

/-- Generation in the ambient group follows from exponent separation
alone. This uses no assertion about the orders of individual samples. -/
theorem faithful (hs : Separates Ω α⁻¹ N) (hα : α ≠ 0) (hN : 0 < N)
    (ha : ∀ z ∈ Ω, (α+z)^N = 1) :
    PrimePower.Faithful (fun i : Ω => α + i.val) N := by
  intro t ht
  apply Nat.dvd_of_mod_eq_zero
  apply hs _ (Nat.mod_lt t hN) 0 hN (α^(t%N)) 1 (pow_ne_zero _ hα) one_ne_zero
  intro z hz
  rw [← mul_pow, shift_eq hα, pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (ha z hz),
    pow_zero, one_mul]
  exact ht ⟨z,hz⟩

/-- Projecting the faithful family preserves its joint order. -/
theorem bases_faithful (hs : Separates Ω α⁻¹ N) (hα : α ≠ 0)
    (ha : ∀ z ∈ Ω, (α+z)^N = 1) (hM : 0 < M) (hB : 0 < B) (hBN : B*M=N) :
    PrimePower.Faithful (bases Ω α B) M := by
  have hN : 0 < N := hBN ▸ Nat.mul_pos hB hM
  intro t ht
  have hd : N ∣ B*t := faithful hs hα hN ha _ (fun i => by rw [pow_mul]; exact ht i)
  rw [← hBN] at hd
  exact Nat.dvd_of_mul_dvd_mul_left hB hd

theorem bases_period (ha : ∀ z ∈ Ω, (α+z)^N = 1) (hBN : B*M=N) (i : Ω) :
    bases Ω α B i ^ M = 1 := by
  rw [bases, ← pow_mul, hBN]
  exact ha _ i.property

variable [DecidableEq K]

/-- The samples sent to the decoder are the powers of the input number.
Their values off the given finite set are irrelevant. -/
def input (Ω : Finset K) (logs : Ω → ℕ) (x z : K) :=
  if hz : z ∈ Ω then x ^ logs ⟨z,hz⟩ else 0

/-- The quotient by the norm exponent recovers the smaller exponent. -/
def relativeLog (Ω : Finset K) (recover : (K → K) → ℕ) (B : ℕ) (logs : Ω → ℕ) (x : K) :=
  recover (input Ω logs x) / B

theorem input_spec {γ : K} {logs : Ω → ℕ} (hα : α ≠ 0)
    (hlogs : ∀ i, γ ^ logs i = bases Ω α B i) (x : ℕ) :
    ∀ z ∈ Ω, input Ω logs (γ^x) z = α^(B*x) * (1 + α⁻¹*z)^(B*x) := by
  intro z hz
  rw [input, dif_pos hz, pow_right_comm, hlogs, bases, ← pow_mul,
    ← mul_pow, shift_eq hα]

theorem relativeLog_correct (hrec : RecoverSpec Ω α⁻¹ N recover) (hα : α ≠ 0)
    (hB : 0 < B) (hBN : B*M=N) {γ : K} {logs : Ω → ℕ}
    (hlogs : ∀ i, γ ^ logs i = bases Ω α B i) {x : ℕ} (hx : x < M) :
    relativeLog Ω recover B logs (γ^x) = x := by
  have hlt : B*x < N := hBN ▸ Nat.mul_lt_mul_of_pos_left hx hB
  rw [relativeLog, hrec _ hlt _ (pow_ne_zero _ hα) _ (input_spec hα hlogs x),
    Nat.mul_div_cancel_left _ hB]

theorem relativeLog_pow [NeZero M] (hrec : RecoverSpec Ω α⁻¹ N recover) (hα : α ≠ 0)
    (hB : 0 < B) (hBN : B*M=N) {γ : K} {logs : Ω → ℕ} (hγ : orderOf γ = M)
    (hlogs : ∀ i, γ ^ logs i = bases Ω α B i) {x : K} (hx : x ^ M = 1) :
    γ ^ relativeLog Ω recover B logs x = x := by
  obtain ⟨a,ha,rfl⟩ := (IsPrimitiveRoot.iff_orderOf.mpr hγ).eq_pow_of_pow_eq_one hx
  rw [relativeLog_correct hrec hα hB hBN hlogs ha]

/-- Complete the logarithm table once, use it for both arguments, and
solve the final congruence in the smaller multiplicative group. -/
def solve (Ω : Finset K) (α : K) (recover : (K → K) → ℕ) (B : ℕ)
    (hc : S.Coprime L) (t : Ω → ℕ) (fac : PrimePower.Factors S)
    (is : List Ω) (x y : K) : Option ℕ :=
  let logs := BinaryHecke.Normalize.complete (bases Ω α B) hc t fac is
  solveLinear (S*L) (relativeLog Ω recover B logs x) (relativeLog Ω recover B logs y)

/-- Check the large component before processing the input. -/
def verify (Ω : Finset K) (α : K) (B S L : ℕ) (t : Ω → ℕ) (is : List Ω) : Bool :=
  BinaryHecke.Normalize.checkLarge (bases Ω α B) S L is t

theorem verify_iff (hs : Separates Ω α⁻¹ N) (hα : α ≠ 0)
    (ha : ∀ z ∈ Ω, (α+z)^N = 1) (hM : 0 < S*L) (hB : 0 < B)
    (hBN : B*(S*L)=N) (t : Ω → ℕ) (is : List Ω) (cover : ∀ i, i ∈ is) :
    verify Ω α B S L t is = true ↔
      ∃ g : K, orderOf g = L ∧ ∀ i, g ^ t i = bases Ω α B i ^ S :=
  BinaryHecke.Normalize.checkLarge_iff _ hM is cover t
    (bases_faithful hs hα ha hM hB hBN)

/-- The unknown large-component generator need only exist. The actual
computation uses the supplied coordinates and the small-prime factors. -/
theorem solve_correct (hrec : RecoverSpec Ω α⁻¹ N recover) (hα : α ≠ 0)
    (ha : ∀ z ∈ Ω, (α+z)^N = 1) (hM : 0 < S*L) (hc : S.Coprime L)
    (hB : 0 < B) (hBN : B*(S*L)=N) (t : Ω → ℕ)
    (ht : ∃ g : K, orderOf g = L ∧ ∀ i, g ^ t i = bases Ω α B i ^ S)
    (fac : PrimePower.Factors S) (is : List Ω) (cover : ∀ i, i ∈ is)
    (x y : K) (hx : x^(S*L)=1) (hy : y^(S*L)=1) :
    Correct x y (solve Ω α recover B hc t fac is x y) := by
  let _ : NeZero (S*L) := ⟨hM.ne'⟩
  have hf := bases_faithful hrec.separates hα ha hM hB hBN
  obtain ⟨hγ,hlogs⟩ := BinaryHecke.Normalize.complete_spec (bases Ω α B) hM hc t ht
    fac is cover (bases_period ha hBN) hf
  exact solve_from_two_logs hM hγ
    (relativeLog_pow hrec hα hB hBN hγ (fun i => (hlogs i).1) hx)
    (relativeLog_pow hrec hα hB hBN hγ (fun i => (hlogs i).1) hy)

variable [Fintype K] {G : Type*} [Field G] [Fintype G]

omit [DecidableEq K] in
theorem periods (hn : ∀ z ∈ Ω, α+z ≠ 0) (hK : Fintype.card K - 1 = N) :
    ∀ z ∈ Ω, (α+z)^N = 1 := by
  intro z hz
  rw [← hK]
  exact FiniteField.pow_card_sub_one_eq_one _ (hn z hz)

/-- The underlying field is allowed to have any representation and the
input base need not generate its entire multiplicative group. -/
theorem solve_embedded (hrec : RecoverSpec Ω α⁻¹ N recover) (hα : α ≠ 0)
    (hn : ∀ z ∈ Ω, α+z ≠ 0) (hK : Fintype.card K - 1 = N)
    (hM : S*L=M) (hc : S.Coprime L) (hB : 0 < B) (hBN : B*M=N) (t : Ω → ℕ)
    (ht : ∃ g : K, orderOf g = L ∧ ∀ i, g ^ t i = bases Ω α B i ^ S)
    (fac : PrimePower.Factors S) (is : List Ω) (cover : ∀ i, i ∈ is)
    (hG : Fintype.card G - 1 = M) (f : G →+* K) (x y : G)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    Correct x y (solve Ω α recover B hc t fac is (f x) (f y)) := by
  subst M
  have hpos : 0 < S*L := hG ▸ Nat.sub_pos_of_lt Fintype.one_lt_card
  have he (z : G) (hz : z ≠ 0) : f z ^ (S*L) = 1 := by
    rw [← hG, ← map_pow, FiniteField.pow_card_sub_one_eq_one _ hz, map_one]
  exact (correct_map f x y _).mp
    (solve_correct hrec hα (periods hn hK) hpos hc hB hBN t ht fac is cover _ _
      (he x hx) (he y hy))

/-- Successful verification is itself enough to certify the computation,
with no reference to the origin of the table. -/
theorem solve_verified (hrec : RecoverSpec Ω α⁻¹ N recover) (hα : α ≠ 0)
    (hn : ∀ z ∈ Ω, α+z ≠ 0) (hK : Fintype.card K - 1 = N)
    (hM : S*L=M) (hc : S.Coprime L) (hB : 0 < B) (hBN : B*M=N) (t : Ω → ℕ)
    (fac : PrimePower.Factors S) (is : List Ω) (cover : ∀ i, i ∈ is)
    (ht : verify Ω α B S L t is = true)
    (hG : Fintype.card G - 1 = M) (f : G →+* K) (x y : G)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    Correct x y (solve Ω α recover B hc t fac is (f x) (f y)) := by
  have hpos : 0 < S*L := by rw [hM, ← hG]; exact Nat.sub_pos_of_lt Fintype.one_lt_card
  have hpow := (verify_iff hrec.separates hα (periods hn hK) hpos hB
    (by rw [hM,hBN]) t is cover).mp ht
  exact solve_embedded hrec hα hn hK hM hc hB hBN t hpow fac is cover hG f x y hx hy

/-- Restrict the ambient table to the selected anti-rational points. -/
def large {E : Type*} (Ω : Finset K) (sample : K → E) (log : E → ZMod L) (i : Ω) : ℕ :=
  (log (sample i.val)).val

variable {E : Type*}

omit [DecidableEq K] [Fintype K] in
/-- The common unit is absorbed into one choice of generator, even if
the supplied logarithms are not normalized at a known primitive element. -/
theorem large_spec (W : Projection K N L) (sample : K → E) (log : E → ZMod L)
    (hn : ∀ z ∈ Ω, α+z ≠ 0) (hM : 0 < S*L) (hBN : B*(S*L)=N)
    (ht : ∃ u : ZMod L, IsUnit u ∧ ∀ z ∈ Ω, log (sample z) = u * W.log (α+z)) :
    ∃ g : K, orderOf g = L ∧ ∀ i, g ^ large Ω sample log i = bases Ω α B i ^ S := by
  have hL := Nat.pos_of_mul_pos_left hM
  let _ : NeZero L := ⟨hL.ne'⟩
  have hpow : N / L = B*S := by rw [← hBN, ← Nat.mul_assoc, Nat.mul_div_cancel _ hL]
  obtain ⟨u,hu,ht⟩ := ht
  obtain ⟨g,hg,hscale⟩ := Primitive.unit_rescale W.γ W.order u hu
  refine ⟨g,hg,fun i => ?_⟩
  rw [large, ht _ i.property, hscale, W.value _ (hn _ i.property), hpow, pow_mul, bases]

omit [DecidableEq K] in
/-- Faithfulness makes the projected sample coordinates primitive, so
any linear readout producing them is primitive on its source as well. -/
theorem large_primitive (hrec : RecoverSpec Ω α⁻¹ N recover) (hα : α ≠ 0)
    (hn : ∀ z ∈ Ω, α+z ≠ 0) (hK : Fintype.card K - 1 = N)
    (hM : 0 < S*L) (hB : 0 < B) (hBN : B*(S*L)=N)
    (W : Projection K N L) (sample : K → E) (log : E → ZMod L)
    (ht : ∃ u : ZMod L, IsUnit u ∧ ∀ z ∈ Ω, log (sample z) = u * W.log (α+z)) :
    Presentation.Primitive (fun i : Ω => log (sample i.val)) := by
  have hf := bases_faithful hrec.separates hα (periods hn hK) hM hB hBN
  obtain ⟨g,hg,he⟩ := large_spec W sample log hn hM hBN ht
  exact Primitive.power_primitive hM hf (show g^L = 1 from hg ▸ pow_orderOf_eq_one g) he

/-- The power certificate and the final discrete-log conclusion for
one relative table. No choice of primitive element is given to `solve`. -/
theorem solve_relative (hrec : RecoverSpec Ω α⁻¹ N recover) (hα : α ≠ 0)
    (hn : ∀ z ∈ Ω, α+z ≠ 0) (hK : Fintype.card K - 1 = N)
    (hM : S*L=M) (hc : S.Coprime L) (hB : 0 < B) (hBN : B*M=N)
    (W : Projection K N L) (sample : K → E) (log : E → ZMod L)
    (ht : ∃ u : ZMod L, IsUnit u ∧ ∀ z ∈ Ω, log (sample z) = u * W.log (α+z))
    (fac : PrimePower.Factors S) (is : List Ω) (cover : ∀ i, i ∈ is)
    (hG : Fintype.card G - 1 = M) (f : G →+* K) (x y : G)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    verify Ω α B S L (large Ω sample log) is = true ∧
      Correct x y (solve Ω α recover B hc (large Ω sample log) fac is (f x) (f y)) := by
  have hpos : 0 < S*L := by rw [hM, ← hG]; exact Nat.sub_pos_of_lt Fintype.one_lt_card
  have horder : B*(S*L) = N := by rw [hM,hBN]
  have hpow := large_spec W sample log hn hpos horder ht
  exact ⟨(verify_iff hrec.separates hα (periods hn hK) hpos hB horder _ is cover).mpr hpow,
    solve_embedded hrec hα hn hK hM hc hB hBN _ hpow fac is cover hG f x y hx hy⟩

end BinaryHermite.Normalize
