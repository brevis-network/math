import BinaryLog.Recovery
import BinaryLog.Instantiate
import BinaryLog.Encode

/-!
# Correctness of the binary common-power reduction with a fixed table

The table can be selected before the input field presentation or either
element is known. Its values are integer exponents. The online solver uses
only these values and the public field parameters, not the element used to
certify the table.

The final theorem is a mathematical correctness statement and a count of
table bits. It contains no claim that the table can be computed in polynomial
time. Linear solves, and the choice of a field model, are specified
mathematically.
-/

noncomputable section

namespace BinaryLog

/-- A negative result rules out every exponent. A positive result gives the
least nonnegative exponent even for a non-generator. -/
def Correct {H : Type*} [Monoid H] (g h : H) (answer : Option ℕ) : Prop :=
  match answer with
  | none => ¬∃ x : ℕ, g ^ x = h
  | some x => g ^ x = h ∧ ∀ y : ℕ, g ^ y = h → x ≤ y

theorem correct_map {L K : Type*} [Field L] [Field K] (f : L →+* K)
    (g h : L) (r : Option ℕ) : Correct (f g) (f h) r ↔ Correct g h r := by
  cases r <;> simp only [Correct, ← map_pow, f.injective.eq_iff]

namespace Pipeline

variable {K I F : Type*} [Field K] [Field I] [Fintype I] [Field F]
variable {k q d n : ℕ}

/-- Raising to this power projects to the smaller multiplicative group. -/
def normPower (q d n : ℕ) := (q ^ d - 1) / (2 ^ n - 1)

/-- The certificate can be checked by ordinary exponentiation. -/
def Check (A : Data k d F I K) (q n : ℕ) (γ : K) (logs : I → ℕ) : Prop :=
  γ ^ (2 ^ n - 1) = 1 ∧
  (∀ i, γ ^ logs i = normBase q A.e A.α i ^ normPower q d n) ∧
  (∀ i, logs i < 2 ^ n - 1)

variable [Fintype F] [DecidableEq I] [DecidableEq (I → K)]

/-- Evaluate the solver from public data and the fixed table. -/
def online (A : Data k d F I K) (q n : ℕ) (logs : I → ℕ) (g h : K) : Option ℕ :=
  solveWithAdvice (normBase q A.e A.α) (answers A q)
    (2 ^ n - 1) (normPower q d n) logs g h

variable {A : Data k d F I K}

omit [Fintype F] [DecidableEq I] [DecidableEq (I → K)] in
theorem Sound.norm_mul (h : Sound q A) (b : Size.Bounds n k d) :
    normPower q d n * (2 ^ n - 1) = q ^ d - 1 := by
  rw [normPower, h.hq, Nat.div_mul_cancel b.hdvd]

omit [Fintype F] [DecidableEq I] [DecidableEq (I → K)] in
theorem Sound.norm_pos (h : Sound q A) (b : Size.Bounds n k d) :
    0 < normPower q d n :=
  Nat.pos_of_mul_pos_right ((h.norm_mul b).symm ▸ h.group_pos)

variable [CharP K 2] [PerfectRing K 2]

omit [DecidableEq (I → K)] in
/-- The power equations certify the order of the table base. -/
theorem Sound.certifies_order (h : Sound q A) (b : Size.Bounds n k d)
    {γ : K} {logs : I → ℕ} (hc : Check A q n γ logs) :
    orderOf γ = 2 ^ n - 1 := by
  let _ : NeZero (q ^ d - 1) := ⟨h.group_pos.ne'⟩
  exact normLog_certificate _ h.exponent h.injective (h.norm_mul b) (h.norm_pos b)
    γ hc.1 logs hc.2.1

/-- Every passing table suffices for every pair in the smaller group. -/
theorem Sound.online_correct (hs : Sound q A) (b : Size.Bounds n k d)
    {γ : K} {logs : I → ℕ} (hc : Check A q n γ logs)
    (g h : K) (hg : g ^ (2 ^ n - 1) = 1) (hh : h ^ (2 ^ n - 1) = 1) :
    Correct g h (online A q n logs g h) := by
  let _ : NeZero (q ^ d - 1) := ⟨hs.group_pos.ne'⟩
  let _ : NeZero (2 ^ n - 1) := ⟨b.hM.ne'⟩
  exact solveWithAdvice_correct _ hs.groupOdd hs.exponent (answers A q) (short A q)
    hs.covers (hs.norm_mul b) (hs.norm_pos b) γ hc.1 logs hc.2.1 g h hg hh

/-- The same answer works in any presentation of the input field and for
any embedding into the chosen auxiliary field. -/
theorem Sound.embedding_correct (hs : Sound q A) (b : Size.Bounds n k d)
    {γ : K} {logs : I → ℕ} (hc : Check A q n γ logs)
    {L : Type*} [Field L] [Fintype L] (hL : Fintype.card L = 2 ^ n)
    (f : L →+* K) (g h : L) (hg : g ≠ 0) (hh : h ≠ 0) :
    Correct g h (online A q n logs (f g) (f h)) := by
  have he (x : L) (hx : x ≠ 0) : f x ^ (2 ^ n - 1) = 1 := by
    rw [← hL, ← map_pow, FiniteField.pow_card_sub_one_eq_one _ hx, map_one]
  exact (correct_map f g h _).mp (hs.online_correct b hc _ _ (he g hg) (he h hh))

omit [PerfectRing K 2] [Fintype F] [DecidableEq I] [DecidableEq (I → K)] in
/-- Existence of a passing certificate. This statement does not bound
the work needed to produce one. -/
theorem Sound.exists_table [Fintype K] (hs : Sound q A) (b : Size.Bounds n k d)
    (hcard : Fintype.card K = q ^ d) :
    ∃ γ : K, ∃ logs : I → ℕ, Check A q n γ logs := by
  have hp : 1 ≤ q ^ d := by have := hs.group_pos; omega
  exact Model.exists_norm_logs _ (hcard.trans (Nat.sub_add_cancel hp).symm)
    (hs.norm_mul b) hs.exponent

end Pipeline

namespace Advice

open Pipeline
open scoped Classical

universe u

abbrev RadixField (k : ℕ) := GaloisField 2 k
abbrev Index (k : ℕ) := GaloisField 2 (k * 2)
abbrev Ambient (k d : ℕ) := GaloisField 2 (k * d)
abbrev Public (k d : ℕ) := Data k d (RadixField k) (Index k) (Ambient k d)
abbrev Bits (n k : ℕ) := Fin ((2 ^ k) ^ 2 * n) → Bool

local instance (r : ℕ) : Fintype (GaloisField 2 r) := Fintype.ofFinite _

variable {n k d : ℕ}

/-- Decode the table in the fixed ordering and embed the two input elements. -/
def solve (A : Public k d) (e : Index k ≃ Fin ((2 ^ k) ^ 2)) (code : Bits n k)
    {L : Type*} [Field L] (f : L →+* Ambient k d) (g h : L) : Option ℕ :=
  online A (2 ^ k) n (Encode.decode e n code) (f g) (f h)

/-- Every input field of the specified size admits an embedding. Whichever
embedding is used, the same code must solve all valid pairs in that field. -/
def Solves (A : Public k d) (e : Index k ≃ Fin ((2 ^ k) ^ 2)) (code : Bits n k) : Prop :=
  ∀ (L : Type u) [Field L] [CharP L 2] [Fintype L], Fintype.card L = 2 ^ n →
    Nonempty (L →+* Ambient k d) ∧
    ∀ (f : L →+* Ambient k d) (g h : L), g ≠ 0 → h ≠ 0 → Correct g h (solve A e code f g h)

/-- This theorem permits any valid public model and any fixed enumeration
of its sampling field. -/
theorem checked (b : Size.Bounds n k d) {A : Public k d} (hs : Sound (2 ^ k) A)
    {e : Index k ≃ Fin ((2 ^ k) ^ 2)} {code : Bits n k} {γ : Ambient k d}
    (hc : Check A (2 ^ k) n γ (Encode.decode e n code)) : Solves.{u} A e code := by
  intro L instL instChar instFin hL
  exact ⟨Model.exists_embedding n k d b.hk b.hd b.hdiv hL,
    hs.embedding_correct b hc hL⟩

/-- The bit string and its verifying base depend only on the public model
and the fixed enumeration, independently of every input element. -/
theorem exists_code (b : Size.Bounds n k d) (A : Public k d) (hs : Sound (2 ^ k) A)
    (e : Index k ≃ Fin ((2 ^ k) ^ 2)) :
    ∃ code : Bits n k, ∃ γ : Ambient k d,
      Check A (2 ^ k) n γ (Encode.decode e n code) ∧
      orderOf γ = 2 ^ n - 1 ∧ Solves.{u} A e code := by
  have hcard : Fintype.card (Ambient k d) = (2 ^ k) ^ d := by
    rw [← Nat.card_eq_fintype_card, Model.ambient_card b]
  obtain ⟨γ,logs,hc⟩ := hs.exists_table b hcard
  obtain ⟨code,he,_⟩ := (Encode.advice b e logs hc.2.2).2
  have hv : Check A (2 ^ k) n γ (Encode.decode e n code) := he.symm ▸ hc
  exact ⟨code, γ, hv, hs.certifies_order b hc, checked b hs hv⟩

/-- For each dimension `n ≥ 2`, there is a single table of at most
`4194304 * n^5` bits serving all inputs of that dimension. The numerical
bound counts just the table, with the field model and enumeration public. -/
theorem fixed_degree (n : ℕ) (hn : 2 ≤ n) :
    ∃ k d : ℕ, Size.Bounds n k d ∧ d = 2 * n ∧
      (2 ^ k) ^ 2 * n ≤ 4194304 * n ^ 5 ∧
      ∃ A : Public k d, Sound (2 ^ k) A ∧
      ∃ e : Index k ≃ Fin ((2 ^ k) ^ 2), ∃ code : Bits n k, ∃ γ : Ambient k d,
        Check A (2 ^ k) n γ (Encode.decode e n code) ∧
        orderOf γ = 2 ^ n - 1 ∧ Solves.{u} A e code := by
  have b := Size.bounds hn
  obtain ⟨A,hs⟩ := Model.exists_sound b
  let e := Fintype.equivFinOfCardEq hs.card
  exact ⟨_, _, b, rfl, b.hbits, A, hs, e, exists_code b A hs e⟩

/-- The only nonzero element of the field of size two is the identity. -/
theorem degree_one {L : Type*} [Field L] [Fintype L] (hL : Fintype.card L = 2)
    (g h : L) (_hg : g ≠ 0) (hh : h ≠ 0) : Correct g h (some 0) := by
  have hne := FiniteField.pow_card_sub_one_eq_one h hh
  simp only [hL, Nat.reduceSub, pow_one] at hne
  exact ⟨(pow_zero g).trans hne.symm, fun _ _ => Nat.zero_le _⟩

end Advice

end BinaryLog
