import BinaryKummer.Family
import BinaryKummer.FamilyProjection

/-!
# The Kummer family from two separately normalized coordinate vectors

The first input consists of linear coordinates in the large field,
projected to order `m`. The second consists of sample coordinates
projected to the complementary order `S` directly in the target field.
Their common bases are proof witnesses only. A simultaneous unit
rescaling of either vector is allowed by `Coordinates.scale`.
-/

namespace BinaryKummer.Family

open BinaryLog BinaryLog.Pipeline

variable {a s q b j m S : ℕ} {I L K F : Type*} [Field I] [Field L] [Field K] [Field F]
variable [Fintype L] [DecidableEq L]

/-- Compute the full table of exponents for the smaller field. -/
def projectedTable (s q b j : ℕ) (e : I →+* L) (ω : L) (hcop : m.Coprime S)
    (v : L → ZMod m) (u : I → ZMod S) (y : I) : ℕ :=
  glue (cut s q b) hcop (normCoords s (shiftCoords q j e ω v) y) (u y)

variable [Fintype I] [CharP K 2] [CharP L 2]

theorem projectedTable_correct (p : Parameters a s q b j)
    (hI : Fintype.card I = q) (hL : Fintype.card L = q^2)
    {e : I →+* L} {f : L →+* K} {θ : K} {ω : L} (t : Pair q θ (f ω))
    (hsplit : small s b = S*m) (hcop : m.Coprime S) (hc : m.Coprime (q^2-1))
    {v : L → ZMod m} {u : I → ZMod S}
    (hv : Coordinates v (fun w => (θ + f w)^(big q / m)))
    (hu : Coordinates u (fun y => normBase s (f.comp e) (beta q j θ (f ω))⁻¹ y ^ m))
    (hx : ∀ y, normBase s (f.comp e) (beta q j θ (f ω))⁻¹ y ^ small s b = 1) :
    ∃ γ : K, γ ^ small s b = 1 ∧
      (∀ y, γ ^ projectedTable s q b j e ω hcop v u y =
        normBase s (f.comp e) (beta q j θ (f ω))⁻¹ y) ∧
      ∀ y, projectedTable s q b j e ω hcop v u y < small s b := by
  have hp : 0 < S*m := hsplit ▸ p.small_pos
  have hm := Nat.pos_of_mul_pos_left hp
  have hS := Nat.pos_of_mul_pos_right hp
  let _ : NeZero m := ⟨hm.ne'⟩
  have hcB := p.cut_coprime (hsplit.symm ▸ dvd_mul_left _ _) hc
  obtain ⟨ρ,hρ,hr⟩ := hv.transfer p hI hL e t hsplit hc
  obtain ⟨σ,hσ,hs⟩ := hu
  have hM : small s b = m*S := hsplit.trans (Nat.mul_comm _ _)
  rw [hM] at hx ⊢
  exact ⟨ρ*σ, glue_period hρ hσ, fun y => glue_correct hm hS hcop hcB hρ hσ
    (hx y) (hr y) (hs y), fun _ => glue_lt hm hS hcop _ _⟩

variable [Fintype F] [DecidableEq I] [DecidableEq K]

/-- Solve by computing the two orbits and the combined table. -/
noncomputable def solveProjected (p : Parameters a s q b j)
    (e : I →+* L) (f : L →+* K) (θ : K) (ω : L) (hcop : m.Coprime S)
    (v : L → ZMod m) (u : I → ZMod S)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (g h : K) : Option ℕ :=
  match prepareData p (f.comp e) (beta q j θ (f ω))⁻¹ enc idx with
  | none => none
  | some A =>
    solveWithAdvice (normBase s A.e A.α) (answers A s) (small s b) 1
      (projectedTable s q b j e ω hcop v u) g h

variable [PerfectRing K 2]

/-- Correctness on the group of order `s^(4*b)-1`. -/
theorem solveProjected_correct (p : Parameters a s q b j)
    (hL : Fintype.card L = q^2)
    {e : I →+* L} {f : L →+* K} {θ : K} {ω : L} (t : Pair q θ (f ω))
    (hsplit : small s b = S*m) (hcop : m.Coprime S) (hc : m.Coprime (q^2-1))
    {v : L → ZMod m} {u : I → ZMod S}
    (hv : Coordinates v (fun w => (θ + f w)^(big q / m)))
    (hu : Coordinates u (fun y => normBase s (f.comp e) (beta q j θ (f ω))⁻¹ y ^ m))
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2))
    (g h : K) (hg : g^(small s b) = 1) (hh : h^(small s b) = 1) :
    Correct g h (solveProjected p e f θ ω hcop v u enc idx g h) := by
  obtain ⟨A,hprepare,hA,he,hα⟩ := prepareData_sound p (f.comp e) t enc idx
  have hI : Fintype.card I = q := by
    rw [p.hq,p.hs]
    exact (Fintype.card_congr idx).trans (Fintype.card_fin _)
  have hx (y : I) : normBase s (f.comp e) (beta q j θ (f ω))⁻¹ y ^ small s b = 1 := by
    rw [← he,← hα]
    exact hA.exponent y
  obtain ⟨γ,hγ,hlog,_⟩ := projectedTable_correct p hI hL t hsplit hcop hc hv hu hx
  let _ : NeZero (s^(4*b)-1) := ⟨p.small_pos.ne'⟩
  let _ : NeZero (small s b) := ⟨p.small_pos.ne'⟩
  rw [solveProjected,hprepare]
  exact solveWithAdvice_correct _ hA.groupOdd hA.exponent _ (short A s) hA.covers
    (one_mul (small s b)) (by decide : 0 < 1) _ hγ _
    (fun y => by rw [he,hα,pow_one]; exact hlog y) g h hg hh

/-- Every embedded input of degree dividing `4*a*b` is covered. -/
theorem solveProjected_embedded (p : Parameters a s q b j)
    (hL : Fintype.card L = q^2)
    {e : I →+* L} {f : L →+* K} {θ : K} {ω : L} (t : Pair q θ (f ω))
    (hsplit : small s b = S*m) (hcop : m.Coprime S) (hc : m.Coprime (q^2-1))
    {v : L → ZMod m} {u : I → ZMod S}
    (hv : Coordinates v (fun w => (θ + f w)^(big q / m)))
    (hu : Coordinates u (fun y => normBase s (f.comp e) (beta q j θ (f ω))⁻¹ y ^ m))
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2))
    {n : ℕ} (hn : n ∣ 4*a*b)
    {E : Type*} [Field E] [Fintype E] (hE : Fintype.card E = 2^n)
    (fE : E →+* K) (g h : E) (hg : g ≠ 0) (hh : h ≠ 0) :
    Correct g h (solveProjected p e f θ ω hcop v u enc idx (fE g) (fE h)) :=
  (correct_map fE g h _).mp (solveProjected_correct p hL t hsplit hcop hc hv hu enc idx _ _
    (input_period p hn hE fE hg) (input_period p hn hE fE hh))

end BinaryKummer.Family
