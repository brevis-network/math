import BinaryKummer.FamilyProjected
import BinaryLog.PrimePower

/-!
# Computing the small-prime coordinates on the Kummer family

The factorization passed here concerns only the complementary part
`S` of the subfield order. Each digit search takes place in a subgroup of
prime order, and every projected generator is chosen from the sample list.
-/

namespace BinaryKummer.Family

open BinaryLog BinaryLog.Pipeline

variable {a s q b j m S : ℕ} {I L K F : Type*} [Field I] [Field L] [Field K] [Field F]
variable [DecidableEq K]

/-- The complementary table obtained by prime-power digit searches. -/
def smoothTable {N : ℕ} (s b : ℕ) (e : I →+* K) (x : K)
    (fac : PrimePower.Factors S) (idx : I ≃ Fin N) (y : I) : ZMod S :=
  ↑(PrimePower.table (normBase s e x) (small s b) S fac (Search.elements idx) y)

variable [Fintype I] [Fintype F] [CharP K 2] [PerfectRing K 2]

theorem smoothTable_correct {N : ℕ} {A : Data a (4*b) F I K}
    (hA : Sound s A) (hsplit : small s b = S*m) (fac : PrimePower.Factors S)
    (idx : I ≃ Fin N) :
    Coordinates (smoothTable s b A.e A.α fac idx)
      (fun y => normBase s A.e A.α y ^ m) := by
  let _ : NeZero S := ⟨fac.pos.ne'⟩
  have cover (i : I) : i ∈ Search.elements idx := List.mem_map.mpr
    ⟨idx i,List.mem_finRange _,idx.symm_apply_apply i⟩
  have hf : PrimePower.Faithful (normBase s A.e A.α) (small s b) :=
    fun _ h => norm_annihilator hA h
  have hdiv : S ∣ small s b := ⟨m,hsplit⟩
  obtain ⟨ρ,hρ,hv⟩ := PrimePower.table_spec (M := small s b) (normBase s A.e A.α)
    hA.group_pos hdiv fac (Search.elements idx) cover hA.exponent hf
  have hp : ρ^S = 1 := hρ ▸ pow_orderOf_eq_one ρ
  refine ⟨ρ,hp,fun y => ?_⟩
  dsimp only [smoothTable]
  rw [ZMod.val_natCast,pow_eq_pow_of_modEq (Nat.mod_modEq ..) hp,
    hv,Nat.div_eq_of_eq_mul_right fac.pos hsplit]

variable [Fintype L] [DecidableEq L] [DecidableEq I] [CharP L 2]

/-- Input consists of the linear coordinates with unknown normalization
and a factorization of the smooth part of the subfield order. -/
noncomputable def solvePH (p : Parameters a s q b j)
    (e : I →+* L) (f : L →+* K) (θ : K) (ω : L) (hcop : m.Coprime S)
    (v : L → ZMod m) (fac : PrimePower.Factors S)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (g h : K) : Option ℕ :=
  solveProjected p e f θ ω hcop v
    (smoothTable s b (f.comp e) (beta q j θ (f ω))⁻¹ fac idx) enc idx g h

/-- Correctness requires no discrete logarithms on the smooth part. -/
theorem solvePH_correct (p : Parameters a s q b j)
    (hL : Fintype.card L = q^2) (e : I →+* L)
    {f : L →+* K} {θ : K} {ω : L} (t : Pair q θ (f ω))
    (hsplit : small s b = S*m) (hcop : m.Coprime S) (hc : m.Coprime (q^2-1))
    {v : L → ZMod m} (hv : Coordinates v (fun w => (θ + f w)^(big q / m)))
    (fac : PrimePower.Factors S) (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2))
    (g h : K) (hg : g^(small s b) = 1) (hh : h^(small s b) = 1) :
    Correct g h (solvePH p e f θ ω hcop v fac enc idx g h) := by
  obtain ⟨A,_,hA,he,hα⟩ := prepareData_sound p (f.comp e) t enc idx
  have hu := smoothTable_correct hA hsplit fac idx
  rw [he,hα] at hu
  exact solveProjected_correct p hL t hsplit hcop hc hv hu enc idx g h hg hh

/-- The family statement from just the linear table and a small-prime
factorization. The answer is independent of the normalization of `v`. -/
theorem solvePH_embedded (p : Parameters a s q b j)
    (hL : Fintype.card L = q^2) (e : I →+* L)
    {f : L →+* K} {θ : K} {ω : L} (t : Pair q θ (f ω))
    (hsplit : small s b = S*m) (hcop : m.Coprime S) (hc : m.Coprime (q^2-1))
    {v : L → ZMod m} (hv : Coordinates v (fun w => (θ + f w)^(big q / m)))
    (fac : PrimePower.Factors S) (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2))
    {n : ℕ} (hn : n ∣ 4*a*b)
    {E : Type*} [Field E] [Fintype E] (hE : Fintype.card E = 2^n)
    (fE : E →+* K) (g h : E) (hg : g ≠ 0) (hh : h ≠ 0) :
    Correct g h (solvePH p e f θ ω hcop v fac enc idx (fE g) (fE h)) :=
  (correct_map fE g h _).mp (solvePH_correct p hL e t hsplit hcop hc hv fac enc idx _ _
    (input_period p hn hE fE hg) (input_period p hn hE fE hh))

end BinaryKummer.Family
