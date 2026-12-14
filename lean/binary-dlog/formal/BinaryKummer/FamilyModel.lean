import BinaryKummer.FamilyOrbit
import BinaryLog.Models
import Mathlib.FieldTheory.KummerExtension

/-!
# Finite field models for the Kummer family

The binomial defining the large extension is irreducible by the odd
Kummer criterion. We also exhibit suitable parameters over any compatible
finite field models and show that each allowed input field embeds.
-/

namespace BinaryKummer.Family

open Polynomial

variable {a s q b j : ℕ}

namespace Parameters

theorem q_odd_sub (p : Parameters a s q b j) : Odd (q-1) := by
  have ha : 0 < a := by
    have h := p.hs3
    by_contra! he
    rw [p.hs,Nat.eq_zero_of_le_zero he,pow_zero] at h
    omega
  have he : Even q := by
    rw [p.hqpow]
    exact Even.pow_of_ne_zero (by exact ⟨1,rfl⟩) (by omega)
  have h := p.hq3
  rw [Nat.odd_iff]
  rw [Nat.even_iff] at he
  omega

theorem adjacent_coprime (p : Parameters a s q b j) : (q-1).Coprime (q+1) := by
  rw [show q+1 = q-1+2 by have := p.hq3; omega, Nat.coprime_self_add_right]
  exact p.q_odd_sub.coprime_two_right

theorem ambient_binary (p : Parameters a s q b j) :
    q^(2*(q-1)) = 2^(4*a*(q-1)) := by
  conv_lhs => lhs; rw [p.hqpow]
  rw [← pow_mul, show a*2*(2*(q-1)) = 4*a*(q-1) by ring]

end Parameters

variable {I L K : Type*} [Field I] [Field L] [Field K]

/-- A primitive scalar whose square has the same order. Its search space
has size `q-1`. -/
theorem exists_scalar [Fintype I] (p : Parameters a s q b j)
    (hI : Fintype.card I = q) :
    ∃ c : Iˣ, orderOf c = q-1 ∧ orderOf (c^2) = q-1 := by
  obtain ⟨c,hc⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Iˣ)
  rw [Nat.card_units,Nat.card_eq_fintype_card,hI] at hc
  exact ⟨c,hc,IsPrimitiveRoot.iff_orderOf.mp
    ((IsPrimitiveRoot.iff_orderOf.mpr hc).pow_of_coprime _ p.q_odd_sub.coprime_two_left)⟩

theorem coefficient_order (e : I →+* L) {c : Iˣ} (hc : orderOf (c^2) = q-1) :
    orderOf (e ((c^2 : Iˣ) : I)) = q-1 :=
  (orderOf_injective e.toMonoidHom e.injective _).trans (orderOf_units.trans hc)

variable [Fintype L]

/-- A coefficient of order `q-1` in the quadratic field cannot be an
`ℓ`-th power for any prime `ℓ` dividing `q-1`. -/
theorem kummer_irreducible (p : Parameters a s q b j)
    (hL : Fintype.card L = q^2) {z : L} (hz : orderOf z = q-1) :
    Irreducible (X^(q-1) - C z) := by
  apply X_pow_sub_C_irreducible_of_odd p.q_odd_sub
  intro ℓ hℓ hd x hx
  have hq := p.hq3
  have hne : x ≠ 0 := by
    intro he
    rw [he, zero_pow hℓ.ne_zero] at hx
    rw [← hx,orderOf_zero] at hz
    omega
  obtain ⟨d,hd'⟩ := hd
  have hdp : 0 < d := Nat.pos_of_mul_pos_left (hd' ▸ (show 0 < q-1 by omega))
  have he : z^(d*(q+1)) = 1 := by
    rw [← hx,← pow_mul,← Nat.mul_assoc,← hd',Nat.mul_comm (q-1),
      ← Nat.sq_sub_sq,one_pow,← hL,FiniteField.pow_card_sub_one_eq_one _ hne]
  have hh := orderOf_dvd_of_pow_eq_one he
  rw [hz,hd',Nat.mul_comm ℓ] at hh
  have hdiv : ℓ ∣ q+1 := Nat.dvd_of_mul_dvd_mul_left hdp hh
  exact hℓ.ne_one ((p.adjacent_coprime.coprime_dvd_left ⟨d,hd'⟩).eq_one_of_dvd hdiv)

/-- The explicit quotient by the Kummer polynomial has the required size. -/
theorem quotient_card (p : Parameters a s q b j)
    (hL : Fintype.card L = q^2) (z : L) :
    Nat.card (AdjoinRoot (X^(q-1) - C z)) = q^(2*(q-1)) := by
  have hm := monic_X_pow_sub_C z (show q-1 ≠ 0 by have := p.hq3; omega)
  let _ := hm.finite_adjoinRoot
  rw [Module.natCard_eq_pow_finrank (K := L), Nat.card_eq_fintype_card, hL,
    (AdjoinRoot.powerBasis hm.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_X_pow_sub_C,← pow_mul]

theorem exists_omega (p : Parameters a s q b j) (hL : Fintype.card L = q^2) :
    ∃ ω : L, ω^q ≠ ω := by
  obtain ⟨ω,hne,ho,_⟩ := BinaryLog.Model.exists_full_generator L
  rw [Nat.card_eq_fintype_card,hL] at ho
  have hq := p.hq3
  refine ⟨ω,fun he => ?_⟩
  have hu : ω^(q-1) = 1 := by
    apply mul_right_cancel₀ hne
    rw [← pow_succ, Nat.sub_add_cancel (by omega),he,one_mul]
  have h := Nat.le_of_dvd (by omega : 0 < q-1) (orderOf_dvd_of_pow_eq_one hu)
  rw [ho] at h
  have hsq : q < q^2 := by nlinarith
  omega

/-- Form a pair from a Kummer root and a point outside the base field. -/
theorem pair_of_root (hL : Fintype.card L = q^2) (f : L →+* K)
    {θ : K} {ω z : L} (hz : orderOf z = q-1)
    (hθ : θ^(q-1) = f z) (hω : ω^q ≠ ω) : Pair q θ (f ω) := by
  refine ⟨?_,?_,?_⟩
  · rw [hθ]
    exact (orderOf_injective f.toMonoidHom f.injective z).trans hz
  · rw [← map_pow,← hL,FiniteField.pow_card]
  · rw [← map_pow]
    exact fun h => hω (f.injective h)

/-- The quotient presentation itself provides a root and an embedding. -/
theorem quotient_pair (p : Parameters a s q b j)
    (hL : Fintype.card L = q^2) {z ω : L} (hz : orderOf z = q-1)
    (hω : ω^q ≠ ω) :
    let P := X^(q-1) - C z
    letI : Fact (Irreducible P) := ⟨kummer_irreducible p hL hz⟩
    Pair q (AdjoinRoot.root P) (AdjoinRoot.of P ω) := by
  intro P
  let _ : Fact (Irreducible P) := ⟨kummer_irreducible p hL hz⟩
  exact pair_of_root hL (AdjoinRoot.of P) hz (root_X_pow_sub_C_pow _ _) hω

variable [Fintype K]

/-- A suitable root also exists in any presentation of the large field,
compatibly with the chosen embedding of the coefficient field. -/
theorem exists_theta (p : Parameters a s q b j) (hL : Fintype.card L = q^2)
    (hK : Fintype.card K = q^(2*(q-1))) (f : L →+* K)
    {z : L} (hz : orderOf z = q-1) : ∃ θ : K, θ^(q-1) = f z := by
  let _ : Algebra L K := f.toAlgebra
  let P := X^(q-1) - C z
  have hi : Irreducible P := kummer_irreducible p hL hz
  let _ : Fact (Irreducible P) := ⟨hi⟩
  have hd : Module.finrank L (AdjoinRoot P) = q-1 := by
    rw [(AdjoinRoot.powerBasis hi.ne_zero).finrank, AdjoinRoot.powerBasis_dim, show P = X^(q-1) - C z from rfl,
      natDegree_X_pow_sub_C]
  have hK' : Module.finrank L K = q-1 := by
    apply Nat.pow_right_injective (a := Fintype.card L) (Fintype.one_lt_card (α := L))
    dsimp only
    rw [← Module.card_eq_pow_finrank,hK,hL,← pow_mul]
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (show
    Module.finrank L (AdjoinRoot P) ∣ Module.finrank L K by rw [hd,hK'])
  refine ⟨i (AdjoinRoot.root P),?_⟩
  rw [← map_pow,show AdjoinRoot.root P ^ (q-1) = AdjoinRoot.of P z from
    root_X_pow_sub_C_pow _ _]
  exact i.commutes z

theorem exists_pair (p : Parameters a s q b j) (hL : Fintype.card L = q^2)
    (hK : Fintype.card K = q^(2*(q-1))) (e : I →+* L) (f : L →+* K)
    {c : Iˣ} (hc : orderOf (c^2) = q-1) :
    ∃ (θ : K) (ω : L), θ^(q-1) = f (e ((c^2 : Iˣ) : I)) ∧ Pair q θ (f ω) := by
  have hz := coefficient_order e hc
  obtain ⟨θ,hθ⟩ := exists_theta p hL hK f hz
  obtain ⟨ω,hω⟩ := exists_omega p hL
  exact ⟨θ,ω,hθ,pair_of_root hL f hz hθ hω⟩

/-- Embed two compatible binary field presentations. -/
theorem binary_embedding {n r : ℕ} (hn : n ∣ r)
    [CharP L 2] [CharP K 2] (hL : Fintype.card L = 2^n)
    (hK : Fintype.card K = 2^r) : Nonempty (L →+* K) := by
  let _ : Algebra (ZMod 2) L := ZMod.algebra L 2
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  have h₁ : Module.finrank (ZMod 2) L = n := Nat.pow_right_injective (a := 2) (by decide)
    ((FiniteField.pow_finrank_eq_card 2 L).trans hL)
  have h₂ : Module.finrank (ZMod 2) K = r := Nat.pow_right_injective (a := 2) (by decide)
    ((FiniteField.pow_finrank_eq_card 2 K).trans hK)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (show
    Module.finrank (ZMod 2) L ∣ Module.finrank (ZMod 2) K by rw [h₁,h₂]; exact hn)
  exact ⟨f.toRingHom⟩

omit [Fintype L] in
theorem exists_input_embedding (p : Parameters a s q b j)
    {n : ℕ} (hn : n ∣ 4*a*b) {E : Type*} [Field E] [Fintype E] [CharP E 2] [CharP K 2]
    (hE : Fintype.card E = 2^n) (hK : Fintype.card K = q^(2*(q-1))) :
    Nonempty (E →+* K) :=
  binary_embedding (hn.trans (Nat.mul_dvd_mul_left (4*a) p.hdiv)) hE
    (hK.trans p.ambient_binary)

/-- Simultaneous existence of all embeddings and the two orbit parameters.
The field presentations may be chosen independently. -/
theorem exists_parameters (p : Parameters a s q b j)
    [Fintype I] [CharP I 2] [CharP L 2] [CharP K 2]
    (hI : Fintype.card I = q) (hL : Fintype.card L = q^2)
    (hK : Fintype.card K = q^(2*(q-1))) :
    ∃ (e : I →+* L) (f : L →+* K) (c : Iˣ) (θ : K) (ω : L),
      orderOf (c^2) = q-1 ∧ θ^(q-1) = f (e ((c^2 : Iˣ) : I)) ∧ Pair q θ (f ω) := by
  have hL' : Fintype.card L = 2^(4*a) := by
    rw [hL,p.hqpow,← pow_mul,show a*2*2 = 4*a by ring]
  obtain ⟨e⟩ := binary_embedding (by exact ⟨2,by ring⟩ : a*2 ∣ 4*a) (hI.trans p.hqpow) hL'
  obtain ⟨f⟩ := binary_embedding (dvd_mul_right _ _) hL' (hK.trans p.ambient_binary)
  obtain ⟨c,_,hc⟩ := exists_scalar p hI
  obtain ⟨θ,ω,hθ,t⟩ := exists_pair p hL hK e f hc
  exact ⟨e,f,c,θ,ω,hc,hθ,t⟩

end BinaryKummer.Family
