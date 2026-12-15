import ECIdentity.Synthesis
import ECIdentity.PowerBudget
import ECIdentity.PrimeSupply

/-!
# Explicit uniform bounds for one original-field box

The polynomial exponent budget in Section 5 is obtained by summing actual
pointwise estimates, without a factor for the number of lattice points.
This also gives a bound on the values of the primes, not just their lengths
in bits. The prime exclusion set and the local Tate expressions enter as
data. Neither a bit-cost model nor a construction of those expressions is
asserted here.
-/

noncomputable section

namespace ECIdentity.Uniform

open Finset Synthesis Joint Digits ExplicitPowers Reassembly MixedRecovery

variable {ι : Type*} {B d h k a K H : ℕ}

def shifts (R : ℕ) : Tag ι a → ℕ :=
  Sum.elim (fun _ => R)
    (Sum.elim (fun _ => R)
      (Sum.elim (fun _ => R) (Sum.elim (fun _ => R) (fun _ => 0))))

def extLimit (J : Fin a → ℕ) : Tag ι a → ℤ :=
  externalE (fun i => 2*(J i : ℤ))

def per (B H K : ℕ) := (1+B*H+K)^2

def total (J : Fin a → ℕ) (s h k B H K : ℕ) :=
  2 * (∑ i, J i) + (11+6*s+3*s^2) * ((h+k)*per B H K)

theorem shifts_sum (ι : Type*) [Fintype ι] (a R : ℕ) :
    (∑ i : Tag ι a, shifts R i) = (3+2*Fintype.card ι+(Fintype.card ι)^2)*R := by
  simp [shifts, Fintype.sum_sum_type, Fintype.card_prod]
  ring

theorem ext_sum (ι : Type*) [Fintype ι] (J : Fin a → ℕ) :
    (∑ i : Tag ι a, extLimit J i) = ((2*∑ i, J i : ℕ) : ℤ) := by
  simp [extLimit, externalE, Fintype.sum_sum_type, mul_sum]

theorem external_bound (J : Fin a → ℕ) (x : Fin a → ℤ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2*(J i:ℤ)) (i : Tag ι a) :
    0 ≤ externalE x i ∧ externalE x i ≤ extLimit J i := by
  rcases i with i|i|i|i|i
  · exact ⟨le_rfl,le_rfl⟩
  · exact ⟨le_rfl,le_rfl⟩
  · exact ⟨le_rfl,le_rfl⟩
  · exact ⟨le_rfl,le_rfl⟩
  · exact hx i

/-- The budget has no extra factor counting the external bases.
Their total is used once because they already have nonnegative exponents. -/
theorem combined_bound [Fintype ι] (J : Fin a → ℕ) (h k B H K t : ℕ)
    (f : Tag ι a → ℤ) (ht : t ≤ 2*((h+k)*per B H K))
    (hf : ∀ i, f i ≤ (shifts ((h+k)*per B H K) i:ℤ) + extLimit J i) :
    (t : ℤ) + ∑ i, (f i + 2*(shifts ((h+k)*per B H K) i:ℤ)) ≤
      (total J (Fintype.card ι) h k B H K : ℤ) := by
  let R := (h+k)*per B H K
  have he : (∑ i : Tag ι a, (shifts R i:ℤ)) =
      (((3+2*Fintype.card ι+(Fintype.card ι)^2)*R:ℕ):ℤ) := by
    rw [← Nat.cast_sum, shifts_sum]
  have hsum := sum_le_sum (s := univ) (fun i _ => hf i)
  rw [sum_add_distrib, ext_sum, he] at hsum
  rw [sum_add_distrib, ← mul_sum, he]
  apply le_trans (add_le_add (Int.ofNat_le.mpr ht) (add_le_add hsum le_rfl))
  unfold total R
  push_cast
  exact le_of_eq (by ring)

variable [Fintype ι] [LinearOrder ι]
variable {b : Fin k → ℕ} {v : Fin h → Word B d → ι → ℤ}
variable {w : Fin k → Word B d → ι → ℤ} {Q : Fin a → Word B d → ℤ}
variable {s : Mode k} {p : Point B d h k}

theorem coordinate_bound (J : Fin a → ℕ) (R : ℕ)
    (hQ : ∀ i, 0 ≤ Q i p.1 ∧ Q i p.1 ≤ 2*(J i:ℤ))
    (h0 : ∀ i, (E b v w Q s i p - externalE (fun r => Q r p.1) i).natAbs ≤ R)
    (i : Tag ι a) :
    -(shifts R i:ℤ) ≤ E b v w Q s i p ∧
      E b v w Q s i p ≤ (shifts R i:ℤ) + extLimit J i := by
  have hx := external_bound J (fun r => Q r p.1) hQ i
  have hz : (E b v w Q s i p - externalE (fun r => Q r p.1) i).natAbs ≤ shifts R i := by
    rcases i with i|i|i|i|i
    · exact h0 _
    · exact h0 _
    · exact h0 _
    · exact h0 _
    · simp [externalE]
  omega

open PowerBudget (ordinaryE_sharp quotientE_sharp ordinaryT_sharp quotientT_sharp)

theorem natural_sum {n : ℕ} {x : Fin n → ℕ} {L : ℕ} (hx : ∀ i, x i ≤ L) :
    ∑ i, x i ≤ n * L := by
  simpa only [card_univ, Fintype.card_fin,smul_eq_mul] using
    sum_le_card_nsmul univ x L (fun i _ => hx i)

theorem integer_sum {n : ℕ} {x : Fin n → ℤ} {L : ℕ} (hx : ∀ i, (x i).natAbs ≤ L) :
    (∑ i, x i).natAbs ≤ n*L :=
  (Int.natAbs_sum_le _ _).trans (natural_sum hx)

theorem inputs {Ω : Finset (Word B d)} (hp : p ∈ jointBox K h b s Ω) :
    (∀ i, p.2.1 i ∈ Boxes.spanIdx K) ∧
    (∀ j, p.2.2 j ∈ tripleBox K (b j) (s j)) := by
  have he := mem_product.mp (mem_product.mp hp).2
  exact ⟨Fintype.mem_piFinset.mp he.1, Fintype.mem_piFinset.mp he.2⟩

theorem temporal {Ω : Finset (Word B d)} (H : ℕ) (hp : p ∈ jointBox K h b s Ω) :
    T s p ≤ 2*((h+k)*per B H K) := by
  obtain ⟨ho,hq⟩ := inputs hp
  rw [T]
  refine (Nat.add_le_add
    (natural_sum (fun i => ordinaryT_sharp B H (ho i)))
    (natural_sum (fun j => quotientT_sharp B H (hq j)))).trans ?_
  unfold per
  exact (Nat.add_le_add
    (Nat.mul_le_mul_left h (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) le_rfl).trans
    (le_of_eq (by ring))

theorem nontemporal {Ω : Finset (Word B d)}
    (hB : 1 ≤ B) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ B)
    (hv : ∀ i, ∑ j, (v i p.1 j).natAbs ≤ H)
    (hw : ∀ i, ∑ j, (w i p.1 j).natAbs ≤ H)
    (hp : p ∈ jointBox K h b s Ω) (i : Tag ι a) :
    (E b v w Q s i p - externalE (fun r => Q r p.1) i).natAbs ≤ (h+k)*per B H K := by
  obtain ⟨ho,hq⟩ := inputs hp
  rw [E, add_sub_cancel_right, add_mul]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
    (integer_sum (fun j => ordinaryE_sharp hB (hv j) (ho j) i))
    (integer_sum (fun j => quotientE_sharp (hb j).1 (hb j).2 (hw j) (hq j) i)))

theorem fits {J : Fin a → ℕ} (hB : 1 ≤ B) (hb : ∀ j, 1 ≤ b j ∧ b j ≤ B)
    (hv : ∀ z i, ∑ j, (v i z j).natAbs ≤ H)
    (hw : ∀ z i, ∑ j, (w i z j).natAbs ≤ H)
    (hq : ∀ z i, 0 ≤ Q i z ∧ Q i z ≤ 2*(J i:ℤ)) :
    Fits K b v w Q (shifts ((h+k)*per B H K)) (total J (Fintype.card ι) h k B H K) := by
  intro s u l p hp
  have bounds := coordinate_bound J _ (hq p.1)
    (nontemporal hB hb (hv p.1) (hw p.1) hp)
  exact ⟨fun i => (bounds i).1, combined_bound J h k B H K (T s p)
    (fun i => E b v w Q s i p) (temporal H hp) (fun i => (bounds i).2)⟩

section Main

variable {M : Product ι B d h k} {q : Ext B d a}
variable {J : Fin a → ℕ} {u : Word B d} {l : Fin d}

/-- The uniform estimates hold for all digit vectors. This is stronger
than the pointwise bound on the particular box being queried. -/
structure Global (M : Product ι B d h k) (q : Ext B d a) (J : Fin a → ℕ) : Prop where
  hB : 1 ≤ B
  hv : ∀ z i, ∑ j, (M.v z i j).natAbs ≤ M.H
  hw : ∀ z i, ∑ j, (M.w z i j).natAbs ≤ M.H
  hq : ∀ z i, |q z i| ≤ (J i : ℤ)

def budget (K : ℕ) (M : Product ι B d h k) (J : Fin a → ℕ) :=
  total J (Fintype.card ι) h k B M.H K

theorem explicit (K : ℕ) (L : Layout M q J u l) (U : Global M q J) :
    Certified M q J u l K (budget K M J) := by
  have hq (z : Word B d) (i : Fin a) :
      0 ≤ fullExp q J i z ∧ fullExp q J i z ≤ 2*(J i : ℤ) := by
    unfold fullExp
    obtain ⟨hl,hu⟩ := abs_le.mp (U.hq z i)
    omega
  have hb (i : Fin k) : 1 ≤ M.b i ∧ M.b i ≤ B := ⟨(M.odd i).pos, L.mult i⟩
  have hfits := fits (K := K) (v := fun i z => M.v z i) (w := fun j z => M.w z j)
    (Q := fullExp q J) U.hB hb U.hv U.hw hq
  obtain ⟨F,hF⟩ := family_of_fits.{0} (v := fun i z => M.v z i)
    (w := fun j z => M.w z j) (Q := fullExp q J) M.b L.hv L.hw L.exp hfits
  exact with_budget L F hF

def threshold (K : ℕ) (M : Product ι B d h k) (J : Fin a → ℕ) :=
  K*budget K M J + K*(1+2*(3 + 2*Fintype.card ι+(Fintype.card ι)^2+a))

/-- The input can include an additional lower bound on the primes,
for example for the separate layers of streaming interpolation.
The exceptional set need not be contained in the scanned range. -/
theorem exact_auxiliary {F : Type*} [Field F] (Y : Encoding F)
    {y : JetHeight.Var ι → F} (A : Fibre y)
    (L : Layout M q J u l) (U : Global M q J)
    (b₀ : Fin a → F) (c₀ : ι → ℤ) {C : ℕ}
    (hC : 1 + Y.m*Y.p ≤ C) (hc : ∀ i, (c₀ i).natAbs + Y.m*Y.p ≤ C)
    (hb : ∀ i, b₀ i ≠ 0) (bad : Finset ℕ) (extra : ℕ) :
    let K := M.truncation Y univ J
    let r := M.bits univ J C + 4
    let H₀ := max (threshold K M J) extra
    ∃ (S : Finset ℕ) (hS : ∀ i ∈ S, i.Prime), S.card = r ∧
      (∀ i ∈ S, H₀ < i ∧ i ∉ bad ∧ i ≤ PrimeSupply.limit (H₀+1+bad.card+r)) ∧
      Reconstruction Y A M q J u l b₀ c₀ (budget K M J) S hS := by
  intro K r H₀
  obtain ⟨S,hcard,hprimes⟩ := PrimeSupply.supply H₀ r bad
  let hS := fun i hi => (hprimes i hi).1
  refine ⟨S,hS,hcard,fun i hi => (hprimes i hi).2,?_⟩
  refine finish Y A L b₀ c₀ hC hc hb (explicit K L U) S hS hcard.ge ?_
  intro i hi
  rw [Joint.base_count]
  exact lt_of_le_of_lt (le_max_left _ _) (hprimes i hi).2.1

theorem phase_count {N ℓ : ℕ} {P : Batch ι ℓ d h k} (hp : ℓ.Prime)
    (hP : ∀ ε, (P ε).valid hp M K N u l) :
    (∑ ε : ι → Bool, ((univ : Finset (Mode k)) ×ˢ (P ε).nodes ×ˢ range (ℓ-1)).card) =
      2^Fintype.card ι * 4^k * (K*N+1) * (ℓ-1) := by
  have card (ε : ι → Bool) : (P ε).nodes.card = K*N+1 := by
    letI : Fact ℓ.Prime := ⟨hp⟩
    exact (hP ε).cardinality
  simp only [card_product, card_univ, Fintype.card_fin, card, card_range, sum_const,
    smul_eq_mul, Fintype.card_fun, Fintype.card_bool, mul_assoc]

end Main

end ECIdentity.Uniform

#print axioms ECIdentity.Uniform.shifts_sum
#print axioms ECIdentity.Uniform.ext_sum
#print axioms ECIdentity.Uniform.external_bound
#print axioms ECIdentity.Uniform.combined_bound
#print axioms ECIdentity.Uniform.coordinate_bound
#print axioms ECIdentity.Uniform.natural_sum
#print axioms ECIdentity.Uniform.integer_sum
#print axioms ECIdentity.Uniform.inputs
#print axioms ECIdentity.Uniform.temporal
#print axioms ECIdentity.Uniform.nontemporal
#print axioms ECIdentity.Uniform.fits
#print axioms ECIdentity.Uniform.explicit
#print axioms ECIdentity.Uniform.exact_auxiliary
#print axioms ECIdentity.Uniform.phase_count

