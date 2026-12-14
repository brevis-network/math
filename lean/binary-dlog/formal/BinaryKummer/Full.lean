import BinaryKummer.Readout
import BinaryLog.Trial

/-!
# Linear factors for the entire Kummer field

The full-field algorithm needs a generation result. This file presents
it as a joint-order hypothesis. The family algorithm does not use it.
-/

namespace BinaryKummer.Full

open BinaryLog BinaryLog.PrimePower

variable {q r d B m : ℕ}

/-- The part supported on primes dividing q² - 1. -/
def complement (q r d : ℕ) := (q^(2*d)-1) / Cofactor.kummerPart q r d

theorem retained (hq : 4 ≤ q) (hqr : q = 2^r) (hqd : q = d+1) :
    Global.Retained (Cofactor.kummerPart q r d) q d := by
  have hr : r ≠ 0 := by intro he; rw [he,pow_zero] at hqr; omega
  have hD : 0 < q^(2*d)-1 := Cofactor.kummer_pos (by omega) (by omega)
  exact ⟨hq,hqd,by rw [hqr]; exact even_two.pow_of_ne_zero hr,
    Cofactor.stripped_dvd _ _ _,Cofactor.stripped_coprime hD (Cofactor.kummer_size hqr) _,
    Cofactor.stripped_disjoint hD (Cofactor.kummer_size hqr) _⟩

theorem ambient_pos (H : Global.Retained m q d) : 0 < q^(2*d)-1 := by
  have := H.size
  have := H.eq
  exact Cofactor.kummer_pos (by omega) (by omega)

theorem split (H : Global.Retained (Cofactor.kummerPart q r d) q d) :
    complement q r d * Cofactor.kummerPart q r d = q^(2*d)-1 :=
  Nat.div_mul_cancel H.dvd

def factors (H : Global.Retained (Cofactor.kummerPart q r d) q d) :
    Factors (complement q r d) :=
  fromBound (q^2-1) (Nat.pos_of_mul_pos_right ((split H).symm ▸ ambient_pos H))
    (fun _ hp hl => Nat.le_of_dvd
      (Nat.sub_pos_of_lt (one_lt_pow₀ (by have := H.size; omega : 1 < q) (by decide)))
      (Cofactor.removed_prime (ambient_pos H) hp hl))

variable {F K U L : Type*} [Field F] [Field K] [CommGroup U] [Field L]
  [Fintype F] [Fintype K] [Fintype U] [Fintype L]
  [DecidableEq F] [DecidableEq U] [DecidableEq K] [DecidableEq L]
  {g c : Fˣ} {A : Circle F K U q} {f : K →+* L} {θ : L}

/-- Compute all full-field exponents by two independent projections.
The first one has bounded prime factors. The second uses the relation
matrix. No factorization of the retained part occurs. -/
def table (H : Global.Retained (Cofactor.kummerPart q r d) q d)
    (z : K → L) (is : List K) (v : K → ZMod (Cofactor.kummerPart q r d)) : K → ℕ :=
  combine H.full (PrimePower.table z (q^(2*d)-1) _ (factors H) is) (fun i => (v i).val)

omit [Field K] [Fintype K] [Fintype L] [DecidableEq K] in
theorem table_spec (H : Global.Retained (Cofactor.kummerPart q r d) q d)
    (z : K → L) (is : List K) (cover : ∀ i, i ∈ is)
    (hz : ∀ i, z i ^ (q^(2*d)-1) = 1) (hf : Faithful z (q^(2*d)-1))
    (v : K → ZMod (Cofactor.kummerPart q r d))
    {y : L} (hy : orderOf y = Cofactor.kummerPart q r d)
    (hv : ∀ i, y ^ (v i).val = z i ^ ((q^(2*d)-1) / Cofactor.kummerPart q r d)) :
    ∃ γ : L, orderOf γ = q^(2*d)-1 ∧
      ∀ i, γ ^ (table H z is v i) = z i ∧ table H z is v i < q^(2*d)-1 := by
  have hd : complement q r d ∣ q^(2*d)-1 := ⟨_,(split H).symm⟩
  obtain ⟨x,hx,hs⟩ := PrimePower.table_spec z (ambient_pos H) hd (factors H) is cover hz hf
  have hx' : x ^ complement q r d = 1 := by rw [← hx, pow_orderOf_eq_one]
  have hy' : y ^ Cofactor.kummerPart q r d = 1 := by rw [← hy, pow_orderOf_eq_one]
  have hl : (q^(2*d)-1) / complement q r d = Cofactor.kummerPart q r d :=
    Nat.div_eq_of_eq_mul_right (factors H).pos (split H).symm
  rw [hl] at hs
  have hval := joined_pow H.full hx' hy' z
    (fun i => period_nonzero (ambient_pos H) (hz i)) hs (v := fun i => (v i).val) hv
  have hper := joined_period hx' hy'
  rw [split H] at hper
  refine ⟨_, order_from_table z hf hper hval,fun i => ⟨hval i,?_⟩⟩
  exact (combine_lt H.full _ (fun i => (v i).val) (factors H).pos H.pos i).trans_eq (split H)

variable [CharP F 2] [CharP K 2] [CharP L 2]

/-- Conditional full-field statement, requiring only joint generation
of the q² displayed factors as its analytic input. -/
theorem complete (H : Global.Retained (Cofactor.kummerPart q r d) q d)
    (hA : Polar A) (hc : c^2 = g)
    (D : Global.Data (Cofactor.kummerPart q r d) q d g c)
    (hL : Fintype.card L = q^(2*d))
    (hθq : θ^q = (f (A.e c.val))^2 * θ) (hθ : θ ≠ 0)
    (is : List K) (cover : ∀ i, i ∈ is)
    (hgen : Faithful (fun z => θ + f z) (q^(2*d)-1)) :
    (∃ x w, D.Valid A x w) ∧
    ∀ x w, D.Valid A x w → ∃ γ : L, orderOf γ = q^(2*d)-1 ∧
      ∀ z, let t := table H (fun i => θ + f i) is (D.extend hA x) z
           γ ^ t = θ + f z ∧ t < q^(2*d)-1 := by
  have hG := generate_of_full _ (ambient_pos H) H.dvd hgen
  obtain ⟨_,hex,hv⟩ := D.readout H hA hc hL hθq hθ hG
  obtain ⟨W⟩ := Projection.exists_of_card (congrArg (· - 1) hL) H.dvd
  have ho := (D.log_data H hA hc hθq hθ W.add).1.out
  have hz (i : K) : (θ + f i) ^ (q^(2*d)-1) = 1 := by
    rw [← hL,FiniteField.pow_card_sub_one_eq_one _ (ho i)]
  exact ⟨hex,fun x w hw => table_spec H _ is cover hz hgen (D.extend hA x)
    (hv x w hw).1 (hv x w hw).2⟩

end BinaryKummer.Full
