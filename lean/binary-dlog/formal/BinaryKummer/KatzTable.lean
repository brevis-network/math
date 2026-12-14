import BinaryKummer.Full
import BinaryKummer.Katz
import BinaryLog.Bezout

/-!
# Conditional full-field linear-factor table

The character-sum estimate is an explicit hypothesis of this theorem.
It is not used by the transfer to the smaller fields.
-/

namespace BinaryKummer.Full

open BinaryHecke.Normalize

variable {q r d : ℕ} {F K U L : Type*} [Field F] [Field K] [CommGroup U] [Field L]
  [Fintype F] [Fintype K] [Fintype U] [Fintype L]
  [DecidableEq F] [DecidableEq U] [DecidableEq K] [DecidableEq L]
  [CharP F 2] [CharP K 2] [CharP L 2]
  {g c : Fˣ} {A : Circle F K U q} {f : K →+* L} {θ : L}

/-- A list traversing the quadratic field suffices to compute a generator and
all logarithms of the translated linear factors in the full field. -/
theorem of_katz (hq : 4 ≤ q) (hqr : q = 2^r) (hqd : q = d+1)
    (hA : Polar A) (hc : c^2 = g)
    (D : Global.Data (Cofactor.kummerPart q r d) q d g c)
    (hL : Fintype.card L = q^(2*d))
    (hθq : θ^q = (f (A.e c.val))^2 * θ) (hθ : θ ≠ 0)
    (is : List K) (cover : ∀ i, i ∈ is)
    (hbound : ∀ χ : L →*₀ ℂ, (∃ x : L, x ≠ 0 ∧ χ x ≠ 1) →
      ‖∑ i : K, χ (θ + f i)‖ ≤ ((d:ℝ)-1)*q) :
    (∃ x w, D.Valid A x w) ∧
    ∀ x w, D.Valid A x w →
      let factors := fun z => θ + f z
      let logs := table (retained hq hqr hqd) factors is (D.extend hA x)
      let γ := recoverBase (q^(2*d)-1) factors is logs
      orderOf γ = q^(2*d)-1 ∧ ∀ z, γ ^ logs z = factors z ∧ logs z < q^(2*d)-1 := by
  let H := retained hq hqr hqd
  obtain ⟨W⟩ := Projection.exists_of_card (congrArg (· - 1) hL) H.dvd
  have ho := (D.log_data H hA hc hθq hθ W.add).1.out
  have hf := Katz.faithful (fun z => θ + f z) hq (by omega : d = q-1)
    hA.k_card (congrArg (· - 1) hL) ho hbound
  obtain ⟨hex,hv⟩ := complete H hA hc D hL hθq hθ is cover hf
  refine ⟨hex,fun x w hx => ?_⟩
  obtain ⟨γ,hg,hl⟩ := hv x w hx
  have hγ := pow_orderOf_eq_one γ
  rw [hg] at hγ
  have he := recoverBase_correct (ambient_pos H) hγ (fun i => (hl i).1) is cover hf
  dsimp only
  rw [he]
  exact ⟨hg,hl⟩

end BinaryKummer.Full
