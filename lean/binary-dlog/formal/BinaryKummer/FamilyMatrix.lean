import BinaryKummer.Readout
import BinaryKummer.Realize
import BinaryKummer.FamilyCRT
import BinaryKummer.FamilyModel

/-!
# Unconditional relation matrix for the transfer family

Here the retained part is taken from the target subfield, not from the
full Kummer field. Its linear generation criterion follows from common
powers. In particular there is no character-sum hypothesis.
-/

namespace BinaryKummer.Family

def part (a s q b : ℕ) := Cofactor.stripped (small s b) (q^2-1) (4*a*b)
def smooth (a s q b : ℕ) := small s b / part a s q b

variable {a s q b j : ℕ}

namespace Parameters

theorem bit_size (p : Parameters a s q b j) : small s b < 2^(4*a*b) := by
  rw [p.small_binary]
  exact Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)

theorem dvd_small (_p : Parameters a s q b j) : part a s q b ∣ small s b :=
  Cofactor.stripped_dvd _ _ _

theorem split (p : Parameters a s q b j) :
    small s b = smooth a s q b * part a s q b :=
  (Nat.div_mul_cancel p.dvd_small).symm

theorem cop (p : Parameters a s q b j) :
    (part a s q b).Coprime (smooth a s q b) :=
  (Cofactor.stripped_disjoint p.small_pos p.bit_size (q^2-1)).symm

theorem smooth_prime (p : Parameters a s q b j) {ℓ : ℕ} (hp : ℓ.Prime)
    (hl : ℓ ∣ smooth a s q b) : ℓ ∣ q^2-1 :=
  Cofactor.removed_prime p.small_pos hp hl

theorem retained (p : Parameters a s q b j) :
    Global.Retained (part a s q b) q (q-1) := by
  have he : Even q := by
    rw [Nat.even_iff]
    have h := p.q_odd_sub
    rw [Nat.odd_iff] at h
    have := p.hq3
    omega
  have hq : 4 ≤ q := by
    rw [Nat.even_iff] at he
    have := p.hq3
    omega
  have hc : (part a s q b).Coprime (q^2-1) :=
    Cofactor.stripped_coprime p.small_pos p.bit_size _
  exact ⟨hq,by omega,he,p.dvd_small.trans p.sub_dvd,hc,
    Cofactor.index_disjoint p.sub_dvd p.dvd_small (p.cut_coprime p.dvd_small hc).symm
      p.cop.symm⟩

end Parameters

variable {I L K F U : Type*} [Field I] [Field L] [Field K] [Field F] [CommGroup U]
  [Fintype I] [Fintype L] [Fintype K] [Fintype F] [Fintype U]
  [DecidableEq I] [DecidableEq L] [DecidableEq U]
  [CharP I 2] [CharP L 2] [CharP K 2] [PerfectRing K 2]
  {A : Circle I L U q} {f : L →+* K} {c : Iˣ} {θ : K} {ω : L}

/-- The public system always admits a Smith basis, and every accepted
coordinate vector extends to the required table in that same basis. -/
theorem matrix (p : Parameters a s q b j)
    (hF : Fintype.card F = s) (hA : Polar A) (hK : Fintype.card K = q^(2*(q-1)))
    (D : Global.Data (part a s q b) q (q-1) (c^2) c)
    (hθ : θ^(q-1) = f (A.e ((c^2 : Iˣ) : I))) (t : Pair q θ (f ω)) :
    Nonempty (((U → ZMod (part a s q b)) ⧸ Presentation.relations (D.rows A))
      ≃ₗ[ZMod (part a s q b)] ZMod (part a s q b)) ∧
    (∃ x w, D.Valid A x w) ∧
    ∀ x w, D.Valid A x w →
      Coordinates (D.extend hA x) (fun z => (θ + f z) ^ (big q / part a s q b)) := by
  have hpow : θ^q = (f (A.e c.val))^2 * θ := by
    have hx := congrArg (· * θ) hθ
    rw [← pow_succ, show q-1+1=q by have := p.hq3; omega,
      Units.val_pow_eq_pow_val, map_pow, map_pow] at hx
    exact hx
  have hG : Generate (fun z => θ + f z) (big q) (part a s q b) :=
    fun _ hr => linear_annihilator p hF hA.f_card hA.k_card A.e f t p.dvd_small
      p.retained.const hr
  obtain ⟨he,hex,hv⟩ := D.readout p.retained hA rfl hK hpow (t.theta_nonzero p) hG
  refine ⟨he,hex,fun x w hw => ?_⟩
  obtain ⟨ho,hv'⟩ := hv x w hw
  exact ⟨word A (q-1) f θ w, by have h := pow_orderOf_eq_one (word A (q-1) f θ w); rw [ho] at h; exact h, hv'⟩

end BinaryKummer.Family
