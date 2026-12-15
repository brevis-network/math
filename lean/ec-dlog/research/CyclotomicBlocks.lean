import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Arithmetic for the cyclotomic block reduction. The finite-field trace,
generation of the two character products and analytic estimates for the
factors are not assumed to be formalized here.
-/

namespace ECIdentity.CyclotomicBlocks

section Totient

variable {d M l f : ℕ}

theorem subdegree (hM : 0 < M) (hd : d ∣ M) :
    d.totient ≤ M.totient :=
  Nat.le_of_dvd (Nat.totient_pos.mpr hM) (Nat.totient_dvd_of_dvd hd)

theorem halve (hM : 0 < M) (hp : l.Prime) (hd : l*d ∣ M)
    (good : l ≠ 2 ∨ l ∣ d) : 2*d.totient ≤ M.totient := by
  refine le_trans ?_ (subdegree hM hd)
  by_cases h : l ∣ d
  · rw [Nat.totient_mul_of_prime_of_dvd hp h]
    exact Nat.mul_le_mul_right _ hp.two_le
  · have hn := good.resolve_right h
    have bound := hp.two_le
    rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
    exact Nat.mul_le_mul_right _ (by omega)

theorem missed_conductor (hM : 0 < M) (hd : d ∣ M)
    (hf : f ∣ M) (shape : ¬2 ∣ f ∨ 4 ∣ f) (miss : ¬f ∣ d) :
    2*d.totient ≤ M.totient := by
  obtain ⟨k,rfl⟩ := hd
  have hk : k ≠ 1 := by
    intro h
    apply miss
    simpa [h] using hf
  have aux (l : ℕ) (hl : l ∣ k) : l*d ∣ d*k := by
    rw [Nat.mul_comm l]
    exact Nat.mul_dvd_mul_left d hl
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd hk
  by_cases h : p ≠ 2 ∨ p ∣ d
  · exact halve hM hp (aux p hpk) h
  push Not at h
  obtain ⟨rfl,hodd⟩ := h
  obtain ⟨j,rfl⟩ := hpk
  have hj : j ≠ 1 := by
    intro he
    rw [he, mul_one, Nat.mul_comm d] at hf
    rcases shape with hu | hu
    · exact miss (Nat.Coprime.dvd_of_dvd_mul_left
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hu).symm hf)
    · have h4 : 2*2 ∣ 2*d := dvd_trans hu hf
      exact hodd (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h4)
  obtain ⟨l,hl,hj'⟩ := Nat.exists_prime_and_dvd hj
  have div : l*(2*d) ∣ d*(2*j) := by
    rw [show l*(2*d) = (2*d)*l by ring, show d*(2*j) = (2*d)*j by ring]
    exact Nat.mul_dvd_mul_left _ hj'
  have good : l ≠ 2 ∨ l ∣ 2*d := by
    by_cases e : l=2
    · exact Or.inr (by rw [e]; exact dvd_mul_right _ _)
    · exact Or.inl e
  have hle := halve hM hl div good
  rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two hodd] at hle
  simpa using hle

end Totient

section Factors

variable {R : Type*} [CommRing R]

theorem root_pair (t q u H z : R) (h : (u*H)^2 = t^2-4*q) :
    (t+u*H-2*z)*(t-u*H-2*z) = 4*(z^2-t*z+q) := by
  calc
    _ = (t-2*z)^2-(u*H)^2 := by ring
    _ = _ := by rw [h]; ring

theorem factor_product {ι : Type*} (s : Finset ι) (t q u : R)
    (H z : ι → R) (h : ∀ a ∈ s, (u*H a)^2=t^2-4*q) :
    (∏ a ∈ s, (t+u*H a-2*z a)) * (∏ a ∈ s, (t-u*H a-2*z a)) =
     4^s.card * ∏ a ∈ s, ((z a)^2-t*z a+q) := by
  rw [← Finset.prod_mul_distrib]
  simp_rw [← Finset.prod_const]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a ha => root_pair t q u (H a) (z a) (h a ha)

end Factors

section Composition

variable {G : Type*} [AddCommGroup G] {P Q : G} {x r j s b : ℕ}

/-- An exact arithmetic progression of all nonnegative solutions. -/
def Answers (P Q : G) (x r : ℕ) :=
    x < r ∧ ∀ i : ℕ, i • P = Q ↔ ∃ k : ℕ, i = x + r*k

theorem minimum (h : Answers P Q x r) : x • P = Q ∧
    ∀ i : ℕ, i • P = Q → x ≤ i := by
  refine ⟨(h.2 x).mpr ⟨0,by simp⟩, ?_⟩
  intro i hi
  obtain ⟨k,rfl⟩ := (h.2 i).mp hi
  exact Nat.le_add_right _ _

theorem reduced (P Q : G) (x r j : ℕ) :
    (x+r*j) • P = Q ↔ j • (r • P) = Q - x • P := by
  rw [add_smul, Nat.mul_comm r j, mul_smul, eq_sub_iff_add_eq, add_comm]

theorem annihilated (h : Answers (b • P) (b • Q) x r) :
    b • (r • P) = 0 ∧ b • (Q-x • P) = 0 := by
  have h0 := (minimum h).1
  have h1 := (h.2 (x+r)).mpr ⟨1,by simp⟩
  rw [add_smul, h0] at h1
  constructor
  · rw [smul_comm]
    exact add_left_cancel (h1.trans (add_zero _).symm)
  · rw [nsmul_sub, smul_comm b x, h0, sub_self]

theorem reduction (h : Answers (b • P) (b • Q) x r) (i : ℕ) (hi : i • P = Q) :
    ∃ k : ℕ, i=x+r*k ∧ k • (r • P)=Q-x • P := by
  obtain ⟨k,hk⟩ := (h.2 i).mp (by rw [smul_comm i b,hi])
  exact ⟨k,hk,(reduced P Q x r k).mp (hk ▸ hi)⟩

theorem compose (h : Answers (b • P) (b • Q) x r)
    (h' : Answers (r • P) (Q-x • P) j s) :
    Answers P Q (x+r*j) (r*s) := by
  constructor
  · have h1 : x < r := h.1
    have h2 : j+1 ≤ s := h'.1
    have hb := Nat.mul_le_mul_left r h2
    rw [Nat.mul_add, Nat.mul_one] at hb
    omega
  · intro i
    constructor
    · intro hi
      obtain ⟨k,hk,he⟩ := reduction h i hi
      obtain ⟨t,ht⟩ := (h'.2 k).mp he
      exact ⟨t, by rw [hk,ht]; ring⟩
    · rintro ⟨t,ht⟩
      rw [ht, show x+r*j+r*s*t=x+r*(j+s*t) by ring, reduced]
      exact (h'.2 _).mpr ⟨t,rfl⟩

theorem reject (h : Answers (b • P) (b • Q) x r)
    (h' : ∀ j : ℕ, j • (r • P) ≠ Q-x • P) (i : ℕ) : i • P ≠ Q := by
  intro hi
  obtain ⟨k,_,hk⟩ := reduction h i hi
  exact h' k hk

end Composition

#print axioms subdegree
#print axioms halve
#print axioms missed_conductor
#print axioms root_pair
#print axioms factor_product
#print axioms minimum
#print axioms reduced
#print axioms annihilated
#print axioms reduction
#print axioms compose
#print axioms reject
end ECIdentity.CyclotomicBlocks
