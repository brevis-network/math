import BinaryHermite.Bit
import BinaryHermite.Local

/-!
# Keeping the isolated coefficient interval through the two operators

We use polynomial numerators throughout. After multiplication by
`Δ^(Q-1)`, each operator moves every surviving exponent to the right
by at most `42*d*Q`. There is room on both sides of the isolated block.
-/

noncomputable section

namespace BinaryHermite.Transfer

open Polynomial Finset

variable {K : Type*} [Field K] {d r Q h k l n : ℕ}
  {A B G D J : K[X]} {η c : K}

/-- All exponents of B lie within k places to the right of an exponent of A. -/
def Moves (k : ℕ) (A B : K[X]) : Prop :=
  ∀ n, B.coeff n ≠ 0 → ∃ i, A.coeff i ≠ 0 ∧ i ≤ n ∧ n ≤ i+k

theorem Moves.weaken (h : Moves k A B) (hle : k ≤ l) : Moves l A B := by
  intro n hn
  obtain ⟨i,hi,h₁,h₂⟩ := h n hn
  exact ⟨i,hi,h₁,by omega⟩

theorem Moves.trans (h : Moves k A B) (h' : Moves l B G) : Moves (k+l) A G := by
  intro n hn
  obtain ⟨i,hi,h₁,h₂⟩ := h' n hn
  obtain ⟨j,hj,h₃,h₄⟩ := h i hi
  exact ⟨j,hj,by omega,by omega⟩

theorem Moves.sub (h : Moves k A B) (h' : Moves k A G) : Moves k A (B-G) := by
  intro n hn
  by_cases hb : B.coeff n = 0
  · exact h' n (by intro he; exact hn (by rw [coeff_sub,hb,he,sub_zero]))
  exact h n hb

theorem Moves.mul_left (A : K[X]) (hd : B.natDegree ≤ k) : Moves k A (B*A) := by
  intro n hn
  rw [coeff_mul] at hn
  obtain ⟨⟨i,j⟩, hij, hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have he : i+j=n := mem_antidiagonal.mp hij
  have hi : i ≤ k := (le_natDegree_of_ne_zero (left_ne_zero_of_mul hne)).trans hd
  exact ⟨j,right_ne_zero_of_mul hne,by omega,by omega⟩

theorem Moves.mul_right (A : K[X]) (hd : B.natDegree ≤ k) : Moves k A (A*B) := by
  rw [mul_comm]
  exact Moves.mul_left A hd

theorem Moves.hasse (h : ℕ) (A : K[X]) : Moves (4*h) A (E h A) := by
  intro n hn
  obtain ⟨i,hi,hne⟩ := support_E hn
  exact ⟨i,hi,by omega,hne.le⟩

theorem low_degree (η c : K) (hQ : 0 < Q) : (U Q η c).natDegree ≤ 2*Q := by
  apply natDegree_add_le_of_degree_le
  · exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow]; omega)
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    have h := (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_range.mp hi).le).trans
      (Nat.log2_self_le hQ.ne')
    apply natDegree_add_le_of_degree_le
    · rw [natDegree_X_pow]; omega
    · exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow,zero_add]; exact (Nat.sub_le _ _).trans (by omega))

theorem move₁ (p : Size d r Q h) (hJ : J.natDegree ≤ d*Q) (η c : K) (Z : K[X]) :
    Moves (d*Q + 3*Q) Z (M₁ Q h η c J Z) := by
  have hQ := p.hQ
  have hd := p.hd
  have hu := p.high
  have hl := p.low
  have hΔ := Local.delta_degree (show 0<h by omega) c
  have hj := Moves.mul_left Z hJ
  apply Moves.sub
  · apply hj.trans
    exact Moves.mul_left _ (natDegree_mul_le.trans (by rw [natDegree_X_pow,hΔ]; omega))
  · exact ((hj.trans (Moves.hasse h _)).trans (Moves.mul_left _
      (low_degree η c (by omega : 0<Q)))).weaken (by omega)

theorem move₂ (p : Size d r Q h) (hJ : J.natDegree ≤ d*Q) (Z : K[X]) :
    Moves (d*Q + 3*Q) Z (M₂ h J Z) := by
  have hQ := p.hQ
  have hu := p.high
  exact ((Moves.mul_left Z hJ).trans (Moves.hasse h _)).weaken (by omega)

theorem clear (p : Size d r Q h) (c : K) (hm : Moves (d*Q+3*Q) A B) :
    Moves (42*d*Q) A (B * Δ h c ^ (Q-1)) := by
  have hl := p.low
  have hd := p.hd
  have hh := p.high
  have hδ : (Δ h c ^ (Q-1)).natDegree ≤ Q * (8*h) := by
    rw [natDegree_pow,Local.delta_degree (by omega)]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  refine (hm.trans (Moves.mul_right B hδ)).weaken ?_
  nlinarith [Nat.mul_le_mul_left Q hh, Nat.mul_le_mul_left Q hd]

theorem target_range (p : Size d r Q h) (hD : D.natDegree ≤ d*Q+2*d)
    (hn : (X^(Q+r*Q/4+1)*D).coeff n ≠ 0) :
    Q+r*Q/4 ≤ n ∧ n ≤ Q+r*Q/4+2*d*Q := by
  rw [coeff_X_pow_mul'] at hn
  split_ifs at hn with he
  · have ht := (le_natDegree_of_ne_zero hn).trans hD
    have hq : 3 ≤ Q := by have := p.hQ; have := p.hd; omega
    have := Nat.mul_le_mul_left d hq
    have := p.hd
    rw [Nat.mul_assoc 2 d Q]
    omega
  contradiction

/-- Transfer any one operator whose coefficient displacement is bounded
and which preserves subtraction. -/
theorem isolated (p : Size d r Q h) (hD : D.natDegree ≤ d*Q+2*d)
    (heq : ∀ i, 3*(r*Q)/16+Q ≤ i → i ≤ 5*(r*Q)/16+Q →
      G.coeff i = (X^(Q+r*Q/4+1)*D).coeff i)
    (L : K[X] → K[X]) (hsub : ∀ A B, L (A-B) = L A - L B)
    (hm : ∀ P, Moves (42*d*Q) P (L P)) (hw : W Q h (L G)) :
    W Q h (L (X^(Q+r*Q/4+1)*D)) := by
  let G₀ := X^(Q+r*Q/4+1)*D
  intro n hn
  apply hw
  intro hc
  have hne : (L (G-G₀)).coeff n ≠ 0 := by
    rw [hsub,coeff_sub,hc,zero_sub]
    exact neg_ne_zero.mpr hn
  obtain ⟨i,hi,h₁,h₂⟩ := hm G₀ n hn
  obtain ⟨j,hj,h₃,h₄⟩ := hm (G-G₀) n hne
  obtain ⟨hlo,hhi⟩ := target_range p hD hi
  have hlarge := Nat.mul_le_mul_right Q p.hr
  rw [Nat.mul_assoc] at hlarge
  rw [Nat.mul_assoc] at hhi h₂ h₄
  apply hj
  rw [coeff_sub]
  exact sub_eq_zero.mpr (heq j (by omega) (by omega))

theorem both (p : Size d r Q h) (hD : D.natDegree ≤ d*Q+2*d)
    (hJ : J.natDegree ≤ d*Q)
    (heq : ∀ i, 3*(r*Q)/16+Q ≤ i → i ≤ 5*(r*Q)/16+Q →
      G.coeff i = (X^(Q+r*Q/4+1)*D).coeff i)
    (hw : W Q h (M₁ Q h η c J G * Δ h c^(Q-1)) ∧
      W Q h (M₂ h J G * Δ h c^(Q-1))) :
    let Z := X^(Q+r*Q/4+1)*D
    W Q h (M₁ Q h η c J Z * Δ h c^(Q-1)) ∧
    W Q h (M₂ h J Z * Δ h c^(Q-1)) := by
  constructor
  · refine isolated p hD heq (fun Z => M₁ Q h η c J Z * Δ h c^(Q-1)) ?_
      (fun Z => clear p c (move₁ p hJ η c Z)) hw.1
    intro A B
    simp only [M₁,M₂,mul_sub,E_sub]
    ring
  · refine isolated p hD heq (fun Z => M₂ h J Z * Δ h c^(Q-1)) ?_
      (fun Z => clear p c (move₂ p hJ Z)) hw.2
    intro A B
    simp only [M₂,mul_sub,E_sub,sub_mul]

end BinaryHermite.Transfer
