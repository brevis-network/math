import BinaryHecke.KummerLaw

/-!
# A quadratic degree bound for the multiplication map

On points with no vanishing multiple through n, the abscissa of nP
is a quotient of polynomials of degrees strictly below 2n². This bound
is sufficient to force a point of order d when d² divides the group
order. It avoids the full theory of division polynomials.
-/

namespace BinaryHecke.Model.Multiple

open Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
  {A C : k} {m n : ℕ}

/-- The first n positive multiples are all affine. -/
def Regular {G : Type*} [AddCommGroup G] (n : ℕ) (P : G) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ n → i • P ≠ 0

theorem Regular.mono {G : Type*} [AddCommGroup G] {P : G} (h : Regular n P) (hm : m ≤ n) :
    Regular m P := fun i hi hi' => h i hi (hi'.trans hm)

omit [CharP K 2] [DecidableEq K] in
private theorem even_formula {p q c : K} (hq : q ≠ 0) (hx : p/q ≠ 0) :
    (p*q)^2 ≠ 0 ∧ (p/q + c/(p/q))^2 = (p^2+c*q^2)^2 / (p*q)^2 := by
  have hp : p ≠ 0 := by intro h; simp [h] at hx
  refine ⟨pow_ne_zero _ (mul_ne_zero hp hq),?_⟩
  rw [← div_pow]
  congr 1
  field_simp

omit [CharP K 2] [DecidableEq K] in
private theorem odd_formula {p q r s z : K} (hq : q ≠ 0) (hs : s ≠ 0)
    (hne : p/q + r/s ≠ 0) :
    (p*s+r*q)^2 ≠ 0 ∧
    z + (p/q)*(r/s)/(p/q+r/s)^2 =
      (z*(p*s+r*q)^2 + (p*s)*(r*q))/(p*s+r*q)^2 := by
  have hd : p*s + r*q ≠ 0 := by
    rw [div_add_div _ _ hq hs] at hne
    exact fun h => hne (by rw [mul_comm q r,h,zero_div])
  refine ⟨pow_ne_zero _ hd,?_⟩
  rw [div_add_div _ _ hq hs]
  have hd' : p*s+q*r ≠ 0 := by rwa [mul_comm q r]
  field_simp

private theorem adjacent (P : Point K A C) (hm : 0 < m) (h : Regular (2*m+1) P) :
    x (m • P) + x ((m+1) • P) ≠ 0 ∧
    x ((2*m+1) • P) = x P +
      x (m • P) * x ((m+1) • P) / (x (m • P) + x ((m+1) • P))^2 := by
  have hp := h m hm (by omega)
  have hq := h (m+1) (by omega) (by omega)
  have ha : m • P + (m+1) • P = (2*m+1) • P := by
    rw [← add_smul,show m+(m+1) = 2*m+1 by omega]
  have hb : m • P - (m+1) • P = -P := by rw [succ_nsmul]; abel
  have hn : x (m • P) + x ((m+1) • P) ≠ 0 := by
    intro he
    rcases pair _ _ hp hq (CharTwo.add_eq_zero.mp he) with h1|h1
    · have hz : P ≠ 0 := by simpa using h 1 (by decide) (by omega)
      rw [h1,sub_self] at hb
      exact hz (neg_eq_zero.mp hb.symm)
    · rw [h1,neg_add_cancel] at ha
      exact h _ (by omega) (le_refl _) ha.symm
  have hs := sum_diff _ _ hp hq hn
  rw [ha,hb,x_neg] at hs
  exact ⟨hn,by rw [← hs]; grind⟩

/-- An explicit rational representation with no pole at any regular input. -/
theorem rational (K : Type*) [Field K] [CharP K 2] [Algebra k K] [DecidableEq K]
    (A C : k) (n : ℕ) (hn : 0 < n) :
    ∃ p q : K[X], p.natDegree < 2*n^2 ∧ q.natDegree < 2*n^2 ∧
      ∀ P : Point K A C, Regular n P →
      q.eval (x P) ≠ 0 ∧ x (n • P) = p.eval (x P) / q.eval (x P) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      exact ⟨X,1,by simp,by simp,by simp⟩
    let m := n/2
    have hm : 0 < m := by unfold m; omega
    obtain ⟨p,q,hp,hq,he⟩ := ih m (by unfold m; omega) hm
    by_cases h2 : n = 2*m
    · let c := algebraMap k K C
      let u := p^2 + Polynomial.C c * q^2
      have hu : u.natDegree < 2*(2*m^2) := by
        apply lt_of_le_of_lt (natDegree_add_le _ _)
        rw [max_lt_iff,natDegree_pow]
        constructor
        · omega
        apply lt_of_le_of_lt natDegree_mul_le
        rw [natDegree_C,natDegree_pow]
        omega
      refine ⟨u^2,(p*q)^2,?_,?_,?_⟩
      · rw [natDegree_pow,h2]
        nlinarith
      · rw [natDegree_pow,h2]
        have hd := natDegree_mul_le (p:=p) (q:=q)
        nlinarith
      intro P h
      have hP := h m hm (by omega)
      have hx : x (m • P) ≠ 0 := by
        rw [Ne,x_eq_zero_iff,← mul_smul]
        exact h _ (by omega) (by omega)
      obtain ⟨hq',he'⟩ := he P (h.mono (by omega))
      rw [he'] at hx
      have hr := even_formula (c:=c) hq' hx
      rw [h2,mul_smul,double _ hP (by rwa [he']),he']
      simpa only [u,eval_pow,eval_mul,eval_add,eval_C] using hr
    have hn' : n = 2*m+1 := by unfold m at *; omega
    obtain ⟨r,s,hr,hs,he'⟩ := ih (m+1) (by omega) (by omega)
    let u := p*s
    let v := r*q
    let b := (u+v)^2
    let D := 2*m^2 + 2*(m+1)^2
    have hu : u.natDegree+2 ≤ D := by
      have hle := natDegree_mul_le (p:=p) (q:=s)
      unfold u D
      omega
    have hv : v.natDegree+2 ≤ D := by
      have hle := natDegree_mul_le (p:=r) (q:=q)
      unfold v D
      omega
    have hb : b.natDegree+4 ≤ 2*D := by
      unfold b
      rw [natDegree_pow]
      have hle := natDegree_add_le u v
      omega
    have ht : 2*D = 2*n^2+2 := by unfold D; rw [hn']; ring
    refine ⟨X*b+u*v,b,?_,by omega,?_⟩
    · apply lt_of_le_of_lt (natDegree_add_le _ _)
      rw [max_lt_iff]
      constructor
      · apply lt_of_le_of_lt natDegree_mul_le
        rw [natDegree_X]
        omega
      apply lt_of_le_of_lt natDegree_mul_le
      omega
    intro P h
    obtain ⟨hq',hp'⟩ := he P (h.mono (by omega))
    obtain ⟨hs',hr'⟩ := he' P (h.mono (by omega))
    obtain ⟨h0,hx⟩ := adjacent P hm (hn' ▸ h)
    rw [hp',hr'] at h0 hx
    rw [hn',hx]
    simpa only [b,u,v,eval_add,eval_mul,eval_X,eval_pow] using
      (odd_formula (z:=x P) hq' hs' h0)

end BinaryHecke.Model.Multiple
