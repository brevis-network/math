import BinaryCircle.FourChord
import BinaryCircle.FourSymmetric
import Mathlib.Tactic.IntervalCases

/-!
# The four-point section away from vertical pairs

Join the first two points and the last two points by chord lines, using
the tangent for a repeated point. Their extra points of intersection with
the cubic are opposites. Removing the vertical factor gives a monic
section whose coefficients satisfy the norm identities in FourSymmetric.
-/

namespace BinaryCircle.Plane.Quartic

open BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A C : k}

theorem hit₀ (B : Raw K) {P : Point K A C} (hp : P ≠ 0) :
    hit B (quartic P 0) = B.e * x P ^ 2 + B.t * y P + B.u * x P + B.f := by
  cases P with
  | zero => exact (hp rfl).elim
  | some => simp [hit,quartic,x,y]

theorem hit₁ (B : Raw K) {P : Point K A C} (hp : P ≠ 0) :
    hit B (quartic P 1) = B.t * (x P ^ 2 + y P) + B.u * x P := by
  cases P with
  | zero => exact (hp rfl).elim
  | some => simp [hit,quartic,x,y]

theorem hit₂ (B : Raw K) {P : Point K A C} (hp : P ≠ 0) :
    hit B (quartic P 2) = B.e * x P ^ 2 + B.t * (x P ^ 2 + algebraMap k K A * x P) +
      B.u * (x P ^ 2 + x P + y P) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some => simp [hit,quartic,x,y]

theorem hit₃ (B : Raw K) {P : Point K A C} (hp : P ≠ 0) :
    hit B (quartic P 3) = B.t * (algebraMap k K A * (x P ^ 2 + x P + y P)) +
      B.u * (x P ^ 2 + x P + y P + algebraMap k K A * x P) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some => simp [hit,quartic,x,y]

variable [DecidableEq K]

def Has (D : Multiset (Point K A C)) : Prop :=
  ∃ B : Raw K, B.Nonzero ∧ ∀ T n, n < D.count T → hit B (quartic T n) = 0

theorem occurrence {G : Type*} [DecidableEq G] {P Q R S T : G} {n : ℕ}
    (h : n < (four P Q R S).count T) :
    (T=P ∨ T=Q ∨ T=R ∨ T=S) ∧ n ≤ 3 := by
  simp only [four,Multiset.count_cons,Multiset.count_singleton] at h
  grind

variable [CharP K 2]

theorem monic (P Q R S : Point K A C) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hr : R ≠ 0) (hs : S ≠ 0) {t u f : K} (ht : t ≠ 0)
    (hv : ∀ T, T=P ∨ T=Q ∨ T=R ∨ T=S → x T^2+t*y T+u*x T+f=0)
    (h₁ : s₁ (x P) (x Q) (x R) (x S) = t+t^2)
    (h₂ : s₂ (x P) (x Q) (x R) (x S) = u^2+t*u+t^2*algebraMap k K A)
    (h₃ : s₃ (x P) (x Q) (x R) (x S) = t*f) :
    Has (four P Q R S) := by
  refine ⟨⟨1,t,u,f⟩, Or.inl one_ne_zero, ?_⟩
  intro T n hn
  obtain ⟨hmem,hn'⟩ := occurrence hn
  have hT : T ≠ 0 := by grind
  have h₀ := hv T hmem
  obtain ⟨hF,hG,hH⟩ := repeats x P Q R S T
  rw [h₁,h₃] at hF
  rw [h₁,h₂] at hG
  rw [h₁] at hH
  interval_cases n
  · simpa only [hit₀ _ hT,one_mul] using h₀
  · rw [hit₁ _ hT]
    exact first ht h₀ (hF hn)
  · rw [hit₂ _ hT,one_mul]
    exact second ht (first ht h₀ (hF (by omega))) (hG hn)
  · rw [hit₃ _ hT]
    exact third ht (first ht h₀ (hF (by omega))) (hG (by omega)) (hH hn)

private theorem different {P R : Point K A C} (hp : P ≠ 0) (hr : R ≠ 0)
    (hpr : P + R ≠ 0) (hx : x P = x R) (hy : y P = y R + x R) : False := by
  rcases BinaryHecke.Model.pair P R hp hr hx with he | he
  · subst R
    have h : x P = 0 := by grind
    rw [x_eq_zero_iff,two_nsmul] at h
    exact hpr h
  exact hpr (add_eq_zero_iff_eq_neg.mpr he)

theorem finite (P Q R S : Point K A C) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hr : R ≠ 0) (hs : S ≠ 0) (hpq : P+Q ≠ 0) (hpr : P+R ≠ 0) (hps : P+S ≠ 0)
    (hsum : P+Q+R+S=0) : Has (four P Q R S) := by
  have hpair : R+S = -(P+Q) := by
    rw [eq_neg_iff_add_eq_zero,add_comm,← add_assoc]
    exact hsum
  have hrs : R+S ≠ 0 := hpair.symm ▸ neg_ne_zero.mpr hpq
  obtain ⟨m,b,hm,hb,hyP,hyQ,hz⟩ := chord P Q hp hq hpq
  obtain ⟨n,d,hn,hd,hyR,hyS,hw⟩ := chord R S hr hs hrs
  rw [hpair,x_neg] at hn hd
  rw [hpair,x_neg,y_neg] at hw
  have he : m*x (P+Q)+b = n*x (P+Q)+d+x (P+Q) := by grind
  obtain ⟨hu,hf,h₁,h₂,h₃⟩ := coefficients hm hb hn hd he
  have ht : m+n+1 ≠ 0 := by
    intro ht
    have hb' : b=d := by grind
    rw [ht,zero_mul,zero_mul,add_zero,add_zero] at hu hf
    have hf' : (x P+x R)*(x P+x S)=0 := by grind
    rcases mul_eq_zero.mp hf' with h | h
    · exact different hp hr hpr (CharTwo.add_eq_zero.mp h) (by grind)
    · exact different hp hs hps (CharTwo.add_eq_zero.mp h) (by grind)
  refine monic P Q R S hp hq hr hs ht ?_ h₁ h₂ h₃
  intro T hT
  rcases hT with heq | heq | heq | heq <;> subst T
  · rw [hyP]
    grind
  · rw [hyQ]
    grind
  · rw [hu,hf,hyR]
    grind
  · rw [hu,hf,hyS]
    grind

end BinaryCircle.Plane.Quartic
