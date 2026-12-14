import BinaryCircle.FourRows
import BinaryHecke.SecantCocycle
import BinaryHecke.KummerLaw

/-!
# Chords on the ordinary binary curve

For a secant or a tangent line `y = m x + b`, the sum of its three
abscissae equals `m² + m + A`, and their second elementary symmetric
function equals `b`. This includes every nonvertical tangent.
-/

namespace BinaryCircle.Plane.Quartic

open BinaryHecke.Model WeierstrassCurve
open scoped WeierstrassCurve.Affine

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A C : k}
  [CharP K 2] [DecidableEq K]

omit [DecidableEq K] in
private theorem intercept {p q y z a c m : K}
    (hp : BinaryHecke.Kloosterman.eqn a c p y)
    (hq : BinaryHecke.Kloosterman.eqn a c q z)
    (hne : p+q ≠ 0) (hm : m*(p+q)=y+z) :
    y + m*p = p*q + (m^2+m+p+q+a)*(p+q) := by
  unfold BinaryHecke.Kloosterman.eqn at hp hq
  have hh : (m*(p+q))^2 = (y+z)^2 := congrArg (fun t => t^2) hm
  apply mul_right_cancel₀ hne
  grind

private theorem tangent (P : Point K A C) (hp : P ≠ 0) (hs : P + P ≠ 0) :
    ∃ m : K, x (P+P) = m^2+m+algebraMap k K A ∧
      y P = m*x P + (x P)^2 ∧
      y (P+P) + x (P+P) = m*x (P+P)+(x P)^2 := by
  have hx : x P ≠ 0 := by rwa [ne_eq,x_eq_zero_iff,two_nsmul]
  cases P with
  | zero => exact (hp rfl).elim
  | some z w h =>
    change z ≠ 0 at hx
    let W := (curve A C)⁄K
    have he : W.negY z w = w + z := y_neg (.some z w h : Point K A C)
    have hy : w ≠ W.negY z w := by rw [he]; simpa using hx
    have h3 : (3 : K) = 1 := by
      rw [show (3 : K) = 2+1 by norm_num,CharTwo.two_eq_zero,zero_add]
    let m := (z^2+w)/z
    have hm : m*z = z^2+w := div_mul_cancel₀ _ hx
    have hsl : W.slope z z w w = m := by
      rw [Affine.slope_of_Y_ne rfl hy,he,h3,CharTwo.two_eq_zero (R:=K),
        CharTwo.sub_eq_add,CharTwo.sub_eq_add,CharTwo.add_cancel_left]
      simp [W,m,curve,baseChange,map]
    rw [Affine.Point.add_self_of_Y_ne hy]
    refine ⟨m,?_⟩
    have ha₁ : W.a₁ = 1 := map_one (algebraMap k K)
    have ha₂ : W.a₂ = algebraMap k K A := rfl
    have ha₃ : W.a₃ = 0 := map_zero (algebraMap k K)
    simp only [x,y,Affine.addY,Affine.negY,Affine.negAddY,hsl,
      Affine.addX,ha₁,ha₂,ha₃,CharTwo.sub_eq_add,CharTwo.neg_eq]
    grind

theorem chord (P Q : Point K A C) (hp : P ≠ 0) (hq : Q ≠ 0) (hs : P + Q ≠ 0) :
    ∃ m b : K, x P+x Q+x (P+Q) = m^2+m+algebraMap k K A ∧
      b = x P*x Q + x (P+Q)*(x P+x Q) ∧
      y P = m*x P+b ∧ y Q = m*x Q+b ∧ y (P+Q)+x (P+Q) = m*x (P+Q)+b := by
  by_cases he : x P = x Q
  · rcases BinaryHecke.Model.pair P Q hp hq he with heq | heq
    · subst Q
      obtain ⟨m,hm,hy,hz⟩ := tangent P hp hs
      exact ⟨m,(x P)^2,by grind,by grind,hy,hy,hz⟩
    · exact (hs (add_eq_zero_iff_eq_neg.mpr heq)).elim
  have hn := mt CharTwo.add_eq_zero.mp he
  let m := BinaryHecke.SecantCocycle.slope P Q
  have hm : m*(x P+x Q)=y P+y Q := (secant P Q hp hq hn).1
  have hz : x (P+Q) = m^2+m+x P+x Q+algebraMap k K A := (secant P Q hp hq hn).2
  have hy : y (P+Q) = y P + m*(x P+x (P+Q)) + x (P+Q) :=
    BinaryHecke.SecantCocycle.ordinate P Q hp hq hn
  have hb := intercept (affine P hp) (affine Q hq) hn hm
  refine ⟨m,y P+m*x P,by grind,by rw [hz,hb],by grind,by grind,by grind⟩

end BinaryCircle.Plane.Quartic
