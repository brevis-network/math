import BinaryCircle.QuarticMap

/-!
# The translated abscissae as quartic sections

Write b(P) = x(P)² + x(P) + y(P). For U = P+L, multiplication by
(x(P)+x(L))² expresses x(U) linearly in b(P) and x(P). The reverse
identity gives b(U). Together they determine all four jet rows.
-/

namespace BinaryCircle.Plane.Segre

open BinaryHecke BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2]
  [DecidableEq K] {A c : k} {P L : Point K A c}

def ordinate (P : Point K A c) : K := x P^2+x P+y P

omit [DecidableEq K] in
theorem ordinate_neg (P : Point K A c) : ordinate (-P) = ordinate P + x P := by
  rw [ordinate,x_neg,y_neg,ordinate]
  ring

omit [DecidableEq K] in
theorem ordinate_eq (hp : P ≠ 0) :
    ordinate P ^ 2 + x P * ordinate P =
      x P ^ 4 + algebraMap k K A * x P ^ 2 + algebraMap k K c ^ 2 := by
  have hw := affine P hp
  unfold Kloosterman.eqn at hw
  rw [ordinate,CharTwo.add_sq,CharTwo.add_sq]
  grind

theorem abscissa_sum (hp : P ≠ 0) (hl : L ≠ 0) (hs : P+L ≠ 0) :
    (x P+x L)^2 * x (P+L) = x L*ordinate P + ordinate L*x P := by
  by_cases he : x P+x L = 0
  · rcases pair P L hp hl (CharTwo.add_eq_zero.mp he) with he'|he'
    · rw [he,he']
      simp [mul_comm,CharTwo.add_self_eq_zero]
    exact (hs (add_eq_zero_iff_eq_neg.mpr he')).elim
  obtain ⟨hr,hx⟩ := secant P L hp hl he
  have hw := affine P hp
  have hv := affine L hl
  unfold Kloosterman.eqn at hw hv
  let r := (y P+y L)/(x P+x L)
  calc
    _ = (r*(x P+x L))^2 + (r*(x P+x L))*(x P+x L) +
        (x P+x L)^2*(x P+x L+algebraMap k K A) := by rw [hx]; unfold r; ring
    _ = _ := by
      unfold r
      rw [hr,CharTwo.add_sq,CharTwo.add_sq]
      unfold ordinate
      grind

private theorem symmetric (hp : P ≠ 0) (hl : L ≠ 0) (he : x P+x L ≠ 0) :
    (x P+x L)^2*x (P+L)^2 + x L*x P*x (P+L) =
      (x L*x P+algebraMap k K c)^2 := by
  obtain ⟨hr,hx⟩ := secant P L hp hl he
  have h := EvenCoordinates.symmetric_equation (affine P hp) (affine L hl) he hr hx
  unfold EvenCoordinates.translate at h
  rw [CharTwo.add_sq,CharTwo.add_sq,mul_pow]
  grind

omit [Algebra k K] [DecidableEq K] in
private theorem second_aux {a z t B D U A C : K} (ha : a ≠ 0)
    (hd : D^2+a*D = a^4+A*a^2+C^2)
    (hu : (z+a)^2*t = a*B+D*z)
    (hv : (t+a)^2*z = a*U+(D+a)*t)
    (he : (z+a)^2*t^2+a*z*t=(a*z+C)^2) :
    (z+a)^2*U + z^2*t = a*A*z + (D+a)*B := by
  have hv' : a*U = (t+a)^2*z + (D+a)*t := by rw [hv,CharTwo.add_cancel_right]
  have hw : (z+a)^2*(t+a)^2 + a*z*t = C^2+a^4 := by
    rw [CharTwo.add_sq,CharTwo.add_sq]
    rw [CharTwo.add_sq,CharTwo.add_sq,mul_pow] at he
    grind
  apply mul_left_cancel₀ ha
  calc
    _ = (z+a)^2*(a*U)+a*z^2*t := by ring
    _ = z*((z+a)^2*(t+a)^2+a*z*t)+(D+a)*((z+a)^2*t) := by rw [hv']; ring
    _ = _ := by rw [hw,hu]; grind

theorem ordinate_sum (hp : P ≠ 0) (hl : L ≠ 0) (ha : x L ≠ 0)
    (he : x P+x L ≠ 0) :
    (x P+x L)^2 * ordinate (P+L) + x P^2*x (P+L) =
      x L * algebraMap k K A * x P + (ordinate L+x L)*ordinate P := by
  have hs : P+L ≠ 0 := by
    intro h
    exact he (CharTwo.add_eq_zero.mpr (by rw [add_eq_zero_iff_eq_neg.mp h,x_neg]))
  have hv := abscissa_sum hs (neg_ne_zero.mpr hl) (by rwa [add_neg_cancel_right])
  rw [add_neg_cancel_right,x_neg,ordinate_neg] at hv
  exact second_aux ha (ordinate_eq hl) (abscissa_sum hp hl hs) hv (symmetric hp hl he)

theorem product (hp : P ≠ 0) (hl : L ≠ 0) (he : x P+x L ≠ 0) :
    (x P+x L)^2 * (x (P-L) * x (P+L)) = (x L*x P+algebraMap k K c)^2 := by
  have hs := sum_diff _ _ hp hl he
  have haux := (eq_div_iff (pow_ne_zero _ he)).mp hs
  rw [← symmetric hp hl he]
  calc
    _ = ((x (P+L)+x (P-L))*(x P+x L)^2)*x (P+L) - (x P+x L)^2*x (P+L)^2 := by ring
    _ = _ := by rw [haux,CharTwo.sub_eq_add]; ring

omit [Algebra k K] [DecidableEq K] in
private theorem product_aux {a z t u B D U V A C : K} (he : z+a ≠ 0)
    (hb : B^2+z*B=z^4+A*z^2+C^2)
    (ht : (z+a)^2*t=a*B+(D+a)*z) (hu : (z+a)^2*u=a*B+D*z)
    (ht' : (z+a)^2*V+z^2*t=a*A*z+D*B)
    (hu' : (z+a)^2*U+z^2*u=a*A*z+(D+a)*B)
    (hp : (z+a)^2*(t*u)=(a*z+C)^2) :
    (z+a)^2*(V*u+t*u+t*U)+z^2*(t*u)=a^2*z^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 he)
  calc
    _ = ((z+a)^2*V+z^2*t)*((z+a)^2*u) + ((z+a)^2*U+z^2*u)*((z+a)^2*t) +
        ((z+a)^2+z^2)*((z+a)^2*(t*u)) := by grind
    _ = _ := by
      rw [ht',hu',ht,hu,hp,CharTwo.add_sq,CharTwo.add_sq,mul_pow]
      clear he ht hu ht' hu' hp
      have hC : C^2 = B^2 + z*B + (z^4+A*z^2) := by rw [hb]; grind
      rw [hC]
      grind

theorem product_second (hp : P ≠ 0) (hl : L ≠ 0) (ha : x L ≠ 0) (he : x P+x L ≠ 0) :
    (x P+x L)^2*(ordinate (P-L)*x (P+L)+x (P-L)*x (P+L)+x (P-L)*ordinate (P+L)) +
      x P^2*(x (P-L)*x (P+L)) = x L^2*x P^2 := by
  have h₁ : P-L ≠ 0 := sub_ne_zero.mpr (fun h => he (by rw [h,CharTwo.add_self_eq_zero]))
  have h₂ : P+L ≠ 0 := by
    intro h
    exact he (CharTwo.add_eq_zero.mpr (by rw [add_eq_zero_iff_eq_neg.mp h,x_neg]))
  have ht := abscissa_sum hp (neg_ne_zero.mpr hl) (show P + -L ≠ 0 from h₁)
  have ht' := ordinate_sum hp (neg_ne_zero.mpr hl) (by rwa [x_neg]) (by rwa [x_neg])
  rw [x_neg,ordinate_neg,← sub_eq_add_neg] at ht ht'
  rw [CharTwo.add_cancel_right] at ht'
  exact product_aux he (ordinate_eq hp) ht (abscissa_sum hp hl h₂) ht'
    (ordinate_sum hp hl ha he) (product hp hl he)

end BinaryCircle.Plane.Segre
