import BinaryCircle.JetOps
import BinaryCircle.Double
import BinaryHecke.SecantCocycle

/-!
# The effect of two-torsion translation on projective jets

At an affine point of nonzero abscissa the projective reciprocal has
denominator equal to the local expansion of that abscissa. The secant
formula controls the second coefficient. The third then follows by
cancellation in characteristic two. The two exceptional points are
handled directly in their respective charts.
-/

namespace BinaryCircle.Plane.Jet

open BinaryHecke BinaryHecke.Model

variable {K : Type*} [Field K] {J L N : Jet K}

theorem UnitMul.refl (J : Jet K) : J.UnitMul J := by
  exact ⟨1,0,0,0,one_ne_zero,by simp,by simp,by simp,by simp⟩

theorem UnitMul.move (h : J.UnitMul L) (M : Mobius K) :
    (J.move M).UnitMul (L.move M) := by
  obtain ⟨a,b,c,d,ha,h₀,h₁,h₂,h₃⟩ := h
  refine ⟨a,b,c,d,ha,?_⟩
  simp only [Jet.move,h₀,h₁,h₂,h₃,M.apply_add,M.apply_smul,and_self]

theorem UnitMul.rescale (h : J.UnitMul L) {r : K} (hr : r ≠ 0)
    (h₀ : L.value = r • N.value) (h₁ : L.first = r • N.first)
    (h₂ : L.second = r • N.second) (h₃ : L.third = r • N.third) :
    J.UnitMul N := by
  obtain ⟨a,b,c,d,ha,ha₀,ha₁,ha₂,ha₃⟩ := h
  refine ⟨a*r,b*r,c*r,d*r,mul_ne_zero ha hr,?_⟩
  simp only [ha₀,ha₁,ha₂,ha₃,h₀,h₁,h₂,h₃,mul_smul,and_self]

theorem flip_move (J : Jet K) (M : Mobius K) :
    (J.move M).flip = J.flip.move M := by
  simp only [flip,move,M.apply_add]

variable [CharP K 2]

private theorem regular {x u c m n a : K} (hc : c ≠ 0) (h : u*x = c)
    (he : u*m + u*x + n*x = 0) :
    UnitMul (⟨(u,1),(u,0),(n,0),(n+a*u,0)⟩ : Jet K)
      ⟨(c,x),(0,x),(0,m),(0,m+a*x)⟩ := by
  have hu : u ≠ 0 := left_ne_zero_of_mul (h.symm ▸ hc : u*x ≠ 0)
  have h₀ : u/c*x = 1 := by rw [div_mul_eq_mul_div,h,div_self hc]
  have h₂ : u/c*m + u/c*x + n/c*x = 0 := by
    simp only [div_mul_eq_mul_div,← add_div,he,zero_div]
  have h₃ : u/c*(m+a*x) + u/c*m + n/c*x + (n+a*u)/c*x = 0 := by
    have ht : u*(m+a*x) + u*m + n*x + (n+a*u)*x = 0 := by
      calc
        _ = 2*(u*m+n*x+a*u*x) := by ring
        _ = _ := by rw [CharTwo.two_eq_zero,zero_mul]
    simp only [div_mul_eq_mul_div,← add_div,ht,zero_div]
  refine ⟨u/c,u/c,n/c,(n+a*u)/c,div_ne_zero hu hc,?_,?_,?_,?_⟩
  · ext <;> simp [div_mul_cancel₀ _ hc,h₀]
  · ext <;> simp [div_mul_cancel₀ _ hc,CharTwo.add_self_eq_zero]
  · ext <;> simp [div_mul_cancel₀ _ hc,h₂]
  · ext <;> simp [div_mul_cancel₀ _ hc,h₃]

private theorem second_relation {x y u w c r : K}
    (h : u*x = c) (hr : r*x = y+c) (hw : w = y+r*(x+u)+u) :
    u*(x^2+x+y) + u*x + (u^2+u+w)*x = 0 := by
  calc
    _ = (x+u)*(u*x+y+r*x) + 2*(2*(x*u)) := by rw [hw]; ring
    _ = 0 := by
      rw [hr,h,add_comm c y,CharTwo.add_self_eq_zero,mul_zero,CharTwo.two_eq_zero,
        zero_mul,add_zero]

variable {k : Type*} [Field k] [Algebra k K] {A C : k}

omit [CharP K 2] in
theorem horizontal_of_ne_zero {P : Point K A C} (hp : P ≠ 0) :
    horizontal P = ⟨(x P,1),(x P,0),(x P^2+x P+y P,0),
      (x P^2+x P+y P+algebraMap k K A*x P,0)⟩ := by
  cases P with
  | zero => exact (hp rfl).elim
  | some _ _ _ => rfl

theorem horizontal_neg (P : Point K A C) :
    horizontal (-P) = (horizontal P).flip := by
  classical
  by_cases hp : P = 0
  · subst P
    change horizontal (0 : Point K A C) = _
    simp [show horizontal (0 : Point K A C) = ⟨(1,0),0,(0,1),(0,1)⟩ from rfl,flip]
  rw [horizontal_of_ne_zero (neg_ne_zero.mpr hp),horizontal_of_ne_zero hp,x_neg,y_neg]
  simp only [flip,Prod.mk_add_mk,add_zero,add_assoc,add_comm (x P) (algebraMap k K A*x P)]

variable [DecidableEq K]

theorem horizontal_translate (hc : algebraMap k K C ≠ 0)
    {W : Point K A C} (hw : W ≠ 0) (h₂ : 2 • W = 0) (P : Point K A C) :
    (horizontal (P+W)).UnitMul
      ((horizontal P).move (Mobius.reciprocal (algebraMap k K C) hc)) := by
  have hx := (x_eq_zero_iff W).mpr h₂
  have hy : y W = algebraMap k K C := by
    apply CharTwo.sq_injective
    simpa [Kloosterman.eqn,hx] using affine W hw
  have hneg : -W = W := by
    rw [two_nsmul,add_eq_zero_iff_eq_neg] at h₂
    exact h₂.symm
  have hzero : horizontal (0 : Point K A C) = ⟨(1,0),0,(0,1),(0,1)⟩ := rfl
  have hW : horizontal W = ⟨(0,1),0,(algebraMap k K C,0),(algebraMap k K C,0)⟩ := by
    rw [horizontal_of_ne_zero hw,hx,hy]
    simp
  by_cases hp : P = 0
  · subst P
    have he : (horizontal (0 : Point K A C)).move (Mobius.reciprocal _ hc) = horizontal W := by
      rw [hW,hzero]
      simp [move,Mobius.reciprocal_apply]
    rw [zero_add,he]
    exact UnitMul.refl _
  by_cases hpx : x P = 0
  · have he : P = W := (pair _ _ hp hw (hpx.trans hx.symm)).elim id (·.trans hneg)
    subst P
    rw [← two_nsmul,h₂,hzero,hW]
    apply (UnitMul.refl _).rescale (inv_ne_zero hc) <;>
      simp [move,Mobius.reciprocal_apply,Algebra.smul_def,hc]
  have hn : P+W ≠ 0 := by
    intro h
    exact hpx (by rw [add_eq_zero_iff_eq_neg.mp h,hneg,hx])
  have ho : addOrderOf W = 2*1 := by rw [mul_one]; exact addOrderOf_eq_prime h₂ hw
  have h := PairedSum.midpoint_translate W P (by decide : 0 < 1) ho hp hpx
  rw [one_smul,eq_div_iff hpx] at h
  have he : x P + x W ≠ 0 := by rw [hx,add_zero]; exact hpx
  have hr := SecantCocycle.slope_mul P W he
  rw [hx,hy,add_zero] at hr
  have hy' := SecantCocycle.ordinate P W hp hw he
  rw [horizontal_of_ne_zero hn,horizontal_of_ne_zero hp]
  simp only [move,Mobius.reciprocal_apply,mul_zero,mul_one]
  exact regular hc h (second_relation h hr hy')

omit [DecidableEq K] in
theorem conj_flip {q : ℕ} (hp : ∃ m : ℕ, q = 2^m) (J : Jet K) :
    J.flip.conj q = (J.conj q).flip := by
  simp only [flip,conj,bar,Prod.fst_add,Prod.snd_add,Plane.add_pow hp,Prod.mk_add_mk]

omit [CharP K 2] [DecidableEq K] in
@[simp] theorem move_id (J : Jet K) : J.move (Mobius.id K) = J := by simp [move]

variable [Fintype k] [CharP k 2]

private theorem binary (k : Type*) [Field k] [Fintype k] [CharP k 2] :
    ∃ m : ℕ, Fintype.card k = 2^m := by
  obtain ⟨m,_,hm⟩ := FiniteField.card k 2
  exact ⟨m,hm⟩

theorem horizontal_pi (P : Point K A C) :
    horizontal (π K A C P) = (horizontal P).conj (Fintype.card k) := by
  have hq := (Fintype.card_pos (α := k)).ne'
  cases P with
  | zero =>
    change horizontal (π K A C 0) = (horizontal (0 : Point K A C)).conj (Fintype.card k)
    rw [map_zero]
    simp [show horizontal (0 : Point K A C) = ⟨(1,0),0,(0,1),(0,1)⟩ from rfl,conj,bar,
      zero_pow hq]
    rfl
  | some z w h =>
    have hA : (algebraMap k K A)^Fintype.card k = algebraMap k K A := by
      rw [← map_pow,FiniteField.pow_card]
    rw [π,WeierstrassCurve.Affine.Point.map_some]
    simp only [horizontal,conj,bar,Plane.add_pow (binary k),mul_pow,hA,
      pow_right_comm z 2,one_pow,zero_pow hq]
    rfl

/-- The same matrix which descends the coordinate also descends its
first four homogeneous coefficients up to a unit series. -/
theorem horizontal_descent (H : Point K A C) (hc : C ≠ 0)
    (h : π K A C (2 • H) = 2 • H) (P : Point K A C) :
    ((horizontal (π K A C P + (π K A C H-H))).move (coverMatrix H hc)).UnitMul
      (((horizontal P).move (coverMatrix H hc)).conj (Fintype.card k)) := by
  unfold coverMatrix
  split
  next hz =>
    rw [(parameter_fixed_iff H).mp hz,sub_self,add_zero,horizontal_pi,move_id,move_id]
    exact UnitMul.refl _
  next hz =>
    let r := algebraMap k K (C^(Fintype.card k / 2))
    have hr : r ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).mpr (pow_ne_zero _ hc)
    have hrq : r^Fintype.card k = r := by unfold r; rw [← map_pow,FiniteField.pow_card]
    have hrc : r^2 = algebraMap k K C := by
      have hd : 2 ∣ Fintype.card k :=
        Nat.dvd_of_mod_eq_zero (FiniteField.even_card_of_char_two (ringChar.eq k 2))
      unfold r
      rw [← map_pow,← pow_mul,Nat.div_mul_cancel hd,FiniteField.pow_card]
    have hzq := parameter_quadratic H (half_quadratic H h)
    have hC : algebraMap k K C ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).mpr hc
    have hw : π K A C H - H ≠ 0 := sub_ne_zero.mpr (mt (parameter_fixed_iff H).mpr hz)
    let M := Mobius.descent (Fintype.card k) r (parameter H) hr hz
    have htr := (horizontal_translate hC hw (half_defect H h) (π K A C P)).move M
    rw [horizontal_pi] at htr
    apply htr.rescale hr <;> exact Mobius.descent_apply (binary k) hC hr hz hrq hzq hrc _

theorem horizontal_twist (H : Point K A C) (hc : C ≠ 0)
    (h : π K A C (2 • H) = 2 • H) (P : Point K A C) :
    ((horizontal (-π K A C P + (π K A C H-H))).move (coverMatrix H hc)).UnitMul
      ((((horizontal P).move (coverMatrix H hc)).conj (Fintype.card k)).flip) := by
  have he := horizontal_descent H hc h (-P)
  rw [map_neg,horizontal_neg,← flip_move,conj_flip (binary k)] at he
  exact he

end BinaryCircle.Plane.Jet
