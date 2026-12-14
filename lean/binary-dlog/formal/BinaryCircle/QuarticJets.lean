import BinaryCircle.QuarticShift

/-!
# Transfer of local vanishing from the quartic to the two projections

On the ordinary open chart, multiplying the product of the projective
pairs by (x+a)² changes it into the four quartic sections. At infinity
the two descriptions coincide after the prescribed normalization.
At a pole of a projection the other coordinate provides the needed
unit. All calculations retain coefficients through order three.
-/

namespace BinaryCircle.Plane.Segre

open BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
  {A c : k} {P L : Point K A c}

def quarticValue (B : Raw K) (P L : Point K A c) (n : ℕ) : K :=
  hit (convert (x L) (ordinate L) (algebraMap k K c) B) (quartic P n)

def segreValue (B : Raw K) (P L : Point K A c) (n : ℕ) : K :=
  hit B ((Jet.horizontal (P-L)).row (Jet.horizontal (P+L)) n)

omit [DecidableEq K] in
theorem quartic_finite (B : Raw K) (hp : P ≠ 0) (L : Point K A c) :
    let F := quarticValue B P L
    let z := x P
    let a := x L
    let w := ordinate P
    let D := ordinate L
    let u := algebraMap k K A
    F 0 = B.e*(a*z+algebraMap k K c)^2 + B.t*(a*w+(D+a)*z) +
      B.u*(a*w+D*z) + B.f*(z+a)^2 ∧
    F 1 = B.t*(a*w+(D+a)*z) + B.u*(a*w+D*z) ∧
    F 2 = B.e*(a^2*z^2) + B.t*(a*u*z+D*w) + B.u*(a*u*z+(D+a)*w) + B.f*z^2 ∧
    F 3 = B.t*(a*u*z+D*w) + B.u*(a*u*z+(D+a)*w) + u*F 1 := by
  cases P with
  | zero => exact (hp rfl).elim
  | some z v h =>
    dsimp only
    unfold quarticValue
    generalize ordinate L = D
    generalize x L = a
    simp [convert,quartic,hit,ordinate,x,y,CharTwo.add_sq]
    grind

omit [DecidableEq K] [CharP K 2] in
private theorem horizontal_finite (hp : P ≠ 0) :
    Jet.horizontal P = ⟨(x P,1),(x P,0),(ordinate P,0),
      (ordinate P+algebraMap k K A*x P,0)⟩ := by
  cases P with
  | zero => exact (hp rfl).elim
  | some _ _ _ => rfl

theorem segre_finite (B : Raw K) (hp : P-L ≠ 0) (hq : P+L ≠ 0) :
    let G := segreValue B P L
    let t := x (P-L)
    let u := x (P+L)
    let v := ordinate (P-L)
    let w := ordinate (P+L)
    G 0 = B.e*(t*u) + B.t*t + B.u*u + B.f ∧
    G 1 = B.t*t + B.u*u ∧
    G 2 = B.e*(v*u+t*u+t*w) + B.t*v + B.u*w ∧
    G 3 = B.t*v + B.u*w + algebraMap k K A*G 1 := by
  dsimp only
  simp only [segreValue,horizontal_finite hp,horizontal_finite hq,Jet.row,hit_add,hit_segre]
  grind

theorem generic (B : Raw K) (hp : P ≠ 0) (hl : L ≠ 0) (ha : x L ≠ 0)
    (he : x P+x L ≠ 0) :
    Follows (quarticValue B P L) (segreValue B P L) := by
  have h₁ : P-L ≠ 0 := sub_ne_zero.mpr (fun h => he (by rw [h,CharTwo.add_self_eq_zero]))
  have h₂ : P+L ≠ 0 := by
    intro h
    exact he (CharTwo.add_eq_zero.mpr (by rw [add_eq_zero_iff_eq_neg.mp h,x_neg]))
  have ht := abscissa_sum hp (neg_ne_zero.mpr hl) (show P + -L ≠ 0 from h₁)
  have ht' := ordinate_sum hp (neg_ne_zero.mpr hl) (by rwa [x_neg]) (by rwa [x_neg])
  rw [x_neg,ordinate_neg,← sub_eq_add_neg] at ht ht'
  rw [CharTwo.add_cancel_right] at ht'
  have hu := abscissa_sum hp hl h₂
  have hu' := ordinate_sum hp hl ha he
  have hprod := product hp hl he
  have hprod' := product_second hp hl ha he
  obtain ⟨f₀,f₁,f₂,f₃⟩ := quartic_finite B hp L
  obtain ⟨g₀,g₁,g₂,g₃⟩ := segre_finite B h₁ h₂
  apply follows 0 (x P^2) 0 (pow_ne_zero 2 he)
  · rw [f₀,g₀,← hprod,← ht,← hu]
    ring
  · rw [f₁,g₁,← ht,← hu]
    ring
  · rw [f₂,g₂,g₀,← hprod',← ht',← hu']
    ring
  · rw [f₃,g₃,f₁,g₁,← ht',← hu',← ht,← hu]
    ring

theorem at_origin (B : Raw K) (hl : L ≠ 0) :
    Follows (quarticValue B 0 L) (segreValue B 0 L) := by
  have he (n : ℕ) (hn : n < 4) : segreValue B 0 L n = quarticValue B 0 L n := by
    rw [segreValue,zero_sub,zero_add,horizontal_finite (neg_ne_zero.mpr hl),horizontal_finite hl,
      x_neg,ordinate_neg,quarticValue]
    generalize ordinate L = D
    generalize x L = a
    rw [WeierstrassCurve.Affine.Point.zero_def]
    interval_cases n <;>
      simp [Jet.row,convert,quartic,hit,segre] <;> grind
  exact ⟨fun n hn h => (he n hn).trans (h n le_rfl),
    fun n hn h => (he n hn).symm.trans (h n le_rfl)⟩

private theorem at_pole_rows (B : Raw K) (h₂ : L+L ≠ 0) :
    let G := segreValue B L L
    let u := x (L+L)
    let w := ordinate (L+L)
    G 0 = B.e*u+B.t ∧ G 1 = B.e*u ∧
    G 2 = B.e*w+B.u*u+B.f ∧ G 3 = B.e*(w+algebraMap k K A*u)+B.f := by
  dsimp only
  simp only [segreValue,sub_self,horizontal_finite h₂,Jet.row,hit_add,hit_segre]
  simp [Jet.horizontal]
  grind

omit [DecidableEq K] in
private theorem at_pole_aux {a D c u v A : K} (hd : D^2+a*D=a^4+A*a^2+c^2)
    (hx : a^2*u=(a^2+c)^2) (hy : (u+a)^2*a=a*v+(D+a)*u) :
    a*A*a+(D+a)*D = a^2*u ∧
    a^2*(v+u)+(a*A*a+D*D)*u = a^2*a^2 := by
  have he : a*A*a+(D+a)*D = a^2*u := by rw [hx,CharTwo.add_sq]; grind
  refine ⟨he,?_⟩
  rw [CharTwo.add_sq] at hy
  clear hx hd
  have hv : a^2*v = a*( (u^2+a^2)*a + (D+a)*u ) := by
    rw [hy,CharTwo.add_cancel_right]
    ring
  rw [mul_add,hv]
  have hu : a*A*a+D*D = a^2*u+a*D := by rw [← he]; grind
  rw [hu]
  grind

theorem at_pole (B : Raw K) (hl : L ≠ 0) (ha : x L ≠ 0) :
    Follows (quarticValue B L L) (segreValue B L L) := by
  have h₂ : L+L ≠ 0 := by rw [← two_nsmul]; exact mt (x_eq_zero_iff L).mpr ha
  have hx : x L^2*x (L+L) = (x L^2 + algebraMap k K c)^2 := by
    rw [← two_nsmul,double _ hl ha,← mul_pow,mul_add,mul_div_cancel₀ _ ha,sq (x L)]
  have hy := abscissa_sum h₂ (neg_ne_zero.mpr hl) (by rwa [add_neg_cancel_right])
  rw [add_neg_cancel_right,x_neg,ordinate_neg] at hy
  obtain ⟨hu,hv⟩ := at_pole_aux (ordinate_eq hl) hx hy
  obtain ⟨f₀,f₁,f₂,f₃⟩ := quartic_finite B hl L
  obtain ⟨g₀,g₁,g₂,g₃⟩ := at_pole_rows B h₂
  apply follows (x L^2) (x L*algebraMap k K A*x L+ordinate L*ordinate L) (ordinate L^2)
    (pow_ne_zero 2 ha)
  · rw [f₀,g₀,← sq (x L),← hx]
    grind
  · rw [f₁,g₁,g₀]
    grind
  · rw [f₂,g₂,g₁,g₀,hu]
    clear f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ hx hy hu
    grind
  · rw [f₃,f₁,g₃,g₂,g₁,g₀,hu]
    clear f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ hx hy hu hv
    grind

theorem transfer (B : Raw K) (P L : Point K A c) (ha : x L ≠ 0) :
    Follows (quarticValue B P L) (segreValue B P L) := by
  have hl : L ≠ 0 := fun h => ha (by rw [h]; rfl)
  by_cases hp : P = 0
  · subst P
    exact at_origin B hl
  by_cases he : x P + x L = 0
  · rcases pair _ _ hp hl (CharTwo.add_eq_zero.mp he) with h|h
    · subst P
      exact at_pole B hl ha
    subst P
    have hf := at_pole (swap B) (neg_ne_zero.mpr hl) (by rwa [x_neg])
    have h₁ : quarticValue (swap B) (-L) (-L) = quarticValue B (-L) L := by
      funext i
      rw [quarticValue,x_neg,ordinate_neg,convert_swap]
      rfl
    have h₂ : segreValue (swap B) (-L) (-L) = segreValue B (-L) L := by
      funext i
      rw [segreValue,segreValue,sub_neg_eq_add,sub_eq_add_neg,swap_row]
    rwa [h₁,h₂] at hf
  exact generic B hp hl ha he

end BinaryCircle.Plane.Segre
