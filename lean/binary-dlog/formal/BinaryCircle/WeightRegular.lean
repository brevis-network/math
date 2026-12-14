import BinaryCircle.ParameterRep
import BinaryCircle.EvaluateAt

/-!
# The local order recovered from regularity

At an affine point, having nonnegative order is equivalent to having
a representative with denominator nonzero there. Thus an isomorphism
of function fields identifying local regularity preserves normalized
orders. This criterion handles all affine translations.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine FreeAbelianGroup

variable {k : Type*} [Field k] [DecidableEq k] {W : Affine k} [IsAlgClosed k] [W.IsElliptic]
  {U : W.Point}

theorem affine_order (hU : U ≠ 0) {a : W.CoordinateRing} (ha : a ≠ 0) :
    0 ≤ coeff U (divisor (fromRing a ha)) ∧
    (ev U hU a ≠ 0 → coeff U (divisor (fromRing a ha)) = 0) := by
  obtain ⟨s,_,hs⟩ := factor_ideal W (Ideal.span {a}) (mt Ideal.span_singleton_eq_bot.mp ha)
  rw [(finite_rep a ha s hs).complete.divisor_eq,map_sub,map_zsmul,finiteDiv_coeff,
    coeff_point,if_neg hU,smul_zero,sub_zero]
  refine ⟨by omega,fun h => ?_⟩
  have hn : U ∉ s := by
    intro hmem
    have hlo : Ideal.span {a} ≤ integral U := by
      rw [hs,(integral_max hU).isPrime.multiset_prod_le]
      exact ⟨integral U,Multiset.mem_map.mpr ⟨U,hmem,rfl⟩,le_rfl⟩
    apply h
    rw [← RingHom.mem_ker,ev_kernel]
    exact hlo (Ideal.subset_span (Set.mem_singleton a))
  rw [Multiset.count_eq_zero.mpr hn, Nat.cast_zero]

theorem regular_nonnegative (hU : U ≠ 0) {f : W.FunctionFieldˣ} {c : k}
    (he : Regular (ev U hU) f.val c) : 0 ≤ coeff U (divisor f) := by
  obtain ⟨a,b,hb,h,_⟩ := he
  have hb' : b ≠ 0 := by rintro rfl; exact hb (map_zero _)
  have hm : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb'
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact mul_ne_zero f.ne_zero hm h.symm
  have hf : f = fromRing a ha / fromRing b hb' := by
    apply Units.ext
    rw [Units.val_div_eq_div_val]
    exact ((div_eq_iff hm).mpr h).symm
  rw [hf,divisor_div,map_sub,(affine_order hU hb').2 hb,sub_zero]
  exact (affine_order hU ha).1

omit [IsAlgClosed k] [W.IsElliptic] in
theorem denominator_avoids (hU : U ≠ 0) {Z : FreeAbelianGroup W.Point}
    (hn : 0 ≤ coeff U Z) :
    ¬ (∏ x ∈ Z.support, integral x ^ (-coeff x Z).toNat) ≤ RingHom.ker (ev U hU) := by
  rw [ev_kernel]
  have hm : (integral U).IsPrime := (integral_max hU).isPrime
  intro h
  obtain ⟨x,_,he⟩ := hm.prod_le.mp h
  have he' := integral_le hU (Ideal.IsPrime.le_of_pow_le he)
  rw [he',show (-coeff U Z).toNat = 0 by omega,pow_zero,Ideal.one_eq_top] at he
  exact hm.ne_top (top_unique he)

omit [IsAlgClosed k] [W.IsElliptic] in
theorem Represents.regular {f : W.FunctionFieldˣ} {Z : FreeAbelianGroup W.Point}
    (hf : Represents id Z f) (hU : U ≠ 0) (hn : 0 ≤ coeff U Z) :
    ∃ c, Regular (ev U hU) f.val c := by
  obtain ⟨b,hb,hb'⟩ := Set.not_subset.mp (denominator_avoids hU hn)
  change ev U hU b ≠ 0 at hb'
  obtain ⟨a,_,he⟩ := At.move (coe_product id Z.support (fun x => (coeff x Z).toNat))
    (coe_product id Z.support (fun x => (-coeff x Z).toNat)) (ratio_product hf) hb
  exact ⟨ev U hU a / ev U hU b,a,b,hb',he,(div_mul_cancel₀ _ hb').symm⟩

theorem regular_iff (hU : U ≠ 0) (f : W.FunctionFieldˣ) :
    (∃ c, Regular (ev U hU) f.val c) ↔ 0 ≤ coeff U (divisor f) :=
  ⟨fun ⟨_,h⟩ => regular_nonnegative hU h, (rep_divisor f).1.regular hU⟩

/-- Two surjective integer-valued homomorphisms with the same
nonnegative cone must coincide. -/
theorem normalized {M : Type*} [AddCommGroup M] (v w : M →+ ℤ)
    (hv : ∃ x, v x = 1) (hw : ∃ y, w y = 1)
    (he : ∀ x, 0 ≤ v x ↔ 0 ≤ w x) : v = w := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨y,hy⟩ := hw
  have hzero (z : M) (hz : v z = 0) : w z = 0 := by
    have h₁ := (he z).mp hz.ge
    have h₂ := (he (-z)).mp (by rw [map_neg,hz,neg_zero])
    rw [map_neg] at h₂
    omega
  have hmul (z : M) : w z = v z * w x := by
    have hh := hzero (z-v z • x) (by rw [map_sub,map_zsmul,smul_eq_mul,hx,mul_one,sub_self])
    rw [map_sub,map_zsmul,smul_eq_mul] at hh
    exact sub_eq_zero.mp hh
  have hm : w x ∣ 1 := ⟨v y, by rw [mul_comm,← hmul,hy]⟩
  have hp : 0 ≤ w x := (he x).mp (by rw [hx]; decide)
  have hu : w x = 1 := by
    have hd : (w x).natAbs = 1 := Nat.dvd_one.mp (Int.natAbs_dvd_natAbs.mpr hm)
    omega
  ext z
  rw [hmul,hu,mul_one]

def orders (U : W.Point) : Additive W.FunctionFieldˣ →+ ℤ where
  toFun f := coeff U (divisor f.toMul)
  map_zero' := by change coeff U (divisor (1 : W.FunctionFieldˣ)) = _; rw [divisor_one,map_zero]
  map_add' f g := by rw [toMul_add,divisor_mul,map_add]

theorem order_one (hU : U ≠ 0) {V : W.Point} (hn : V ≠ 0) (hne : U ≠ V) :
    ∃ f, orders U f = 1 := by
  let Z := of U + of V - of (U+V) - of 0
  have hc : cls₁ W.Point Z = 0 := by
    simp only [Z,cls₁,map_sub,map_add,lift_apply_of,id_eq,sub_self]
  have hd : deg₁ W.Point Z = 0 := by
    unfold Z
    rw [deg₁,map_sub,map_sub,map_add,lift_apply_of,lift_apply_of,lift_apply_of,lift_apply_of]
    decide
  obtain ⟨f,hf⟩ := (principal_target Z).mpr hc
  refine ⟨Additive.ofMul f,?_⟩
  change coeff U (divisor f) = 1
  have hs : U ≠ U+V := fun h => hn (add_left_cancel ((add_zero U).trans h)).symm
  rw [(show Rep f Z from ⟨hf,hd⟩).divisor_eq]
  simp [Z,coeff_point,hne,hs,hU]

theorem orders_preserved {V : W.Point} (hU : U ≠ 0) (hV : V ≠ 0)
    (hu : ∃ f, orders U f = 1) (hv : ∃ f, orders V f = 1)
    (e : W.FunctionField ≃+* W.FunctionField)
    (he : ∀ f : W.FunctionFieldˣ, (∃ c, Regular (ev U hU) f.val c) ↔
      (∃ c, Regular (ev V hV) (e f.val) c)) (f : W.FunctionFieldˣ) :
    coeff V (divisor (Units.map e.toRingHom f)) = coeff U (divisor f) := by
  let m := Units.map e.toRingHom.toMonoidHom
  have h : orders U = (orders V).comp m.toAdditive := by
    apply normalized _ _ hu
    · obtain ⟨g,hg⟩ := hv
      refine ⟨Additive.ofMul (Units.map e.symm.toRingHom g.toMul),?_⟩
      have hm : m (Units.map e.symm.toRingHom g.toMul) = g.toMul :=
        Units.ext (e.apply_symm_apply _)
      change orders V (Additive.ofMul (m (Units.map e.symm.toRingHom g.toMul))) = _
      rw [hm]
      exact hg
    · intro z
      change 0 ≤ coeff U (divisor z.toMul) ↔ 0 ≤ coeff V (divisor (m z.toMul))
      rw [← regular_iff hU,← regular_iff hV]
      exact he _
  exact (DFunLike.congr_fun h (Additive.ofMul f)).symm

end BinaryCircle.Weight.Divisors.Weierstrass
