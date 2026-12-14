import BinaryHecke.AntiBasic
import BinaryHecke.Orbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From anti-rational logarithms to the quadratic common-power table

The trace test excludes rational points in the desired fibres. Frobenius
must therefore act by negation there. A common unit in the logarithm
coordinates can be absorbed into the choice of generator.
-/

namespace BinaryHecke.Anti

open BinaryLog

variable {q d k s B S L : ℕ} {E K I : Type*} [AddCommGroup E] [Field K] [Field I]

section Trace

variable [CharP K 2] {A C c z : K}

private theorem complete_square {y : K} (hz : z ≠ 0)
    (he : y^2 + z*y = z^3 + A*z^2 + C^2) :
    ((y+C)/z)^2 + (y+C)/z = z + A + C/z := by
  rw [div_pow,add_sq,CharTwo.two_eq_zero (R := K),zero_mul,zero_mul,add_zero]
  field_simp
  calc
    _ = (y^2 + z*y) + C^2 + z*C := by ring
    _ = _ := by rw [he,add_assoc _ (C^2) (C^2),CharTwo.add_self_eq_zero,add_zero]; ring

/-- The two points above an abscissa of trace one are exchanged by
Frobenius. Only the existence of a point and the equation for rational
points are used here. -/
theorem lift_of_trace (D : Elliptic.Data q d E K) (hcurve : Curve D A C)
    (hq : q = 2^k) (hC : C^q = C)
    (hn : z ≠ 0) (hz : z ^ q = z) (ht : Orbit.tr k (z + A + C/z) = 1) :
    ∃ V : E, V ≠ 0 ∧ D.π V = -V ∧ D.x V = z := by
  obtain ⟨V,hV,hx⟩ := hcurve.lift z hn hz
  have hcoord : D.x (D.π V) = D.x V := by rw [D.coord _ hV,hx,hz]
  have hnπ := D.frob_ne _ hV
  refine ⟨V,hV,?_,hx⟩
  rcases D.pair _ _ hnπ hV hcoord with hrat | hanti
  · obtain ⟨y,hy,he⟩ := hcurve.rational V hV hrat
    rw [hx] at he
    have hfix : ((y+C)/z) ^ (2^k) = (y+C)/z := by
      rw [div_pow,add_pow_char_pow,← hq,hy,hC,hz]
    rw [← complete_square hn he, Orbit.tr_fixed hfix] at ht
    exact (zero_ne_one ht).elim
  · exact hanti

/-- The affine line prescribed by the scalar construction consists of
anti-rational abscissae. -/
theorem lift_line [Fintype I] (D : Elliptic.Data (s^8) d E K) (hcurve : Curve D A C)
    (hs : s = 2^k) (hC : C^(s^8) = C) (hmv : C^(s^4) ≠ C)
    (hc : c^(s^4) = c) (hc₂ : c^(s^2) ≠ c)
    (ht : Orbit.tr (4*k) c = 1 + Orbit.tr (8*k) A)
    (hI : Fintype.card I = s^2) (e : I →+* K) :
    ∃ V : I → E, ∀ i, V i ≠ 0 ∧ D.π (V i) = -V i ∧
      D.x (V i) = Orbit.scalar s C * (e i + c) := by
  have hq : s^8 = 2^(8*k) := by rw [hs,mul_comm, pow_mul]
  refine Classical.axiomOfChoice (β := fun _ : I => E) (r := fun i V =>
    V ≠ 0 ∧ D.π V = -V ∧ D.x V = Orbit.scalar s C * (e i + c)) ?_
  intro i
  have hy : (e i)^(s^2) = e i := by rw [← map_pow,← hI,FiniteField.pow_card]
  obtain ⟨hn,hz,htr⟩ := Orbit.line_anti hs hC hmv hc hc₂ ht hy
  exact lift_of_trace D hcurve hq hC hn hz htr

end Trace

section Exponent

variable [NeZero L]

omit [NeZero L] in
private theorem pow_eq {γ : K} (hγ : orderOf γ = L) {i j : ℕ}
    (he : (i : ZMod L) = j) : γ^i = γ^j :=
  pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
    (hγ ▸ pow_orderOf_eq_one γ)

private theorem unit_rescale (γ : K) (hγ : orderOf γ = L)
    (t : ZMod L) (ht : IsUnit t) :
    ∃ g : K, orderOf g = L ∧ ∀ a : ZMod L, g^(t*a).val = γ^a.val := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv'.mp ht
  let g := γ^u.val
  have hgt : g^t.val = γ := by
    unfold g
    rw [← pow_mul]
    exact (pow_eq hγ (i := u.val*t.val) (j := 1) (by
      rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,hu,Nat.cast_one])).trans (pow_one γ)
  have hper : g^L = 1 := by
    have h : γ^L = 1 := hγ ▸ pow_orderOf_eq_one γ
    rw [show g = γ ^ u.val from rfl, pow_right_comm, h, one_pow]
  have ho : orderOf g = L := by
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hper)
    rw [← hγ]
    apply orderOf_dvd_of_pow_eq_one
    rw [← hgt, pow_right_comm g, pow_orderOf_eq_one, one_pow]
  refine ⟨g,ho,fun a => ?_⟩
  unfold g
  rw [← pow_mul]
  apply pow_eq hγ
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val,← mul_assoc,hu,one_mul]

private theorem combine_logs (γ : K) (hγ : orderOf γ = L) (a b c : ZMod L) :
    γ ^ (a+b-2*c).val = γ^a.val / γ^c.val * (γ^b.val / γ^c.val) := by
  have hp : γ^L = 1 := hγ ▸ pow_orderOf_eq_one γ
  have hn : γ ≠ 0 := by
    intro he
    rw [he, zero_pow (NeZero.ne L)] at hp
    exact zero_ne_one hp
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hn)),
    ← pow_add, ← pow_add, ← pow_add]
  apply pow_eq hγ
  simp only [Nat.cast_add, ZMod.natCast_zmod_val]
  ring

/-- The same generator works for every sampled point. A common
unknown unit in the derivative logarithms is harmless. -/
theorem large_spec [CharP K 2] {C c : K}
    (D : Elliptic.Data (s^8) d E K) (hs : s=2^k) (hmv : C^(s^4) ≠ C)
    (e : I →+* K) (V : I → E)
    (hV : ∀ i, V i ≠ 0 ∧ D.π (V i) = -V i ∧
      D.x (V i) = Orbit.scalar s C * (e i + c))
    (log : E → ZMod L) (γ : K) (hγ : orderOf γ = L) (L_K : K → ZMod L)
    (hLK : ∀ u : K, u ≠ 0 → γ^(L_K u).val = u^(B*S))
    (hlog : ∃ t : ZMod L, IsUnit t ∧
      ∀ v, v ≠ 0 → D.π v = -v → log v = t * L_K (D.alpha + D.x v)) :
    ∃ g : K, orderOf g = L ∧
      ∀ i, g^(large s log V i) = (normBase s e (D.alpha/Orbit.scalar s C+c)⁻¹ i ^ B)^S := by
  obtain ⟨t,ht,hlog⟩ := hlog
  obtain ⟨g,hg,hres⟩ := unit_rescale γ hγ t ht
  have hn (i : I) : D.alpha + D.x (V i) ≠ 0 :=
    D.alpha_shift_ne (D.fixed_anti (hV i).1 (hV i).2.1)
  have hden : D.x (V 0) = Orbit.scalar s C * c := by
    rw [(hV 0).2.2,map_zero,zero_add]
  have hn' := hn 0
  rw [hden] at hn'
  have he (i : I) : g ^ (log (V i)).val = (D.alpha + D.x (V i))^(B*S) := by
    rw [hlog _ (hV i).1 (hV i).2.1,hres,hLK _ (hn i)]
  refine ⟨g,hg,fun i => ?_⟩
  rw [large,combine_logs g hg, he,he,he, (hV i).2.2,(hV (i^s)).2.2,hden,
    Orbit.normBase_ratio e s D.alpha _ _ (Orbit.scalar_nz hs hmv) hn',
    ← pow_mul, mul_pow,div_pow,div_pow]

end Exponent

end BinaryHecke.Anti
