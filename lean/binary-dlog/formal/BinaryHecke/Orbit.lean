import BinaryHecke.OrbitBasic
import BinaryLog.Select
import BinaryLog.Pipeline
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A trace-normalized affine line and its full Frobenius orbit

The geometric input is an element C of the field of cardinality s⁸
outside the subfield of cardinality s⁴. The scalar is then explicit.
No distribution estimate for a simultaneous pair of traces is needed.
-/

namespace BinaryHecke.Orbit

variable {K : Type*} [Field K] [CharP K 2]
  {k s d : ℕ} {α C c A : K}

theorem add_s (hs : s = 2^k) (x y : K) (j : ℕ) :
    (x + y)^(s^j) = x^(s^j) + y^(s^j) := by
  rw [hs, ← pow_mul, add_pow_char_pow]

omit [CharP K 2] in
theorem fixed_iter {r : ℕ} {x : K} (h : x^r=x) (m : ℕ) : x^(r^m) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, ih,h]

omit [CharP K 2] in
theorem fixed_double {x : K} {m : ℕ} (h : x^(s^m)=x) :
    x^(s^(m*2))=x := by
  rw [pow_mul]
  exact fixed_iter h _

theorem scalar_nz (hs : s = 2^k) (hC : C^(s^4) ≠ C) : scalar s C ≠ 0 := by
  have hc : C ≠ 0 := by
    intro he
    apply hC
    rw [he, zero_pow (by rw [hs]; positivity)]
  exact div_ne_zero hc (mt CharTwo.add_eq_zero.mp hC.symm)

theorem scalar_fixed (hs : s = 2^k) (hC : C^(s^8)=C) :
    scalar s C ^ (s^8) = scalar s C := by
  rw [scalar, div_pow, add_s hs, pow_right_comm C (s^4),hC]

/-- The scalar has quadratic trace one, and C divided by the scalar
is fixed by the nontrivial automorphism. -/
theorem scalar_trace (hs : s=2^k) (hC : C^(s^8) = C) (hmv : C^(s^4) ≠ C) :
    scalar s C + (scalar s C)^(s^4) = 1 ∧
    (C / scalar s C)^(s^4) = C / scalar s C := by
  have hcc : C ≠ 0 := by
    intro he
    apply hmv
    rw [he,zero_pow (by rw [hs]; positivity)]
  have h : (C^(s^4))^(s^4) = C := by
    rw [← pow_mul, ← pow_add]; exact hC
  have hn : C + C^(s^4) ≠ 0 := mt CharTwo.add_eq_zero.mp hmv.symm
  constructor
  · rw [scalar,div_pow,add_s hs,h,add_comm (C^(s^4)), ← add_div,div_self hn]
  · rw [scalar,div_div_eq_mul_div,mul_div_cancel_left₀ _ hcc,add_s hs,h,add_comm]

/-- The absolute trace condition is identically one on the entire affine
line. In particular every denominator in the test is defined. -/
theorem line_anti (hs : s=2^k) (hC : C^(s^8)=C) (hmv : C^(s^4) ≠ C)
    (hc : c^(s^4) = c) (hc₂ : c^(s^2) ≠ c)
    (ht : tr (4*k) c = 1 + tr (8*k) A) {Y : K} (hy : Y^(s^2)=Y) :
    let z := scalar s C * (Y+c)
    z ≠ 0 ∧ z^(s^8) = z ∧ tr (8*k) (z+A+C/z) = 1 := by
  have hy₄ : Y^(s^4)=Y := fixed_double hy
  have hw : (Y+c)^(s^4) = Y+c := by rw [add_s hs,hy₄,hc]
  have h0 : Y+c ≠ 0 := fun hz => hc₂ (by rw [← CharTwo.add_eq_zero.mp hz,hy])
  dsimp only
  refine ⟨mul_ne_zero (scalar_nz hs hmv) h0,?_,?_⟩
  · rw [mul_pow,scalar_fixed hs hC,show (Y+c)^(s^8) = Y+c from fixed_double hw]
  obtain ⟨ha,hb⟩ := scalar_trace hs hC hmv
  have h4 : 2^(4*k)=s^4 := by rw [hs,Nat.mul_comm,pow_mul]
  have h2 : 2^(2*k)=s^2 := by rw [hs,Nat.mul_comm,pow_mul]
  have htY : tr (4*k) Y=0 := by
    rw [show 4*k = 2*(2*k) by omega, tr_double,h2,hy,CharTwo.add_self_eq_zero]
    simp [tr]
  have htz : tr (8*k) (scalar s C * (Y+c)) = 1 + tr (8*k) A := by
    rw [show 8*k = 2*(4*k) by omega,tr_double,h4,mul_pow,hw,← add_mul,ha,one_mul,
      tr_add,htY,zero_add,ht,show 8*k = 2*(4*k) by omega]
  have htc : tr (8*k) (C/(scalar s C*(Y+c))) = 0 := by
    rw [div_mul_eq_div_div,show 8*k = 2*(4*k) by omega,tr_double,h4,div_pow,
      hb,hw,CharTwo.add_self_eq_zero]
    simp [tr]
  rw [tr_add,htc,add_zero,tr_add,htz,add_assoc,CharTwo.add_self_eq_zero,add_zero]

/-- An orbit of exact length d under the radix-s Frobenius. -/
structure Full (x : K) (s d : ℕ) : Prop where
  period : x^(s^d) = x
  moves : ∀ i : ℕ, 0 < i → i < d → x^(s^i) ≠ x

namespace Full

variable {x a : K}

omit [CharP K 2] in
theorem of_orbit (h : x^(s^d)=x)
    (hi : Function.Injective (fun i : Fin d => x^(s^i.val))) :
    Full x s d := by
  refine ⟨h,?_⟩
  intro i hp hl hf
  have he : (⟨i,hl⟩ : Fin d) = ⟨0,by omega⟩ := hi (by simpa using hf)
  exact hp.ne' (congrArg Fin.val he)

theorem affine (hx : Full x s d) (hs : s=2^k)
    (ha : a^s=a) (hn : a ≠ 0) (hc : c^s=c) : Full (x/a+c) s d := by
  constructor
  · rw [add_s hs, div_pow, hx.period, fixed_iter ha, fixed_iter hc]
  · intro i hp hl he
    rw [add_s hs, div_pow, fixed_iter ha, fixed_iter hc,add_left_inj,div_left_inj' hn] at he
    exact hx.moves i hp hl he

omit [CharP K 2] in
theorem inv (h : Full x s d) : Full x⁻¹ s d := by
  constructor
  · rw [inv_pow,h.period]
  · intro i hp hl he
    rw [inv_pow,inv_inj] at he
    exact h.moves i hp hl he

omit [CharP K 2] in
/-- An even orbit length over a quadratic subextension doubles on
passing to the smaller base. -/
theorem descend (h : Full x (s^2) d) (hd : Even d) : Full x s (2*d) := by
  constructor
  · rw [pow_mul]; exact h.period
  · intro i hp hl hf
    have hsq : x^((s^2)^i) = x := by
      rw [pow_right_comm]
      exact fixed_iter hf 2
    rcases lt_trichotomy i d with hlt|he|hgt
    · exact h.moves i hp hlt hsq
    · subst i
      obtain ⟨j,hj⟩ := hd
      exact h.moves j (by omega) (by omega) (by
        rw [← pow_mul, two_mul, ← hj]; exact hf)
    · apply h.moves (i-d) (by omega) (by omega)
      rw [show i = d+(i-d) by omega, pow_add, pow_mul, h.period] at hsq
      exact hsq

omit [CharP K 2] in
theorem descend8 (h : Full x (s^8) d) (hd : Even d) : Full x s (8*d) := by
  have h₁ : Full x (s^4) (2*d) := by
    apply descend _ hd
    rw [← pow_mul]
    exact h
  have h₂ : Full x (s^2) (2*(2*d)) := by
    apply descend _ (even_two_mul _)
    rw [← pow_mul]
    exact h₁
  rw [show 8*d=2*(2*(2*d)) by omega]
  exact h₂.descend (even_two_mul _)

theorem inj (h : Full x s d) (hs : s = 2^k) :
    Function.Injective (fun i : Fin d => x^(s^i.val)) :=
  BinaryLog.Select.injective_of_avoids x hs h.moves

end Full

theorem inverse_full (hs : s=2^k) (hd : Even d)
    (hC : C^(s^8) = C) (hmv : C^(s^4) ≠ C) (hc : c^(s^4)=c)
    (hper : α^((s^8)^d)=α)
    (hinj : Function.Injective (fun i : Fin d => α^((s^8)^i.val))) :
    Full (α / scalar s C + c)⁻¹ s (8*d) := by
  have hs8 : s^8 = 2^(k*8) := by rw [hs,pow_mul]
  exact (((Full.of_orbit hper hinj).affine hs8 (scalar_fixed hs hC)
    (scalar_nz hs hmv) (fixed_double hc)).inv).descend8 hd

section Decoder

open BinaryLog

variable {F I : Type*} [Field F] [Field I] [Fintype F] [Fintype I]

/-- Feeding the inverse of the transformed point to the paired decoder
requires no independent choice of an ambient field generator. -/
theorem exists_sound (hs : s=2^k) (hd : Even d) (hdp : 0 < d)
    (hsize : 256*(8*d)^2 ≤ s)
    (hF : Fintype.card F=s) (hI : Fintype.card I=s^2) (e : I →+* K)
    (hC : C^(s^8) = C) (hmv : C^(s^4) ≠ C) (hc : c^(s^4)=c)
    (hper : α^((s^8)^d)=α)
    (hinj : Function.Injective (fun i : Fin d => α^((s^8)^i.val))) :
    ∃ D : Pipeline.Data k (8*d) F I K,
      Pipeline.Sound s D ∧ D.α = (α / scalar s C + c)⁻¹ ∧ D.e = e := by
  let β := (α/scalar s C+c)⁻¹
  have hf : Full β s (8*d) := inverse_full hs hd hC hmv hc hper hinj
  have hg : 3 ≤ 8*d := by omega
  obtain ⟨u,hu,hsep,hne,_⟩ := choose_scalar K I e β hI hg hsize (hf.inj hs)
  let p : Fin (8*d) := ⟨0,by omega⟩
  have hun : u ≠ 0 := by
    intro hz
    have h := hne (p,true)
    simp [orbit,hz] at h
  have hlarge : β^(s^2) ≠ β := hf.moves 2 (by decide) (by omega)
  have hds : 8*d ≤ s := by
    have := (Pipeline.size_bounds hg hsize).2.1
    omega
  let enc := Fintype.equivFinOfCardEq (hF.trans hs)
  let ξ := (Fin.castLEEmb (hds.trans_eq hs)).trans enc.symm.toEmbedding
  exact ⟨⟨e,β,u,enc,ξ,p⟩,⟨hg,hs,hsize,hI,hu,hun,hf.period,hlarge,hsep,hne⟩,rfl,rfl⟩

end Decoder

omit [CharP K 2] in
theorem linear_ratio (α a c y : K) (ha : a ≠ 0) (hn : α + a*c ≠ 0) :
    1 + (α/a+c)⁻¹*y = (α+a*(y+c))/(α+a*c) := by
  have he : α/a+c = (α+a*c)/a := by field_simp
  rw [he,inv_div]
  field_simp
  ring

omit [CharP K 2] in
/-- A single pair of ratios gives exactly the quadratic norm base
that occurs in the common-power decoder. -/
theorem normBase_ratio {I : Type*} [Field I] (e : I →+* K) (s : ℕ) (α a c : K)
    (ha : a ≠ 0) (hn : α+a*c ≠ 0) (Y : I) :
    BinaryLog.normBase s e (α/a+c)⁻¹ Y =
      ((α+a*(e Y+c))/(α+a*c))*((α+a*(e (Y^s)+c))/(α+a*c)) := by
  rw [BinaryLog.normBase,← map_pow,linear_ratio _ _ _ _ ha hn,linear_ratio _ _ _ _ ha hn]

end BinaryHecke.Orbit
