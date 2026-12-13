import Mathlib

/-!
# A lifted character filter in characteristic p^m

This file is independent of the prime-field library. It proves the
lifting and interpolation identities, constructs the digit polynomial
and bounds its unsigned remainder coefficient. The last theorem recovers
an integer count (possibly larger than the residue characteristic) from
scalar node values and their CRT representative.
-/

namespace LiftedFilter

open Finset

variable {p m : ℕ} {R : Type*} [CommRing R] {F : Type*} [Field F]

theorem improve (hp : p.Prime) {s : ℕ} {x y : R} (h : (p : R)^(s+1) ∣ x-y) :
    (p : R)^(s+2) ∣ x^p-y^p := by
  have h₂ : (p : R)^(s+2) ∣ (p : R) * (x-y) := by
    rw [pow_succ']
    exact mul_dvd_mul_left _ h
  have h₁ : (p : R)^(s+2) ∣ (x-y)^p := by
    have hpow := pow_dvd_pow_of_dvd h p
    rw [← pow_mul] at hpow
    refine (pow_dvd_pow _ ?_).trans hpow
    exact (by omega : s+2 ≤ (s+1)*2).trans (Nat.mul_le_mul_left _ hp.two_le)
  simpa only [sub_add_cancel] using hp.dvd_add_pow_sub_pow_of_dvd (x-y) y h₁ h₂

theorem lift_dvd (hp : p.Prime) (m : ℕ) {x y : R} (h : (p : R) ∣ x-y) :
    (p : R)^(m+1) ∣ x^(p^m)-y^(p^m) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ p, pow_mul, pow_mul]
    exact improve hp ih

variable [CharP R (p^m)]

structure Reduction (p m : ℕ) (R F : Type*) [CommRing R] [Field F] [Fintype F] where
  map : R →+* F
  onto : Function.Surjective map
  kernel : ∀ z, map z = 0 → (p : R) ∣ z
  prime : p.Prime
  card : Fintype.card F = p ^ m

variable [Fintype F] (f : Reduction p m R F)

namespace Reduction

theorem lift_eq {x y : R} (he : f.map x = f.map y) : x^(p^m) = y^(p^m) := by
  have hd := lift_dvd f.prime m (f.kernel (x-y) (by rw [map_sub, he, sub_self]))
  rw [pow_succ, ← Nat.cast_pow, CharP.cast_eq_zero R (p^m), zero_mul, zero_dvd_iff] at hd
  exact sub_eq_zero.mp hd

omit [CharP R (p^m)] in
theorem project (x : R) : f.map (x^(p^m)) = f.map x := by
  rw [map_pow, ← f.card, FiniteField.pow_card]

theorem lift_one {x : R} (h : f.map x = 1) : x ^ (p^m) = 1 := by
  simpa only [one_pow] using f.lift_eq (x := x) (y := 1) (h.trans (map_one f.map).symm)

theorem unit {x : R} (h : f.map x ≠ 0) : IsUnit x := by
  obtain ⟨y,hy⟩ := f.onto (f.map x)⁻¹
  have h₀ : f.map (x*y) = 1 := by rw [map_mul, hy, mul_inv_cancel₀ h]
  have hw := f.lift_one h₀
  have hp := pow_pos f.prime.pos m
  rw [show p^m = (p^m-1)+1 by omega, pow_succ'] at hw
  exact isUnit_of_mul_isUnit_left (isUnit_iff_exists_inv.mpr ⟨_, hw⟩)

theorem root {x : R} (h : f.map x ≠ 0) :
    (x^(p^m))^(p^m-1) = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]
  apply f.lift_one
  rw [map_pow, ← f.card]
  exact FiniteField.pow_card_sub_one_eq_one _ h

theorem filter_one [DecidableEq F] {x : R} (h : f.map x ≠ 0) :
    -(∑ j ∈ range (p^m-1), (x^(p^m))^j) = if f.map x = 1 then 1 else 0 := by
  split
  · next he =>
    have hp := pow_pos f.prime.pos m
    simp [f.lift_one he, Nat.cast_sub hp]
  · next he =>
    have hu : IsUnit (x^(p^m)-1) := f.unit (by rw [map_sub, map_one, f.project]; exact sub_ne_zero.mpr he)
    rw [neg_eq_zero]
    apply hu.mul_left_cancel
    rw [mul_zero, mul_geom_sum, f.root h, sub_self]

variable [DecidableEq F] {ι : Type*}

/-- Terms may be repeated. Any finite outer search set works. -/
theorem filter_sum (s : Finset ι) (x : ι → R) (ok : ∀ i ∈ s, f.map (x i) ≠ 0) :
    -(∑ i ∈ s, ∑ j ∈ range (p^m-1), ((x i)^(p^m))^j) =
      ((s.filter fun i => f.map (x i) = 1).card : R) := by
  rw [← Finset.sum_neg_distrib]
  exact (sum_congr rfl (fun i hi => f.filter_one (ok i hi))).trans (Finset.sum_boole _ s)

/-- A natural representative of the lifted filter below Q is the exact count. -/
theorem recover (s : Finset ι) (x : ι → R) (ok : ∀ i ∈ s, f.map (x i) ≠ 0)
    (small : s.card < p^m) {z : ℕ} (hz : z < p^m)
    (he : (z : R) = -(∑ i ∈ s, ∑ j ∈ range (p^m-1), ((x i)^(p^m))^j)) :
    z = (s.filter fun i => f.map (x i) = 1).card := by
  rw [f.filter_sum s x ok] at he
  exact CharP.natCast_injOn_Iio R (p^m) hz ((card_filter_le s _).trans_lt small) he

end Reduction

/-! The coefficientwise reduction of an explicit monic polynomial algebra. -/
namespace Concrete

open Polynomial AdjoinRoot

noncomputable section
variable {S : Type*} [CommRing S]
variable (α : R →+* S) (P : R[X]) (q : S[X]) (h : q ∣ P.map α)

theorem project_mk (x : R[X]) :
    AdjoinRoot.map α P q h (mk P x) = mk q (x.map α) := by
  rw [AdjoinRoot.map, lift_mk, ← eval₂_map]
  exact aeval_eq (x.map α)

theorem onto (surj : Function.Surjective α) :
    Function.Surjective (AdjoinRoot.map α P q h) := by
  intro z
  obtain ⟨y,rfl⟩ := mk_surjective z
  obtain ⟨x,rfl⟩ := Polynomial.map_surjective α surj y
  exact ⟨mk P x, project_mk α P q h x⟩

theorem kernel (hm : P.map α = q) (surj : Function.Surjective α)
    (dvd : ∀ x, α x = 0 → (p : R) ∣ x) (z : AdjoinRoot P)
    (hz : AdjoinRoot.map α P q h z = 0) : (p : AdjoinRoot P) ∣ z := by
  obtain ⟨x,rfl⟩ := mk_surjective z
  rw [project_mk, mk_eq_zero] at hz
  obtain ⟨y,hy⟩ := hz
  obtain ⟨w,hw⟩ := Polynomial.map_surjective α surj y
  have he : (x-P*w).map α = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, hm, hw, hy, sub_self]
  have hd : C (p : R) ∣ x-P*w := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply dvd
    rw [← coeff_map α i, he, coeff_zero]
  have hb := map_dvd (mk P) hd
  simpa only [mk_C, map_natCast, _root_.map_sub, _root_.map_mul,
    mk_self, zero_mul, sub_zero] using hb

theorem of_injective (hm : P.Monic) (hpos : 0 < P.natDegree) :
    Function.Injective (of P) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx'
  have hne : C x ≠ 0 := C_ne_zero.mpr hx'
  exact mk_ne_zero_of_natDegree_lt hm hne ((natDegree_C x).trans_lt hpos) ((mk_C x).trans hx)

theorem characteristic {n : ℕ} [CharP R n] (hm : P.Monic) (hpos : 0 < P.natDegree) :
    CharP (AdjoinRoot P) n := by
  constructor
  intro a
  rw [← map_natCast (of P), ← (of P).map_zero, (of_injective P hm hpos).eq_iff]
  exact CharP.cast_eq_zero_iff R n a

def lower (p : ℕ) {m : ℕ} (hm : 0 < m) : ZMod (p^m) →+* ZMod p :=
  ZMod.castHom (dvd_pow (dvd_refl p) hm.ne') _

theorem lower_kernel [Fact p.Prime] (hm : 0 < m) (x : ZMod (p^m))
    (hx : lower p hm x = 0) : (p : ZMod (p^m)) ∣ x := by
  have e : ((x.val : ℕ) : ZMod p) = 0 := by
    rw [← map_natCast (lower p hm), ZMod.natCast_zmod_val, hx]
  rw [← ZMod.natCast_zmod_val x]
  exact map_dvd (Nat.castRingHom (ZMod (p^m))) ((ZMod.natCast_eq_zero_iff x.val p).mp e)

def reduce (hm : 0 < m) (P : (ZMod (p^m))[X]) :
    AdjoinRoot P →+* AdjoinRoot (P.map (lower p hm)) :=
  AdjoinRoot.map (lower p hm) P _ (dvd_refl _)

section Result
variable [Fact p.Prime] {ι : Type*}

/-- The actual quotient by a monic lifted polynomial of degree m,
whose reduction over the prime field is irreducible. -/
theorem actual_sum (hm : 0 < m) {P : (ZMod (p^m))[X]} (hP : P.Monic)
    (deg : P.natDegree = m) (irr : Irreducible (P.map (lower p hm)))
    (s : Finset ι) (x : ι → AdjoinRoot P)
    (ok : ∀ i ∈ s, reduce hm P (x i) ≠ 0)
    (hit : ι → Prop) [DecidablePred hit] (spec : ∀ i, hit i ↔ reduce hm P (x i) = 1)
    : -(∑ i ∈ s, ∑ j ∈ range (p^m-1), ((x i)^(p^m))^j)
      = ((s.filter hit).card : AdjoinRoot P) := by
  classical
  let q := P.map (lower p hm)
  let _ : Fact (Irreducible q) := ⟨irr⟩
  let _ : CharP (AdjoinRoot P) (p^m) := characteristic P hP (deg.symm ▸ hm)
  let e := (powerBasisAux' (hP.map (lower p hm))).equivFun.toEquiv
  let _ : Fintype (AdjoinRoot q) := Fintype.ofEquiv _ e.symm
  have hc : Fintype.card (AdjoinRoot q) = p^m := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      hP.natDegree_map, deg]
  have hs : Function.Surjective (lower p hm) := ZMod.castHom_surjective _
  let r : Reduction p m (AdjoinRoot P) (AdjoinRoot q) :=
    ⟨reduce hm P, onto _ _ _ _ hs, kernel _ _ _ _ rfl hs (lower_kernel hm), Fact.out, hc⟩
  rw [r.filter_sum s x ok]
  exact congrArg (fun n : ℕ => (n : AdjoinRoot P))
    (congrArg Finset.card (Finset.filter_congr (fun i _ => (spec i).symm)))
end Result

end

end Concrete

namespace Transport

open Polynomial

variable {ι : Type*} [DecidableEq ι]

omit [Fintype F] in
/-- Interpolate a large integer polynomial modulo a prime. Only
the constant coefficient of the remainder is needed, and each Lagrange
basis polynomial can be evaluated in the small quotient separately. -/
theorem interpolate_constant {P Z : ℤ[X]} (hp : P.Monic)
    (a : ℤ →+* F) {s : Finset ι} {v : ι → F} (values : ι → F)
    (hi : Set.InjOn v s) (hd : Z.degree < s.card)
    (hv : ∀ i ∈ s, (Z.map a).eval (v i) = values i) :
    a ((Z %ₘ P).coeff 0) =
      ∑ i ∈ s, values i * ((Lagrange.basis s v i %ₘ (P.map a)).coeff 0) := by
  let A := (lcoeff F 0).comp (Polynomial.modByMonicHom (P.map a))
  have hi' := Lagrange.eq_interpolate_of_eval_eq values hi (degree_map_le.trans_lt hd) hv
  rw [← coeff_map, map_modByMonic a hp]
  change A (Z.map a) = _
  rw [hi', Lagrange.interpolate_apply]
  simp only [← smul_eq_C_mul, _root_.map_sum, map_smul, smul_eq_mul]
  rfl

theorem constant {P : R[X]} [Nontrivial R] (hm : P.Monic)
    (hpos : 0 < P.natDegree) {z : R[X]} {b : R}
    (he : AdjoinRoot.mk P z = AdjoinRoot.of P b) : (z %ₘ P).coeff 0 = b := by
  have eq : (C b %ₘ P) = C b := by
    rw [modByMonic_eq_self_iff hm]
    exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hpos)
  rw [← AdjoinRoot.modByMonicHom_mk hm, he, ← AdjoinRoot.mk_C,
    AdjoinRoot.modByMonicHom_mk, eq, coeff_C_zero]

omit [DecidableEq ι] in
/-- Only a single integer coefficient is needed. No coordinate can
wrap because the cardinality is strictly less than p^m. -/
theorem exact_count [Fact p.Prime] (hm : 0 < m) {P Z : ℤ[X]}
    (hP : P.Monic) (deg : P.natDegree = m)
    (irr : Irreducible ((P.map (Int.castRingHom (ZMod (p^m)))).map (Concrete.lower p hm)))
    (s : Finset ι)
    (x : ι → AdjoinRoot (P.map (Int.castRingHom (ZMod (p^m)))))
    (ok : ∀ i ∈ s, Concrete.reduce hm _ (x i) ≠ 0)
    (hit : ι → Prop) [DecidablePred hit] (spec : ∀ i, hit i ↔ Concrete.reduce hm _ (x i) = 1)
    (small : s.card < p^m)
    (he : AdjoinRoot.mk _ (Z.map (Int.castRingHom (ZMod (p^m)))) =
      ∑ i ∈ s, ∑ j ∈ range (p^m-1), ((x i)^(p^m))^j) :
    (-((Z %ₘ P).coeff 0 : ZMod (p^m))).val = (s.filter hit).card := by
  let _ : Fact (1 < p^m) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hm.ne'⟩
  let a := Int.castRingHom (ZMod (p^m))
  let q := P.map a
  have hq : q.Monic := hP.map _
  have hd : q.natDegree = m := (hP.natDegree_map _).trans deg
  have hu := Concrete.actual_sum hm hq hd irr s x ok hit spec
  have hy : AdjoinRoot.mk q (Z.map a) = AdjoinRoot.of q (-((s.filter hit).card : ZMod (p^m))) := by
    rw [he, _root_.map_neg, map_natCast]
    simpa only [neg_neg] using congrArg Neg.neg hu
  have hr := constant hq (hd.symm ▸ hm) hy
  change ((-(a ((Z %ₘ P).coeff 0))) : ZMod (p^m)).val = _
  rw [← coeff_map, map_modByMonic a hP, hr, neg_neg]
  exact ZMod.val_natCast_of_lt ((card_filter_le _ _).trans_lt small)

end Transport

namespace Digits

open Polynomial AdjoinRoot

noncomputable section

variable {q d B j : ℕ}

def digit (B j b : ℕ) := j / B^b % B

theorem expansion (B j d : ℕ) : ∑ b ∈ range d, B^b * digit B j b = j % B^d := by
  induction d with
  | zero => simp [Nat.mod_one]
  | succ d ih => rw [sum_range_succ, ih, Nat.mod_pow_succ]; rfl

def standard (x : (ZMod q)[X]) : ℤ[X] :=
  ∑ n ∈ x.support, monomial n (x.coeff n).val

theorem standard_coeff (x : (ZMod q)[X]) (i : ℕ) :
    (standard x).coeff i = ((x.coeff i).val : ℤ) := by
  rw [standard, finsetSum_coeff]
  simp only [coeff_monomial, sum_ite_eq', mem_support_iff]
  split
  · rfl
  · next h => simp [not_not.mp h]

theorem standard_map [NeZero q] (x : (ZMod q)[X]) :
    (standard x).map (Int.castRingHom (ZMod q)) = x := by
  ext i
  rw [coeff_map, standard_coeff, map_natCast, ZMod.natCast_zmod_val]

def rep {P : (ZMod q)[X]} (hp : P.Monic) (z : AdjoinRoot P) : ℤ[X] :=
  standard (AdjoinRoot.modByMonicHom hp z)

def read (P : (ZMod q)[X]) : ℤ[X] →+* AdjoinRoot P :=
  (mk P).comp (mapRingHom (Int.castRingHom (ZMod q)))

theorem read_rep [NeZero q] {P : (ZMod q)[X]} (hp : P.Monic) (z : AdjoinRoot P) :
    read P (rep hp z) = z := by
  change mk P ((standard _).map (Int.castRingHom (ZMod q))) = z
  rw [standard_map]
  exact mk_leftInverse hp z

theorem rep_bounds [NeZero q] {P : (ZMod q)[X]} (hp : P.Monic) (z : AdjoinRoot P)
    (i : ℕ) : 0 ≤ (rep hp z).coeff i ∧ (rep hp z).coeff i < q := by
  rw [rep, standard_coeff]
  exact ⟨by positivity, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩

theorem rep_degree [Nontrivial (ZMod q)] {P : (ZMod q)[X]} (hp : P.Monic) (z : AdjoinRoot P) :
    (rep hp z).degree < P.natDegree := by
  obtain ⟨z,rfl⟩ := mk_surjective z
  rw [rep, modByMonicHom_mk, degree_lt_iff_coeff_zero]
  have h := (degree_modByMonic_lt z hp).trans_le degree_le_natDegree
  intro i hi
  rw [standard_coeff, (degree_lt_iff_coeff_zero _ _).mp h i hi]
  simp

variable {P : (ZMod q)[X]} (hP : P.Monic) {ι : Type*} {k : ℕ}

def row (a : AdjoinRoot P) (B d x j : ℕ) : ℤ[X] :=
  ∏ b ∈ range d, rep hP ((a^q)^(B^b)) ^ (x * digit B j b)

theorem row_eq [NeZero q] (a : AdjoinRoot P) (x : ℕ) (hj : j < B^d) :
    read P (row hP a B d x j) = ((a^x)^q)^j := by
  have he (b : ℕ) : ((a^q)^(B^b))^(x * digit B j b) = ((a^x)^q)^(B^b*digit B j b) := by
    simp only [← pow_mul]
    congr 1
    ring
  simp only [row, _root_.map_prod, map_pow, read_rep, he, prod_pow_eq_pow_sum, expansion,
    Nat.mod_eq_of_lt hj]

def evaluate (s : Finset ι) (x : ι → Fin k → ℕ) (a : Fin k → AdjoinRoot P)
    (c : AdjoinRoot P) (B d : ℕ) : ℤ[X] :=
  ∑ i ∈ s, ∑ j ∈ range (q-1),
    row hP c B d 1 j * ∏ t, row hP (a t) B d (x i t) j

def ratio (a : Fin k → AdjoinRoot P) (c : AdjoinRoot P) (x : Fin k → ℕ) :=
  c * ∏ t, a t ^ (x t)

theorem evaluate_eq [NeZero q] (s : Finset ι) (x : ι → Fin k → ℕ)
    (a : Fin k → AdjoinRoot P) (c : AdjoinRoot P) (cover : q ≤ B^d) :
    read P (evaluate hP s x a c B d) =
      ∑ i ∈ s, ∑ j ∈ range (q-1), ((ratio a c (x i))^q)^j := by
  simp only [evaluate, _root_.map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have hu := (mem_range.mp hj).trans_le ((Nat.sub_le _ _).trans cover)
  simp only [_root_.map_mul, _root_.map_prod, row_eq hP _ _ hu, pow_one,
    ratio, mul_pow, Finset.prod_pow]

/-- Full transfer of a digit product. The outer vectors may include ties
and repetitions. All arrays of lifted scalar powers are constructed here.
The tests of the intended exponents are made in the residue field. -/
theorem exact [Fact p.Prime] (hm : 0 < m) {L : ℤ[X]} (hl : L.Monic)
    (deg : L.natDegree = m) (irr : Irreducible
      ((L.map (Int.castRingHom (ZMod (p^m)))).map (Concrete.lower p hm)))
    (s : Finset ι) (x : ι → Fin k → ℕ)
    (a : Fin k → AdjoinRoot (L.map (Int.castRingHom (ZMod (p^m)))))
    (c : AdjoinRoot (L.map (Int.castRingHom (ZMod (p^m)))))
    (ok : ∀ i ∈ s, Concrete.reduce hm _ (ratio a c (x i)) ≠ 0)
    (hit : ι → Prop) [DecidablePred hit]
    (spec : ∀ i, hit i ↔ Concrete.reduce hm _ (ratio a c (x i)) = 1)
    (small : s.card < p^m) (cover : p^m ≤ B^d) :
    let Z := evaluate (hl.map (Int.castRingHom (ZMod (p^m)))) s x a c B d
    (-((Z %ₘ L).coeff 0 : ZMod (p^m))).val = (s.filter hit).card := by
  exact Transport.exact_count hm hl deg irr s (fun i => ratio a c (x i))
    ok hit spec small (evaluate_eq _ s x a c cover)

/-- Map the constructed ratio to the intended affine exponent. -/
theorem ratio_eq (z t : R) (w x : Fin k → ℕ) (c : ℕ) :
    (z ^ c * t) * (∏ i, (z ^ w i) ^ x i) = z ^ (c + ∑ i, w i * x i) * t := by
  simp only [← pow_mul, prod_pow_eq_pow_sum, pow_add]
  exact mul_right_comm (z^c) t _

open scoped Classical in
/-- One lifted integer coefficient recovers an exact discrete-log count.
The vectors are the outer digits, the weights are their place values.
The two supplied representatives h and t are inverse after reduction. -/
theorem count_exponents [Fact p.Prime] (hm : 0 < m) {L : ℤ[X]} (hl : L.Monic)
    (deg : L.natDegree = m) (irr : Irreducible
      ((L.map (Int.castRingHom (ZMod (p^m)))).map (Concrete.lower p hm)))
    (s : Finset ι) (x : ι → Fin k → ℕ) (w : Fin k → ℕ) (c : ℕ)
    (g h t : AdjoinRoot (L.map (Int.castRingHom (ZMod (p^m)))))
    (hg : Concrete.reduce hm _ g ≠ 0)
    (ht : Concrete.reduce hm _ t * Concrete.reduce hm _ h = 1)
    (small : s.card < p^m) (cover : p^m ≤ B^d) :
    let π := Concrete.reduce hm (L.map (Int.castRingHom (ZMod (p^m))))
    let Z := evaluate (hl.map (Int.castRingHom (ZMod (p^m)))) s x
      (fun i => g ^ w i) (g ^ c * t) B d
    (-((Z %ₘ L).coeff 0 : ZMod (p^m))).val =
      (s.filter fun i => (π g)^(c + ∑ j, w j * x i j) = π h).card := by
  classical
  let _ : Fact (Irreducible
      ((L.map (Int.castRingHom (ZMod (p^m)))).map (Concrete.lower p hm))) := ⟨irr⟩
  intro π Z
  let a := fun i => g ^ w i
  have he (i : ι) : π (ratio a (g^c*t) (x i)) = (π g)^(c+∑ j, w j * x i j) * π t := by
    rw [ratio, show g ^ c * t * (∏ j, (a j)^(x i j)) = _ from ratio_eq g t w (x i) c,
        _root_.map_mul, map_pow]
  refine Digits.exact hm hl deg irr s x a (g^c*t) ?_ _ ?_ small cover
  · intro i _
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ hg) (left_ne_zero_of_mul_eq_one ht)
  · intro i
    rw [he]
    constructor
    · intro e
      rw [e, mul_comm]
      exact ht
    · intro e
      simpa only [mul_assoc, show π t * π h = 1 from ht, mul_one, one_mul] using
        congrArg (· * π h) e

open scoped Classical in
/-- Specialization to the first u powers with no input digit arrays. -/
theorem prefix_count [Fact p.Prime] (hm : 0 < m) {L : ℤ[X]} (hl : L.Monic)
    (deg : L.natDegree = m) (irr : Irreducible
      ((L.map (Int.castRingHom (ZMod (p^m)))).map (Concrete.lower p hm)))
    (g h t : AdjoinRoot (L.map (Int.castRingHom (ZMod (p^m)))))
    (hg : Concrete.reduce hm _ g ≠ 0)
    (ht : Concrete.reduce hm _ t * Concrete.reduce hm _ h = 1)
    {u : ℕ} (hu : u < p^m) (cover : p^m ≤ B^d) :
    let π := Concrete.reduce hm (L.map (Int.castRingHom (ZMod (p^m))))
    let Z := evaluate (hl.map (Int.castRingHom (ZMod (p^m)))) (range u)
      (fun i (a : Fin d) => digit B i a) (fun a => g^(B^a.val)) t B d
    (-((Z %ₘ L).coeff 0 : ZMod (p^m))).val =
      ((range u).filter fun i => (π g)^i = π h).card := by
  classical
  intro π Z
  have hf := count_exponents hm hl deg irr (range u) (fun i (a : Fin d) => digit B i a)
    (fun a => B^a.val) 0 g h t hg ht (by simpa using hu) cover
  simp only [zero_add, pow_zero, one_mul] at hf
  refine hf.trans (congrArg Finset.card (Finset.filter_congr ?_))
  intro i hi
  have hlt := (mem_range.mp hi).trans_le (hu.le.trans cover)
  rw [Fin.sum_univ_eq_sum_range (fun j => B^j * digit B i j),
    expansion, Nat.mod_eq_of_lt hlt]

end

end Digits

namespace Height

open Polynomial

/-- All coefficients are nonnegative. -/
def Pos (P : ℤ[X]) : Prop := ∀ i, 0 ≤ P.coeff i

variable {P R₀ A : ℤ[X]} {u : ℤ} {d : ℕ}

theorem Pos.mul (hP : Pos P) (hR : Pos R₀) : Pos (P*R₀) := by
  intro i
  rw [coeff_mul]
  exact sum_nonneg fun x _ => mul_nonneg (hP x.1) (hR x.2)

theorem Pos.one : Pos 1 := by
  intro i
  rw [coeff_one]
  split <;> simp

theorem Pos.pow (h : Pos P) (n : ℕ) : Pos (P^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Pos.one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Pos.prod {ι : Type*} {s : Finset ι} {f : ι → ℤ[X]} (h : ∀ i ∈ s, Pos (f i)) :
    Pos (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Pos.one
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem Pos.sum {ι : Type*} {s : Finset ι} {f : ι → ℤ[X]} (h : ∀ i ∈ s, Pos (f i)) :
    Pos (∑ i ∈ s, f i) := by
  intro j
  rw [finsetSum_coeff]
  exact sum_nonneg fun i hi => h i hi j

theorem Pos.value (h : Pos P) : 0 ≤ P.eval 1 := by
  rw [eval_eq_sum, sum_def]
  exact sum_nonneg fun i _ => mul_nonneg (h i) (by simp)

theorem Pos.eval_le (h : Pos P) (hu : 1 ≤ u) (hd : P.natDegree ≤ d) :
    P.eval u ≤ P.eval 1 * u^d := by
  rw [eval_eq_sum, eval_eq_sum, sum_def, sum_def, Finset.sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu
    ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hd)) (h i)

section Observations
variable (φ : ℤ[X] →ₗ[ℤ] ℤ)

noncomputable def observe (L : ℤ[X]) := φ.comp (Polynomial.modByMonicHom L)

theorem observe_bounds {L : ℤ[X]} (h : Pos P)
    (hx : ∀ i ≤ P.natDegree, 0 ≤ observe φ L (X^i) ∧ observe φ L (X^i) ≤ u^i) :
    0 ≤ observe φ L P ∧ observe φ L P ≤ P.eval u := by
  have hsum : observe φ L P = ∑ i ∈ P.support, P.coeff i * observe φ L (X^i) := by
    conv => lhs; rw [P.as_sum_support_C_mul_X_pow]
    simp only [← smul_eq_C_mul, _root_.map_sum, map_smul, smul_eq_mul]
  rw [hsum, eval_eq_sum, sum_def]
  have hb (i : ℕ) (hi : i ∈ P.support) :=
    hx i (le_natDegree_of_ne_zero (mem_support_iff.mp hi))
  exact ⟨sum_nonneg fun i hi => mul_nonneg (h i) (hb i hi).1,
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi).2 (h i)⟩

variable (hφ : ∀ i : ℕ, 0 ≤ φ (X^i) ∧ φ (X^i) ≤ 1)

include hφ in
theorem power (ha : Pos A) (hd : A.natDegree < m) (hu : 1 ≤ u)
    (hc : A.eval 1 ≤ u) (n : ℕ) :
    0 ≤ observe φ (X^m-A) (X^n) ∧ observe φ (X^m-A) (X^n) ≤ u^n := by
  have hl : (X^m-A).Monic := monic_X_pow_sub (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hd))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < m
    · have he : (X^n %ₘ (X^m-A)) = X^n := by
        rw [modByMonic_eq_self_iff hl, degree_X_pow, degree_eq_natDegree hl.ne_zero,
          natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact hd), natDegree_X_pow]
        exact Nat.cast_lt.mpr hn
      change 0 ≤ φ (X^n %ₘ (X^m-A)) ∧ φ (X^n %ₘ (X^m-A)) ≤ u^n
      rw [he]
      exact ⟨(hφ n).1, (hφ n).2.trans (one_le_pow₀ hu)⟩
    · have hmn : m ≤ n := le_of_not_gt hn
      have hdv : X^m-A ∣ X^n - A*X^(n-m) := by
        refine ⟨X^(n-m), ?_⟩
        rw [sub_mul, ← pow_add, Nat.add_sub_of_le hmn]
      have he : observe φ (X^m-A) (X^n) = observe φ (X^m-A) (A*X^(n-m)) :=
        congrArg (fun f : ℤ[X] => φ f) (modByMonic_eq_of_dvd_sub hl hdv)
      have hz : (A*X^(n-m)).natDegree < n := by
        apply natDegree_mul_le.trans_lt
        rw [natDegree_X_pow]
        omega
      have hp : Pos (X^(n-m)) := by
        intro i
        rw [coeff_X_pow]
        split <;> simp
      have hb := observe_bounds φ (L := X^m-A) (u := u) (ha.mul hp)
        (fun i hi => ih i (hi.trans_lt hz))
      have cap : A.eval u ≤ u^m := by
        calc
          _ ≤ A.eval 1 * u^(m-1) := ha.eval_le hu (by omega)
          _ ≤ u * u^(m-1) := mul_le_mul_of_nonneg_right hc (pow_nonneg (by omega) _)
          _ = u^m := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
      rw [he]
      refine ⟨hb.1, hb.2.trans ?_⟩
      rw [eval_mul, eval_pow, eval_X]
      calc
        _ ≤ u^m * u^(n-m) := mul_le_mul_of_nonneg_right cap (pow_nonneg (by omega) _)
        _ = u^n := by rw [← pow_add, Nat.add_sub_of_le hmn]

include hφ in
theorem observe_le (ha : Pos A) (hd : A.natDegree < m) (hu : 1 ≤ u)
    (hc : A.eval 1 ≤ u) (hp : Pos P) (hdeg : P.natDegree ≤ d) :
    0 ≤ φ (P %ₘ (X^m-A)) ∧ φ (P %ₘ (X^m-A)) ≤ P.eval 1 * u^d := by
  have h := observe_bounds φ hp (fun i _ => power φ hφ ha hd hu hc i)
  exact ⟨h.1, h.2.trans (hp.eval_le hu hdeg)⟩

end Observations

/-- Every coefficient is nonnegative and bounded. -/
theorem coord (ha : Pos A) (hd : A.natDegree < m) (hu : 1 ≤ u)
    (hc : A.eval 1 ≤ u) (hp : Pos P) (hdeg : P.natDegree ≤ d) (i : ℕ) :
    0 ≤ (P %ₘ (X^m-A)).coeff i ∧ (P %ₘ (X^m-A)).coeff i ≤ P.eval 1 * u^d := by
  refine observe_le (lcoeff ℤ i) ?_ ha hd hu hc hp hdeg
  intro n
  rw [lcoeff_apply, coeff_X_pow]
  split <;> simp

theorem unsigned (ha : Pos A) (hd : A.natDegree < m) (hu : 1 ≤ u)
    (hc : A.eval 1 ≤ u) (hp : Pos P) (hdeg : P.natDegree ≤ d) :
    0 ≤ (P %ₘ (X^m-A)).coeff 0 ∧ (P %ₘ (X^m-A)).coeff 0 ≤ P.eval 1 * u^d :=
  coord ha hd hu hc hp hdeg 0

/-- The same upper bound works for the whole coefficient vector in ℓ¹. -/
theorem vector (ha : Pos A) (hd : A.natDegree < m) (hu : 1 ≤ u)
    (hc : A.eval 1 ≤ u) (hp : Pos P) (hdeg : P.natDegree ≤ d) :
    Pos (P %ₘ (X^m-A)) ∧ (P %ₘ (X^m-A)).eval 1 ≤ P.eval 1 * u^d := by
  refine ⟨fun i => (coord ha hd hu hc hp hdeg i).1, ?_⟩
  have hφ : ∀ i : ℕ, 0 ≤ leval (1 : ℤ) (X^i) ∧ leval (1 : ℤ) (X^i) ≤ 1 := by
    intro i
    simp
  exact (observe_le _ hφ ha hd hu hc hp hdeg).2

/-- Track the degree and the sum of coefficients at the same time. -/
structure Bound (Z : ℤ[X]) (K : ℕ) (M : ℤ) : Prop where
  sign : Pos Z
  degree : Z.natDegree ≤ K
  mass : Z.eval 1 ≤ M

variable {s t : ℕ} {v : ℤ}

theorem Bound.mul (a : Bound P s u) (b : Bound R₀ t v) : Bound (P*R₀) (s+t) (u*v) := by
  refine ⟨a.sign.mul b.sign, natDegree_mul_le.trans (Nat.add_le_add a.degree b.degree), ?_⟩
  rw [eval_mul]
  exact mul_le_mul a.mass b.mass b.sign.value (a.sign.value.trans a.mass)

theorem Bound.pow_le (h : Bound P s u) (h₁ : 1 ≤ u) (le : d ≤ t) :
    Bound (P^d) (s*t) (u^t) := by
  refine ⟨h.sign.pow _, natDegree_pow_le.trans ?_, ?_⟩
  · rw [mul_comm s t]
    exact Nat.mul_le_mul le h.degree
  · rw [eval_pow]
    exact (pow_le_pow_left₀ h.sign.value h.mass _).trans (pow_le_pow_right₀ h₁ le)

variable {ι : Type*} {f : ι → ℤ[X]} {S : Finset ι}

theorem Bound.prod (h : ∀ i ∈ S, Bound (f i) s u) :
    Bound (∏ i ∈ S, f i) (S.card*s) (u^S.card) := by
  refine ⟨Pos.prod (fun i hi => (h i hi).sign), (natDegree_prod_le S f).trans ?_, ?_⟩
  · simpa only [sum_const, smul_eq_mul] using sum_le_sum (fun i hi => (h i hi).degree)
  · rw [eval_prod]
    simpa only [prod_const] using Finset.prod_le_prod
      (fun i hi => (h i hi).sign.value) (fun i hi => (h i hi).mass)

theorem Bound.sum (h : ∀ i ∈ S, Bound (f i) s u) :
    Bound (∑ i ∈ S, f i) s (S.card * u) := by
  refine ⟨Pos.sum (fun i hi => (h i hi).sign),
    natDegree_sum_le_of_forall_le S f (fun i hi => (h i hi).degree), ?_⟩
  rw [eval_finsetSum]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (fun i hi => (h i hi).mass)

open Digits

variable {q : ℕ} [Fact (1 < q)] {L : (ZMod q)[X]} (hL : L.Monic)

theorem bound_rep (hm : L.natDegree = m) (hm₀ : 0 < m) (z : AdjoinRoot L) :
    Bound (rep hL z) (m-1) ((m : ℤ)*q) := by
  have hdeg : (rep hL z).natDegree < m := by
    by_cases hz : rep hL z = 0
    · simpa [hz] using hm₀
    rw [natDegree_lt_iff_degree_lt hz, ← hm]
    exact rep_degree hL z
  refine ⟨fun i => (rep_bounds hL z i).1, by omega, ?_⟩
  rw [eval_eq_sum_range]
  calc
    _ ≤ ∑ _ ∈ range ((rep hL z).natDegree+1), (q : ℤ) := by
      refine sum_le_sum fun i _ => ?_
      rw [one_pow, mul_one]
      exact (rep_bounds hL z i).2.le
    _ ≤ (m : ℤ)*q := by
      rw [sum_const, nsmul_eq_mul, card_range]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hdeg) (by positivity)

theorem bound_row (hm : L.natDegree = m) (hm₀ : 0 < m) (a : AdjoinRoot L)
    (d j : ℕ) {x r B : ℕ} (hb : 0 < B) (hx : x ≤ r) :
    Bound (row hL a B d x j) ((m-1)*(r*d*B)) (((m : ℤ)*q)^(r*d*B)) := by
  have hq : 1 < q := Fact.out
  have hr : 1 ≤ (m : ℤ)*q := by exact_mod_cast Nat.mul_pos hm₀ (by omega : 0 < q)
  have hw (b : ℕ) : x * digit B j b ≤ r*B :=
    Nat.mul_le_mul hx (Nat.mod_lt _ hb).le
  have hp := Bound.prod (S := range d) (fun b _ =>
    (bound_rep hL hm hm₀ ((a^q)^(B^b))).pow_le hr (hw b))
  rw [card_range, ← pow_mul, show r*B*d = r*d*B by ring,
    show d*((m-1)*(r*B)) = (m-1)*(r*d*B) by ring] at hp
  exact hp

/-- The total degree and mass bounds are independent of the particular
affine weights or of repeated exponents in the outer index set. -/
theorem bound_digits (hm : L.natDegree = m) (hm₀ : 0 < m) {k B W : ℕ}
    (hb : 0 < B) (s : Finset ι) (hs : s.card < q) (x : ι → Fin k → ℕ)
    (hw : ∀ i ∈ s, ∀ t, x i t ≤ W) (a : Fin k → AdjoinRoot L)
    (c : AdjoinRoot L) (d : ℕ) :
    let E := (k*d*W+d)*B
    Bound (evaluate hL s x a c B d) ((m-1)*E) ((q : ℤ)^2 * ((m : ℤ)*q)^E) := by
  intro E
  have one (i : ι) (hi : i ∈ s) (j : ℕ) :
      Bound (row hL c B d 1 j * ∏ t, row hL (a t) B d (x i t) j)
        ((m-1)*E) (((m : ℤ)*q)^E) := by
    have ha := Bound.prod (S := univ) (fun t _ => bound_row hL hm hm₀ (a t) d j hb (hw i hi t))
    have hh := (bound_row hL hm hm₀ c d j hb (le_refl 1)).mul ha
    simp only [card_univ, Fintype.card_fin, ← pow_mul, ← pow_add] at hh
    rw [show (m-1)*(1*d*B) + k*((m-1)*(W*d*B)) = (m-1)*E by unfold E; ring,
      show 1*d*B+W*d*B*k = E by unfold E; ring] at hh
    exact hh
  have hz := Bound.sum (S := s) (fun i hi =>
    Bound.sum (S := range (q-1)) (fun j _ => one i hi j))
  rw [card_range, ← mul_assoc (s.card : ℤ)] at hz
  refine ⟨hz.sign, hz.degree, hz.mass.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  rw [sq]
  exact_mod_cast Nat.mul_le_mul hs.le (Nat.sub_le q 1)

theorem digit_height (ha : Pos A) (hd : A.natDegree < m) (hu : 1 ≤ u)
    (hc : A.eval 1 ≤ u) (hm : L.natDegree = m) {k B W : ℕ}
    (hb : 0 < B) (s : Finset ι) (hs : s.card < q) (x : ι → Fin k → ℕ)
    (hw : ∀ i ∈ s, ∀ t, x i t ≤ W) (a : Fin k → AdjoinRoot L)
    (c : AdjoinRoot L) (d : ℕ) :
    let E := (k*d*W+d)*B
    let Z := evaluate hL s x a c B d
    let z := (Z %ₘ (X^m-A)).coeff 0
    Z.natDegree ≤ (m-1)*E ∧ 0 ≤ z ∧
      z ≤ (q : ℤ)^2 * ((m : ℤ)*q)^E * u^((m-1)*E) := by
  have h := bound_digits hL hm (by omega) hb s hs x hw a c d
  have r := unsigned ha hd hu hc h.sign h.degree
  exact ⟨h.degree, r.1, r.2.trans (mul_le_mul_of_nonneg_right h.mass
    (pow_nonneg (by omega) _))⟩

theorem vector_height (ha : Pos A) (hd : A.natDegree < m) (hu : 1 ≤ u)
    (hc : A.eval 1 ≤ u) (hm : L.natDegree = m) {k B W : ℕ}
    (hb : 0 < B) (s : Finset ι) (hs : s.card < q) (x : ι → Fin k → ℕ)
    (hw : ∀ i ∈ s, ∀ t, x i t ≤ W) (a : Fin k → AdjoinRoot L)
    (c : AdjoinRoot L) (d : ℕ) :
    let E := (k*d*W+d)*B
    let Z := evaluate hL s x a c B d
    let V := Z %ₘ (X^m-A)
    Z.natDegree ≤ (m-1)*E ∧ Pos V ∧
      V.eval 1 ≤ (q : ℤ)^2 * ((m : ℤ)*q)^E * u^((m-1)*E) := by
  have h := bound_digits hL hm (by omega) hb s hs x hw a c d
  have r := vector ha hd hu hc h.sign h.degree
  exact ⟨h.degree, r.1, r.2.trans (mul_le_mul_of_nonneg_right h.mass
    (pow_nonneg (by omega) _))⟩

/-- A sufficient number of bits for a nonnegative CRT lift. -/
def budget (m q U E : ℕ) :=
  1 + 2*Nat.clog 2 q + E*Nat.clog 2 (m*q) + (m-1)*E*Nat.clog 2 U

omit [Fact (1 < q)] in
theorem budget_lt (m q U E : ℕ) :
    (q : ℤ)^2 * ((m : ℤ)*q)^E * (U : ℤ)^((m-1)*E) < 2^budget m q U E := by
  have h (x k : ℕ) : x^k ≤ 2^(k*Nat.clog 2 x) := by
    rw [mul_comm k, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) x) k
  have hc := Nat.mul_le_mul (Nat.mul_le_mul (h q 2) (h (m*q) E)) (h U ((m-1)*E))
  rw [← pow_add, ← pow_add] at hc
  have hlt : q^2 * (m*q)^E * U^((m-1)*E) < 2^budget m q U E :=
    hc.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold budget; omega))
  exact_mod_cast hlt

theorem bits (ha : Pos A) (hd : A.natDegree < m) {U : ℕ} (hu : 1 ≤ U)
    (hc : A.eval 1 ≤ (U : ℤ)) (hm : L.natDegree = m) {k B W : ℕ}
    (hb : 0 < B) (s : Finset ι) (hs : s.card < q) (x : ι → Fin k → ℕ)
    (hw : ∀ i ∈ s, ∀ t, x i t ≤ W) (a : Fin k → AdjoinRoot L)
    (c : AdjoinRoot L) (d : ℕ) :
    let E := (k*d*W+d)*B
    let Z := evaluate hL s x a c B d
    let z := (Z %ₘ (X^m-A)).coeff 0
    Z.natDegree ≤ (m-1)*E ∧ 0 ≤ z ∧ z < 2^budget m q U E := by
  have h := digit_height hL ha hd (Int.ofNat_le.mpr hu) hc hm hb s hs x hw a c d
  exact ⟨h.1, h.2.1, h.2.2.trans_lt (budget_lt _ _ _ _)⟩

/-- Bit bound for the full vector in the one-root reconstruction. -/
theorem vector_bits (ha : Pos A) (hd : A.natDegree < m) {U : ℕ} (hu : 1 ≤ U)
    (hc : A.eval 1 ≤ (U : ℤ)) (hm : L.natDegree = m) {k B W : ℕ}
    (hb : 0 < B) (s : Finset ι) (hs : s.card < q) (x : ι → Fin k → ℕ)
    (hw : ∀ i ∈ s, ∀ t, x i t ≤ W) (a : Fin k → AdjoinRoot L)
    (c : AdjoinRoot L) (d : ℕ) :
    let E := (k*d*W+d)*B
    let V := evaluate hL s x a c B d %ₘ (X^m-A)
    Pos V ∧ V.eval 1 ≤ 2^(budget m q U E - 1) := by
  intro E V
  have hz := vector_height hL ha hd (Int.ofNat_le.mpr hu) hc hm hb s hs x hw a c d
  refine ⟨hz.2.1, hz.2.2.trans ?_⟩
  have h (x k : ℕ) : x^k ≤ 2^(k*Nat.clog 2 x) := by
    rw [mul_comm k, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) x) k
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul (h q 2) (h (m*q) E)) (h U ((m-1)*E))
  rw [← pow_add, ← pow_add] at h₁
  have he : budget m q U E - 1 =
      2 * Nat.clog 2 q + E * Nat.clog 2 (m * q) + (m-1)*E * Nat.clog 2 U := by
    unfold budget
    omega
  rw [he]
  exact_mod_cast h₁

end Height

namespace Nodes

open Polynomial Digits LiftedFilter.Height

/-- These are just the scalar evaluations modulo r and their weighted sum.
The true integer remainder is absent from the definition. -/
def samples (P Z : ℤ[X]) (z r : ℕ) (hr : r.Prime) : Prop :=
  letI : Fact r.Prime := ⟨hr⟩
  ∃ (s : Finset (ZMod r)) (v : ZMod r → ZMod r), Z.degree < s.card ∧
    (∀ i ∈ s, (Z.map (Int.castRingHom (ZMod r))).eval i = v i) ∧
    (z : ZMod r) = ∑ i ∈ s, v i *
      ((Lagrange.basis s id i %ₘ (P.map (Int.castRingHom (ZMod r)))).coeff 0)

theorem residue {P Z : ℤ[X]} (hp : P.Monic) {r z : ℕ} (hr : r.Prime)
    (hv : samples P Z z r hr) :
    (r : ℤ) ∣ (Z %ₘ P).coeff 0 - (z : ℤ) := by
  let _ : Fact r.Prime := ⟨hr⟩
  obtain ⟨s,v,hd,hv,hu⟩ := hv
  have hi : Set.InjOn (id : ZMod r → ZMod r) ↑s := Set.injOn_id _
  have eq := Transport.interpolate_constant hp (Int.castRingHom (ZMod r)) v hi hd hv
  rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
  exact hu.trans eq.symm

theorem recover {P Z : ℤ[X]} (hp : P.Monic) {H z : ℕ}
    (hz₀ : 0 ≤ (Z %ₘ P).coeff 0) (hh : (Z %ₘ P).coeff 0 < 2^H)
    {T : Finset ℕ} (pr : ∀ r ∈ T, r.Prime) (ht : 2^H ≤ T.prod id)
    (hz : z < T.prod id) (he : ∀ r, ∀ hr : r ∈ T, samples P Z z r (pr r hr)) :
    (z : ℤ) = (Z %ₘ P).coeff 0 := by
  have hc : (T : Set ℕ).Pairwise (Function.onFun IsCoprime (fun r => (r : ℤ))) := by
    intro i hi j hj hij
    exact ((Nat.coprime_primes (pr i hi) (pr j hj)).mpr hij).isCoprime
  have hm : z ≡ ((Z %ₘ P).coeff 0).toNat [MOD T.prod id] := by
    rw [Nat.modEq_iff_dvd, Int.toNat_of_nonneg hz₀, Nat.cast_prod]
    exact Finset.prod_dvd_of_coprime hc (fun r hr => residue hp (pr r hr) (he r hr))
  have hu : ((Z %ₘ P).coeff 0).toNat < 2^H := by
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg hz₀]
    exact_mod_cast hh
  rw [hm.eq_of_lt_of_lt hz (hu.trans_le ht), Int.toNat_of_nonneg hz₀]

open scoped Classical in
/-- Interpolation, the explicit height and CRT suffice to recover the
exact affine-exponent count from modular scalar values alone. -/
theorem count [Fact p.Prime] {k d B W U : ℕ} {ι : Type*} {P A : ℤ[X]}
    (hm : 0 < m) (hp : P.Monic) (deg : P.natDegree = m)
    (irr : Irreducible
      ((P.map (Int.castRingHom (ZMod (p^m)))).map (Concrete.lower p hm)))
    (eq : P = X^m-A) (ha : Pos A) (hd : A.natDegree < m)
    (hu : 1 ≤ U) (hc : A.eval 1 ≤ (U : ℤ))
    (s : Finset ι) (x : ι → Fin k → ℕ) (w : Fin k → ℕ) (c : ℕ)
    (g h t : AdjoinRoot (P.map (Int.castRingHom (ZMod (p^m)))))
    (hg : Concrete.reduce hm _ g ≠ 0)
    (ht : Concrete.reduce hm _ t * Concrete.reduce hm _ h = 1)
    (hw : ∀ i ∈ s, ∀ j, x i j ≤ W) (hs : s.card < p^m)
    (hb : 0 < B) (cover : p^m ≤ B^d)
    {T : Finset ℕ} (pr : ∀ r ∈ T, r.Prime)
    (htot : 2^budget m (p^m) U ((k*d*W+d)*B) ≤ T.prod id)
    {z : ℕ} (hz : z < T.prod id)
    (ev : ∀ r, ∀ hr : r ∈ T, samples P
      (evaluate (hp.map (Int.castRingHom (ZMod (p^m)))) s x
        (fun i => g ^ w i) (g ^ c * t) B d) z r (pr r hr)) :
    let π := Concrete.reduce hm (P.map (Int.castRingHom (ZMod (p^m))))
    (-(z : ZMod (p^m))).val =
      (s.filter fun i => (π g)^(c + ∑ j, w j * x i j) = π h).card := by
  classical
  let _ : Fact (1 < p^m) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hm.ne'⟩
  have hbnd := bits (hp.map (Int.castRingHom (ZMod (p^m)))) ha hd hu hc
    ((hp.natDegree_map _).trans deg) hb s hs x hw (fun j => g ^ w j) (g ^ c * t) d
  rw [← eq] at hbnd
  have he := recover hp hbnd.2.1 hbnd.2.2 pr htot hz ev
  rw [← Int.cast_natCast z, he]
  exact count_exponents hm hp deg irr s x w c g h t hg ht hs cover

end Nodes

end LiftedFilter

#print axioms LiftedFilter.improve
#print axioms LiftedFilter.lift_dvd
#print axioms LiftedFilter.Reduction.lift_eq
#print axioms LiftedFilter.Reduction.project
#print axioms LiftedFilter.Reduction.root
#print axioms LiftedFilter.Reduction.filter_one
#print axioms LiftedFilter.Reduction.filter_sum
#print axioms LiftedFilter.Reduction.recover
#print axioms LiftedFilter.Concrete.characteristic
#print axioms LiftedFilter.Concrete.actual_sum
#print axioms LiftedFilter.Transport.interpolate_constant
#print axioms LiftedFilter.Transport.exact_count
#print axioms LiftedFilter.Digits.standard_map
#print axioms LiftedFilter.Digits.rep_bounds
#print axioms LiftedFilter.Digits.rep_degree
#print axioms LiftedFilter.Digits.evaluate_eq
#print axioms LiftedFilter.Digits.exact
#print axioms LiftedFilter.Digits.count_exponents
#print axioms LiftedFilter.Digits.prefix_count

#print axioms LiftedFilter.Height.coord
#print axioms LiftedFilter.Height.vector
#print axioms LiftedFilter.Height.vector_height
#print axioms LiftedFilter.Height.vector_bits
#print axioms LiftedFilter.Height.unsigned
#print axioms LiftedFilter.Height.bound_digits
#print axioms LiftedFilter.Height.digit_height
#print axioms LiftedFilter.Height.bits
#print axioms LiftedFilter.Nodes.recover
#print axioms LiftedFilter.Nodes.count
