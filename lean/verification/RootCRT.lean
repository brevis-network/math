import Mathlib

/-!
# Separation from one evaluation at each auxiliary prime

The determinant of the Sylvester matrix bounds the product of distinct
primes sharing a root. This gives a short-vector exclusion and an
independent uniqueness test for the coefficient vector recovered from
root evaluations. The bit complexity and lattice algorithm are separate.
-/

namespace RootCRT

open Polynomial Finset

theorem abs_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    |M.det| ≤ ∏ j, ∑ i, |M i j| := by
  let π : Equiv.Perm ι → ι → ι := fun σ => ⇑σ
  let f : (ι → ι) → ℤ := fun x => ∏ i, |M (x i) i|
  have hj : Function.Injective π := Equiv.coe_fn_injective
  rw [Matrix.det_apply, Fintype.prod_sum (fun j i => |M i j|)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ σ : Equiv.Perm ι, f (π σ) := by
      refine sum_congr rfl (fun σ _ => ?_)
      change AbsoluteValue.abs _ = _
      rw [AbsoluteValue.map_units_int_smul, AbsoluteValue.map_prod]
      rfl
    _ = ∑ x ∈ univ.image π, f x := (sum_image hj.injOn).symm
    _ ≤ ∑ x, f x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
      prod_nonneg (fun _ _ => abs_nonneg _))

noncomputable def mass (P : ℤ[X]) (m : ℕ) := ∑ i ∈ range (m+1), |P.coeff i|

theorem mass_nonneg (P : ℤ[X]) (m : ℕ) : 0 ≤ mass P m :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem column (P : ℤ[X]) (h m j : ℕ) :
    (∑ i : Fin h, |if (i : ℕ) ∈ Set.Icc j (j+m) then P.coeff (i-j) else 0|) ≤ mass P m := by
  let S := univ.filter (fun i : Fin h => (i : ℕ) ∈ Set.Icc j (j+m))
  let t : Fin h → ℕ := fun i => i.val-j
  have hs : Set.InjOn t (S : Set (Fin h)) := by
    intro i hi l hl he
    have hi' : j ≤ i.val := (mem_filter.mp hi).2.1
    have hl' : j ≤ l.val := (mem_filter.mp hl).2.1
    unfold t at he
    exact Fin.ext (by omega)
  have hin : S.image t ⊆ range (m+1) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have hi' : i.val ≤ j+m := (mem_filter.mp hi).2.2
    exact mem_range.mpr (by unfold t; omega)
  simp only [apply_ite abs, abs_zero, ← sum_filter]
  calc
    (∑ i ∈ S, |P.coeff (t i)|) = ∑ i ∈ S.image t, |P.coeff i| := (sum_image (f := fun i => |P.coeff i|) hs).symm
    _ ≤ mass P m := sum_le_sum_of_subset_of_nonneg hin fun _ _ _ => abs_nonneg _

theorem resultant_bound (P D : ℤ[X]) (m n : ℕ) :
    |P.resultant D m n| ≤ mass P m ^ n * mass D n ^ m := by
  refine (abs_det _).trans ?_
  rw [Fin.prod_univ_add, mul_comm (mass P m ^ n)]
  have hp : (∏ j : Fin n, ∑ i, |P.sylvester D m n i (Fin.natAdd m j)|) ≤ mass P m ^ n := by
    have hh : (∏ j : Fin n, ∑ i, |P.sylvester D m n i (Fin.natAdd m j)|) ≤
        ∏ _ : Fin n, mass P m := by
      refine Finset.prod_le_prod (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun j _ => ?_)
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      exact column _ _ _ _
    simpa only [prod_const, card_univ, Fintype.card_fin] using hh
  have hd : (∏ j : Fin m, ∑ i, |P.sylvester D m n i (Fin.castAdd n j)|) ≤ mass D n ^ m := by
    have hh : (∏ j : Fin m, ∑ i, |P.sylvester D m n i (Fin.castAdd n j)|) ≤
        ∏ _ : Fin m, mass D n := by
      refine Finset.prod_le_prod (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun j _ => ?_)
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      exact column _ _ _ _
    simpa only [prod_const, card_univ, Fintype.card_fin] using hh
  exact mul_le_mul hd hp (prod_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    (pow_nonneg (mass_nonneg _ _) _)

variable {P D : ℤ[X]} {p m : ℕ}

theorem nonvanishing [Fact p.Prime] (hp : P.Monic)
    (irr : Irreducible (P.map (Int.castRingHom (ZMod p))))
    (hne : D ≠ 0) (hd : D.natDegree < P.natDegree) : P.resultant D ≠ 0 := by
  let f := Int.castRingHom ℚ
  have hin : Function.Injective f := Int.cast_injective
  have hi : Irreducible (P.map f) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp.isPrimitive).mp
      (Monic.irreducible_of_irreducible_map _ _ hp irr)
  have he : D.map f ≠ 0 := by
    intro h
    apply hne
    apply Polynomial.map_injective f hin
    simpa using h
  have hc : IsCoprime (P.map f) (D.map f) := by
    apply hi.coprime_iff_not_dvd.mpr
    intro h
    have := natDegree_le_of_dvd h he
    rw [hp.natDegree_map, natDegree_map_eq_of_injective hin] at this
    exact (not_le_of_gt hd) this
  have ht := Polynomial.resultant_ne_zero _ _ hc
  rw [hp.natDegree_map, natDegree_map_eq_of_injective hin, resultant_map_map] at ht
  intro h
  rw [h, map_zero] at ht
  exact ht rfl

theorem root_dvd {r : ℕ} {t : ZMod r} (hm : P.natDegree ≠ 0)
    (hp : P.eval₂ (Int.castRingHom (ZMod r)) t = 0)
    (hd : D.eval₂ (Int.castRingHom (ZMod r)) t = 0) :
    (r : ℤ) ∣ P.resultant D := by
  obtain ⟨a,c,_,_,h⟩ := exists_mul_add_mul_eq_C_resultant P D le_rfl le_rfl (.inl hm)
  have he := congrArg (Polynomial.eval₂ (Int.castRingHom (ZMod r)) t) h
  rw [eval₂_add, eval₂_mul, eval₂_mul, hp, hd, zero_mul, zero_mul, add_zero, eval₂_C] at he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp he.symm

theorem monic_mass (hp : P.Monic) : 1 ≤ mass P P.natDegree := by
  have hv := single_le_sum (s := range (P.natDegree+1))
    (f := fun i => |P.coeff i|) (fun _ _ => abs_nonneg _)
    (mem_range.mpr (Nat.lt_succ_self P.natDegree))
  rw [coeff_natDegree, hp.leadingCoeff, abs_one] at hv
  exact hv

theorem mass_cap {B : ℤ} (hB : 0 ≤ B) (hd : D.natDegree < m)
    (h : ∀ i < m, |D.coeff i| ≤ B) :
    mass D D.natDegree ≤ m * B := by
  refine (sum_le_sum (s := range (D.natDegree+1))
    (fun i hi => h i ((mem_range.mp hi).trans_le hd))).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hd) hB

/-- Distinct primes, with just one common root per prime, suffice. -/
theorem product_bound [Fact p.Prime] (hp : P.Monic)
    (irr : Irreducible (P.map (Int.castRingHom (ZMod p))))
    (hne : D ≠ 0) (hd : D.natDegree < P.natDegree)
    {S : Finset ℕ} (pr : ∀ r ∈ S, r.Prime)
    (roots : ∀ r ∈ S, ∃ t : ZMod r, P.eval₂ (Int.castRingHom (ZMod r)) t = 0 ∧
      D.eval₂ (Int.castRingHom (ZMod r)) t = 0) :
    ((S.prod id : ℕ) : ℤ) ≤ mass P P.natDegree ^ D.natDegree * mass D D.natDegree ^ P.natDegree := by
  have hc : (S : Set ℕ).Pairwise (Function.onFun IsCoprime (fun r => (r : ℤ))) := by
    intro i hi j hj hij
    exact ((Nat.coprime_primes (pr i hi) (pr j hj)).mpr hij).isCoprime
  refine (Int.le_abs_of_dvd (nonvanishing hp irr hne hd) ?_).trans (resultant_bound _ _ _ _)
  rw [Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime hc ?_
  intro r hr
  obtain ⟨t,u,v⟩ := roots r hr
  exact root_dvd (by omega) u v

/-- The lattice of homogeneous evaluation constraints has no nonzero
vector whose individual coefficients have absolute value at most B. -/
theorem exclude [Fact p.Prime] (hp : P.Monic)
    (irr : Irreducible (P.map (Int.castRingHom (ZMod p))))
    (hd : D.natDegree < P.natDegree)
    {S : Finset ℕ} (pr : ∀ r ∈ S, r.Prime)
    (roots : ∀ r ∈ S, ∃ t : ZMod r, P.eval₂ (Int.castRingHom (ZMod r)) t = 0 ∧
      D.eval₂ (Int.castRingHom (ZMod r)) t = 0)
    {B : ℤ} (hB : 0 ≤ B) (h : ∀ i < P.natDegree, |D.coeff i| ≤ B)
    (large : mass P P.natDegree ^ (P.natDegree-1) *
      ((P.natDegree : ℤ)*B)^P.natDegree < ((S.prod id : ℕ) : ℤ)) :
    D = 0 := by
  by_contra hne
  have hu := product_bound hp irr hne hd pr roots
  apply (not_le_of_gt large) (hu.trans ?_)
  exact mul_le_mul (pow_le_pow_right₀ (monic_mass hp) (by omega))
    (pow_le_pow_left₀ (mass_nonneg _ _) (mass_cap hB hd h) _)
    (pow_nonneg (mass_nonneg _ _) _) (pow_nonneg (mass_nonneg _ _) _)

/-- Evaluation at a root of P only depends on the remainder. -/
theorem residue {r : ℕ} {t : ZMod r} (Z : ℤ[X])
    (h : P.eval₂ (Int.castRingHom (ZMod r)) t = 0) :
    (Z %ₘ P).eval₂ (Int.castRingHom (ZMod r)) t =
      Z.eval₂ (Int.castRingHom (ZMod r)) t := by
  have e := congrArg (Polynomial.eval₂ (Int.castRingHom (ZMod r)) t)
    (modByMonic_add_div Z P)
  rwa [eval₂_add, eval₂_mul, h, zero_mul, add_zero] at e

/-- If a candidate V passes the range and modular checks, it is exactly
the integer remainder, regardless of the algorithm used to find it. -/
theorem certify [Fact p.Prime] (hp : P.Monic)
    (irr : Irreducible (P.map (Int.castRingHom (ZMod p))))
    {Z V : ℤ[X]} (hv : V.natDegree < P.natDegree)
    {H : ℕ}
    (true_range : ∀ i < P.natDegree, (Z %ₘ P).coeff i ∈ Set.Icc (0 : ℤ) (2^H))
    (test_range : ∀ i < P.natDegree, V.coeff i ∈ Set.Icc (0 : ℤ) (2^H))
    {S : Finset ℕ} (pr : ∀ r ∈ S, r.Prime)
    (tests : ∀ r ∈ S, ∃ t : ZMod r, P.eval₂ (Int.castRingHom (ZMod r)) t = 0 ∧
      V.eval₂ (Int.castRingHom (ZMod r)) t = Z.eval₂ (Int.castRingHom (ZMod r)) t)
    (large : mass P P.natDegree ^ (P.natDegree-1) *
      ((P.natDegree : ℤ)*2^(P.natDegree+H))^P.natDegree < ((S.prod id : ℕ) : ℤ)) :
    V = Z %ₘ P := by
  have hz : (Z %ₘ P).natDegree < P.natDegree := by
    by_cases h : Z %ₘ P = 0
    · rw [h, natDegree_zero]
      omega
    rw [natDegree_lt_iff_degree_lt h]
    exact (degree_modByMonic_lt Z hp).trans_le degree_le_natDegree
  have hd : (V - Z %ₘ P).natDegree < P.natDegree :=
    (natDegree_sub_le _ _).trans_lt (max_lt hv hz)
  apply sub_eq_zero.mp
  refine exclude hp irr hd pr ?_ (by positivity) ?_ large
  · intro r hr
    obtain ⟨t,ht,he⟩ := tests r hr
    refine ⟨t,ht,?_⟩
    rw [eval₂_sub, residue Z ht, he, sub_self]
  · intro i hi
    rw [coeff_sub]
    refine le_trans (b := (2:ℤ)^H) ?_ (pow_le_pow_right₀ (by decide) (by omega))
    have he := true_range i hi
    have ht := test_range i hi
    rw [Set.mem_Icc] at he ht
    rw [abs_le]
    omega

namespace Supply

variable {r R Q : ℕ}

def good (P : ℤ[X]) (Q b r : ℕ) : Prop :=
  ∃ t : ZMod r, P.eval₂ (Int.castRingHom (ZMod r)) t = b * (Q : ZMod r)

theorem shift_root {b : ℕ} (P : ℤ[X]) :
    good P Q b r ↔ ∃ t : ZMod r,
      (P-C ((b : ℤ)*Q)).eval₂ (Int.castRingHom (ZMod r)) t = 0 := by
  simp [good, eval₂_sub, sub_eq_zero]

theorem occurrences [Fact r.Prime] (hQ : ¬r ∣ Q) (u : ZMod r) :
    R/r ≤ ((range R).filter fun b : ℕ => u = (b : ZMod r)*Q).card := by
  let z := u / Q
  have hr : 0 < r := (Fact.out : r.Prime).pos
  have hq : (Q : ZMod r) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  rw [← card_range (R/r)]
  apply card_le_card_of_injOn (fun j => j*r+z.val)
  · intro j hj
    have hl : (j+1)*r ≤ R := (Nat.le_div_iff_mul_le hr).mp (mem_range.mp hj)
    rw [add_mul, one_mul] at hl
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.add_lt_add_left (ZMod.val_lt z) _).trans_le hl), ?_⟩
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
    exact (div_mul_cancel₀ u hq).symm
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_right hr (Nat.add_right_cancel he)

open scoped Classical in
theorem one_prime (hp : P.Monic) (hm : 0 < P.natDegree) [Fact r.Prime]
    (hr : r ≤ R) (hQ : ¬r ∣ Q) :
    R ≤ 2*P.natDegree * ((range R).filter fun b : ℕ => good P Q b r).card := by
  let f (t : ZMod r) := P.eval₂ (Int.castRingHom (ZMod r)) t
  have hk (b : ℕ) : (univ.filter (fun t => f t = (b : ZMod r)*Q)).card ≤
      P.natDegree * (if good P Q b r then 1 else 0) := by
    split
    · let g := P.map (Int.castRingHom (ZMod r)) - C ((b : ZMod r)*Q)
      have hg : g.natDegree = P.natDegree := by
        unfold g
        rw [natDegree_sub_C, hp.natDegree_map]
      have hn : g ≠ 0 := by
        intro he
        rw [he, natDegree_zero] at hg
        omega
      rw [mul_one, ← hg]
      refine (card_le_card ?_).trans ((Multiset.toFinset_card_le g.roots).trans (card_roots' g))
      intro t ht
      rw [Multiset.mem_toFinset, mem_roots hn, IsRoot.def]
      unfold g
      rw [eval_sub, eval_C, eval_map, sub_eq_zero]
      exact (mem_filter.mp ht).2
    · next he =>
      have hh : (univ.filter (fun t => f t = (b : ZMod r)*Q)) = ∅ := by
        ext t
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun h => he ⟨t,h⟩
      rw [hh, card_empty, mul_zero]
  have hsum : r*(R/r) ≤ P.natDegree * ((range R).filter fun b : ℕ => good P Q b r).card := by
    calc
      r*(R/r) = ∑ _ : ZMod r, R/r := by rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
      _ ≤ ∑ t : ZMod r, ((range R).filter fun b : ℕ => f t = (b : ZMod r)*Q).card :=
        sum_le_sum (fun t _ => occurrences hQ (f t))
      _ = ∑ b ∈ range R, (univ.filter fun t => f t = (b : ZMod r)*Q).card := by
        simp only [Finset.card_filter]
        rw [sum_comm]
      _ ≤ _ := by
        rw [card_filter (fun b => good P Q b r), Finset.mul_sum]
        exact sum_le_sum fun b _ => hk b
  rw [mul_assoc]
  have hr₀ : 0 < r := (Fact.out : r.Prime).pos
  have hv : 1 ≤ R/r := (Nat.le_div_iff_mul_le hr₀).mpr (by simpa)
  have hw := Nat.mul_le_mul_left r hv
  rw [mul_one] at hw
  have hx := Nat.div_add_mod R r
  have hy := Nat.mod_lt R hr₀
  omega

open scoped Classical in
/-- A common integer shift below R provides roots at a definite fraction
of any finite set of primes at most R and not dividing Q. -/
theorem average (hp : P.Monic) (hm : 0 < P.natDegree) (hR : 0 < R)
    (S : Finset ℕ) (pr : ∀ r ∈ S, r.Prime) (le : ∀ r ∈ S, r ≤ R)
    (ok : ∀ r ∈ S, ¬r ∣ Q) :
    ∃ b < R, S.card ≤ 2*P.natDegree * (S.filter fun r => good P Q b r).card := by
  have hs : R * S.card ≤ ∑ b ∈ range R,
      2*P.natDegree * (S.filter fun r => good P Q b r).card := by
    calc
      R*S.card = ∑ _ ∈ S, R := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ S, 2*P.natDegree * ((range R).filter fun b : ℕ => good P Q b r).card := by
        refine sum_le_sum (fun r hr => ?_)
        let _ : Fact r.Prime := ⟨pr r hr⟩
        exact one_prime hp hm (le r hr) (ok r hr)
      _ = _ := by
        simp only [Finset.card_filter, Finset.mul_sum]
        rw [sum_comm]
  by_contra! h
  have he := sum_lt_sum_of_nonempty (s := range R) (nonempty_range_iff.mpr hR.ne')
    (fun b hb => h b (mem_range.mp hb))
  rw [sum_const, card_range, smul_eq_mul] at he
  exact not_lt_of_ge hs he

end Supply

namespace Rounding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def digit (y u : E) : ℤ := ⌊inner ℝ y u / ‖u‖^2 + 1/2⌋

/-- Subtract nearest integral basis multiples, last vector first. -/
noncomputable def residual (b u : ℕ → E) : ℕ → E → E
| 0, y => y
| i+1, y => residual b u i (y - ((digit y (u i) : ℤ) : ℝ) • b i)

theorem last_digit {z l b u : E} (a : ℤ) (h : 2*‖z‖ < ‖u‖)
    (hb : inner ℝ b u = ‖u‖^2) (hl : inner ℝ l u = 0) :
    digit (z + (l+(a : ℝ) • b)) u = a := by
  have hu : 0 < ‖u‖ := by linarith [norm_nonneg z]
  have hh : 0 < ‖u‖^2 := by positivity
  have hz : |inner ℝ z u / ‖u‖^2| < 1/2 := by
    rw [abs_div, abs_of_pos hh, div_lt_iff₀ hh]
    exact (abs_real_inner_le_norm _ _).trans_lt (by nlinarith)
  rw [digit, inner_add_left, inner_add_left, real_inner_smul_left, hb, hl, zero_add,
    add_div, mul_div_cancel_right₀ _ hh.ne', Int.floor_eq_iff]
  rw [abs_lt] at hz
  constructor <;> linarith

theorem recover (b u : ℕ → E) (a : ℕ → ℤ) (z : E)
    (diag : ∀ i < m, inner ℝ (b i) (u i) = ‖u i‖^2)
    (orth : ∀ i < m, ∀ j < i, inner ℝ (b j) (u i) = 0)
    (gap : ∀ i < m, 2*‖z‖ < ‖u i‖) :
    residual b u m (z + ∑ i ∈ range m, (a i : ℝ) • b i) = z := by
  induction m with
  | zero => simp [residual]
  | succ m ih =>
    have hv : inner ℝ (∑ i ∈ range m, (a i : ℝ) • b i) (u m) = 0 := by
      rw [sum_inner]
      refine sum_eq_zero fun i hi => ?_
      rw [real_inner_smul_left, orth m (by omega) i (mem_range.mp hi), mul_zero]
    rw [sum_range_succ, residual, last_digit (a m) (gap m (by omega)) (diag m (by omega)) hv,
        ← add_assoc, add_sub_cancel_right]
    exact ih (fun i hi => diag i (by omega)) (fun i hi => orth i (by omega))
      (fun i hi => gap i (by omega))

theorem length (h : ℕ → ℝ) (hpos : ∀ i, 0 ≤ h i)
    (reduced : ∀ i, i+1 < m → h i ^ 2 ≤ 2*h (i+1)^2)
    {H : ℕ} (h₀ : 2^(m+H) < h 0) (i : ℕ) (hi : i < m) :
    2 * 2^H < h i := by
  have a (j : ℕ) (hj : j < m) : h 0 ≤ 2^j*h j := by
    induction j with
    | zero => simp
    | succ j ih =>
      refine (ih (by omega)).trans ?_
      have hl : h j ≤ 2*h (j+1) := by
        nlinarith [reduced j hj, hpos j, hpos (j+1), sq_nonneg (h (j+1))]
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^i)
  calc
    _ = (2:ℝ)^(i+1+H) := by rw [pow_add _ (i+1), pow_succ, mul_assoc]
    _ ≤ 2^(m+H) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ < h 0 := h₀
    _ ≤ _ := a i hi

theorem decode (b u : ℕ → E) (a : ℕ → ℤ) (z : E)
    (diag : ∀ i < m, inner ℝ (b i) (u i) = ‖u i‖^2)
    (orth : ∀ i < m, ∀ j < i, inner ℝ (b j) (u i) = 0)
    (reduced : ∀ i, i+1 < m → ‖u i‖^2 ≤ 2*‖u (i+1)‖^2)
    {H : ℕ} (h₀ : 2^(m+H) < ‖u 0‖) (hz : ‖z‖ ≤ 2^H) :
    residual b u m (z + ∑ i ∈ range m, (a i : ℝ) • b i) = z := by
  refine recover b u a z diag orth (fun i hi => ?_)
  exact (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2)).trans_lt
    (length (fun j => ‖u j‖) (fun j => norm_nonneg _) reduced h₀ i hi)

end Rounding

/-- The exclusion just proved implies a lower bound for the actual first
vector in Euclidean coefficient space. -/
theorem gap [Fact p.Prime] (hp : P.Monic)
    (irr : Irreducible (P.map (Int.castRingHom (ZMod p))))
    (hne : D ≠ 0) (hd : D.natDegree < P.natDegree)
    {S : Finset ℕ} (pr : ∀ r ∈ S, r.Prime)
    (roots : ∀ r ∈ S, ∃ t : ZMod r, P.eval₂ (Int.castRingHom (ZMod r)) t = 0 ∧
      D.eval₂ (Int.castRingHom (ZMod r)) t = 0)
    {H : ℕ} (large : mass P P.natDegree ^ (P.natDegree-1) *
      ((P.natDegree : ℤ)*2^(P.natDegree+H))^P.natDegree < ((S.prod id : ℕ) : ℤ))
    {v : EuclideanSpace ℝ (Fin P.natDegree)}
    (coords : ∀ i : Fin P.natDegree, v i = (D.coeff i : ℝ)) :
    2^(P.natDegree+H) < ‖v‖ := by
  by_contra! h
  apply hne
  refine exclude hp irr hd pr roots (by positivity) ?_ large
  intro i hi
  have he : |v ⟨i,hi⟩| ≤ (2:ℝ)^(P.natDegree+H) := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le v ⟨i,hi⟩).trans h
  rw [coords, ← Int.cast_abs] at he
  apply (Int.cast_le (R := ℝ)).mp
  rw [Int.cast_pow, Int.cast_ofNat]
  exact he

/-- Nearest-plane decoding from one evaluation per prime. The basis,
orthogonal projections, and coset relation are explicit hypotheses. -/
theorem decode_from_roots [Fact p.Prime] (hp : P.Monic)
    (irr : Irreducible (P.map (Int.castRingHom (ZMod p))))
    (hne : D ≠ 0) (hd : D.natDegree < P.natDegree)
    {S : Finset ℕ} (pr : ∀ r ∈ S, r.Prime)
    (roots : ∀ r ∈ S, ∃ t : ZMod r, P.eval₂ (Int.castRingHom (ZMod r)) t = 0 ∧
      D.eval₂ (Int.castRingHom (ZMod r)) t = 0)
    {H : ℕ} (large : mass P P.natDegree ^ (P.natDegree-1) *
      ((P.natDegree : ℤ)*2^(P.natDegree+H))^P.natDegree < ((S.prod id : ℕ) : ℤ))
    (b u : ℕ → EuclideanSpace ℝ (Fin P.natDegree))
    (coords : ∀ i : Fin P.natDegree, u 0 i = (D.coeff i : ℝ))
    (diag : ∀ i < P.natDegree, inner ℝ (b i) (u i) = ‖u i‖^2)
    (orth : ∀ i < P.natDegree, ∀ j < i, inner ℝ (b j) (u i) = 0)
    (reduced : ∀ i, i+1 < P.natDegree → ‖u i‖^2 ≤ 2*‖u (i+1)‖^2)
    {y z : EuclideanSpace ℝ (Fin P.natDegree)} (hz : ‖z‖ ≤ 2^H)
    (coset : ∃ a : ℕ → ℤ, y = z + ∑ i ∈ range P.natDegree, (a i : ℝ) • b i) :
    Rounding.residual b u P.natDegree y = z := by
  obtain ⟨a,rfl⟩ := coset
  exact Rounding.decode b u a z diag orth reduced (gap hp irr hne hd pr roots large coords) hz

end RootCRT

#print axioms RootCRT.abs_det
#print axioms RootCRT.resultant_bound
#print axioms RootCRT.nonvanishing
#print axioms RootCRT.root_dvd
#print axioms RootCRT.product_bound
#print axioms RootCRT.exclude
#print axioms RootCRT.residue
#print axioms RootCRT.certify
#print axioms RootCRT.Supply.shift_root
#print axioms RootCRT.Supply.occurrences
#print axioms RootCRT.Supply.one_prime
#print axioms RootCRT.Supply.average
#print axioms RootCRT.Rounding.last_digit
#print axioms RootCRT.Rounding.recover
#print axioms RootCRT.Rounding.length
#print axioms RootCRT.Rounding.decode
#print axioms RootCRT.gap
#print axioms RootCRT.decode_from_roots
