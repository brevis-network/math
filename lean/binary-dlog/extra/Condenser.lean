import RankLoss
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.ZMod.Basic

/-!
# Folded evaluations and the stopping test over a prime power

The first part uses a polynomial basis with distinct initial degrees.
The last theorem lifts a field detection criterion on the annihilator
of a fixed matrix Z. It does not infer equality modulo p^e from equality
modulo p alone.
-/
namespace Adaptive.Condenser
open Matrix Polynomial Finset

section Field
variable {F : Type*} [Field F] {r c w k J : ℕ}

noncomputable def folded (θ : F) (f : Fin r → F[X]) : Matrix (Fin r) (Fin r) F[X] :=
  Matrix.of fun i j => (f j).comp (C (θ^(i : ℕ)) * X)

noncomputable def block (w : ℕ) (θ : F) (f : Fin r → F[X]) (a : F) :
    Matrix (Fin w) (Fin r) F :=
  Matrix.of fun i j => eval (a*θ^(i : ℕ)) (f j)

/-- After taking out the orders at zero, the specialization is Vandermonde. -/
theorem folded_det (θ : F) (f : Fin r → F[X]) (d : Fin r → ℕ) (g : Fin r → F[X])
    (factor : ∀ j, f j = X^(d j)*g j) (hg : ∀ j, eval 0 (g j) = 1)
    (inj : Function.Injective fun j => θ^(d j)) :
    (folded θ f).det ≠ 0 := by
  let M : Matrix (Fin r) (Fin r) F[X] := Matrix.of fun i j =>
    C ((θ^(d j))^(i : ℕ)) * (g j).comp (C (θ^(i : ℕ)) * X)
  have atZero : M.map (evalRingHom 0) = (vandermonde fun j => θ^(d j))ᵀ := by
    ext i j
    simp [M, vandermonde_apply, eval_comp, hg]
  have hm : M.det ≠ 0 := by
    intro he
    have h := congrArg (evalRingHom 0) he
    rw [RingHom.map_det, RingHom.mapMatrix_apply, atZero, det_transpose, map_zero] at h
    exact det_vandermonde_ne_zero_iff.mpr inj h
  have rewrite : folded θ f = M * diagonal (fun j => (X : F[X])^(d j)) := by
    ext i j
    simp only [folded, Matrix.of_apply, factor, Polynomial.mul_comp, pow_comp, X_comp,
      mul_pow, ← map_pow, Matrix.mul_diagonal, M, ← pow_mul]
    rw [Nat.mul_comm (i : ℕ) (d j)]
    ac_rfl
  rw [rewrite, det_mul, det_diagonal]
  exact mul_ne_zero hm (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ X_ne_zero)

theorem window_loss (θ : F) (f : Fin r → F[X]) (a : Fin J → F)
    (fit : r+k ≤ w+1) (degrees : ∀ j, (f j).natDegree ≤ c-1)
    (hn : (folded θ f).det ≠ 0)
    (separate : Function.Injective fun t : Fin J × Fin k => a t.1 * θ ^ (t.2 : ℕ)) :
    (∑ i, (r-(block w θ f (a i)).rank))*k ≤ r*(c-1) := by
  classical
  let points (t : Fin J × Fin k) := a t.1 * θ ^ (t.2 : ℕ)
  have deg (i j) : ((folded θ f) i j).natDegree ≤ c-1 := by
    simp only [folded, Matrix.of_apply, natDegree_comp]
    exact (Nat.mul_le_mul_left _ (natDegree_C_mul_le _ X)).trans (by simpa using degrees j)
  have all := RankLoss.loss_sum (folded θ f) (c-1) deg (univ.image points) id id hn
  rw [Finset.sum_image (show Function.Injective points from separate).injOn,
    Fintype.sum_prod_type] at all
  apply le_trans _ all
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hsum (x : ℕ) : x*k = ∑ _ : Fin k, x := by simp [mul_comm]
  rw [hsum]
  apply Finset.sum_le_sum
  intro j _
  let sel (b : Fin r) : Fin w := ⟨j.val+b.val, by omega⟩
  have hs : RankLoss.specialize (folded θ f) (points (i,j)) =
      (block w θ f (a i)).submatrix sel id := by
    ext u v
    simp [RankLoss.specialize, folded, points, block, sel, pow_add, eval_comp]
    ring_nf
  rw [hs]
  exact Nat.sub_le_sub_left (rank_submatrix_le _ _ _) _

open LinearMap Module in
theorem composition_loss {m : ℕ} (A : Matrix (Fin w) (Fin c) F)
    (B : Matrix (Fin c) (Fin m) F) :
    (A*B).rank + finrank F ↥(B.mulVecLin.range ⊓ A.mulVecLin.ker) = B.rank := by
  let P := B.mulVecLin.range
  let L := A.mulVecLin
  have h := (L.comp P.subtype).finrank_range_add_finrank_ker
  rw [range_comp, Submodule.range_subtype, ker_comp] at h
  have he := (Submodule.equivMapOfInjective P.subtype P.subtype_injective
    (Submodule.comap P.subtype L.ker)).finrank_eq
  rw [Submodule.map_comap_subtype] at he
  rw [he] at h
  rw [Matrix.rank, mulVecLin_mul, range_comp]
  exact h

/-- Frobenius' rank inequality in the form needed for the same block
to measure the row and column spaces at once. -/
theorem two_sided (T : Matrix (Fin c) (Fin c) F) (V : Matrix (Fin w) (Fin c) F) :
    (V*T).rank + (V*Tᵀ).rank ≤ T.rank + (V*T*Vᵀ).rank := by
  have h := composition_loss V T
  have g := composition_loss V (T*Vᵀ)
  have hsub : (T*Vᵀ).mulVecLin.range ≤ T.mulVecLin.range := by
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hm := Submodule.finrank_mono (inf_le_inf hsub (le_refl V.mulVecLin.ker))
  rw [← Matrix.mul_assoc] at g
  rw [← rank_transpose (V*Tᵀ), transpose_mul, transpose_transpose]
  omega

/-- Combining two window loss estimates requires no full-rank sample. -/
theorem half (T : Matrix (Fin c) (Fin c) F) (V : Fin J → Matrix (Fin w) (Fin c) F)
    (pos : 0 < T.rank) (many : 4*(c-1) < J*k)
    (left : (∑ i, (T.rank - (V i*T).rank))*k ≤ T.rank*(c-1))
    (right : (∑ i, (T.rank - (V i*Tᵀ).rank))*k ≤ T.rank*(c-1)) :
    ∃ i, T.rank ≤ 2*(V i*T*(V i)ᵀ).rank := by
  by_contra! bad
  have hl (i : Fin J) (_ : i ∈ univ) : T.rank ≤
      2*((T.rank-(V i*T).rank)+(T.rank-(V i*Tᵀ).rank)) := by
    have step := two_sided T (V i)
    have small := bad i
    omega
  have bound := Nat.mul_le_mul_right k (Finset.sum_le_sum hl)
  rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum, sum_add_distrib, mul_assoc 2, add_mul] at bound
  have strict : 2*(T.rank*(c-1)+T.rank*(c-1)) < J*T.rank*k := by
    calc
      _ = T.rank*(4*(c-1)) := by ring
      _ < T.rank*(J*k) := Nat.mul_lt_mul_of_pos_left many pos
      _ = _ := by ring
  omega

end Field

section Primary
variable {ι κ σ : Type*} [Fintype ι]

def Divides (p : ℤ) (a : Matrix ι κ ℤ) := ∀ i j, p ∣ a i j

omit [Fintype ι] in
theorem zero_cast (p : ℕ) (a : Matrix ι κ ℤ) :
    a.map (Int.castRingHom (ZMod p)) = 0 ↔ Divides (p : ℤ) a := by
  rw [← Matrix.ext_iff]
  simp only [Matrix.map_apply, Matrix.zero_apply,
    Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd, Divides]

omit [Fintype ι] in
theorem cancel (p : ℤ) (hp : p ≠ 0) (e : ℕ) (a : Matrix ι κ ℤ) :
    Divides (p^(e+1)) (p • a) ↔ Divides (p^e) a := by
  simp only [Divides, Matrix.smul_apply, smul_eq_mul, pow_succ', mul_dvd_mul_iff_left hp]

omit [Fintype ι] in
theorem mod_step {p e : ℕ} (A : Matrix ι κ ℤ) (h : Divides ((p : ℤ)^(e+1)) A) :
    A.map (Int.castRingHom (ZMod p)) = 0 := by
  rw [zero_cast]
  exact fun i j => dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) (h i j)

/-- If the measurements detect every nonzero field matrix annihilating Z,
they detect every nonzero such matrix over every power of the prime. -/
theorem primary_zero (p : ℕ) (hp : 0 < p) (Z : Matrix ι ι ℤ)
    (V : σ → Matrix κ ι ℤ)
    (detect : ∀ A : Matrix ι ι (ZMod p),
      A * Z.map (Int.castRingHom (ZMod p)) = 0 →
      (∀ j, let W := (V j).map (Int.castRingHom (ZMod p))
            W * A * Wᵀ = 0) → A = 0)
    (e : ℕ) (T : Matrix ι ι ℤ)
    (ann : Divides ((p : ℤ)^e) (T*Z))
    (tests : ∀ j, Divides ((p : ℤ)^e) (V j * T * (V j)ᵀ)) :
    Divides ((p : ℤ)^e) T := by
  have h0 : (p : ℤ) ≠ 0 := by omega
  induction e generalizing T with
  | zero => simp [Divides]
  | succ e ih =>
    have div : Divides (p : ℤ) T := by
      apply (zero_cast p T).mp
      apply detect
      · simpa only [Matrix.map_mul] using mod_step _ ann
      · intro j
        simpa only [Matrix.map_mul, Matrix.transpose_map] using mod_step _ (tests j)
    unfold Divides at div
    choose S hs using div
    let B := Matrix.of S
    have ht : T = (p : ℤ) • B := by ext i j; exact hs i j
    rw [ht, cancel _ h0]
    apply ih
    · apply (cancel _ h0 _ _).mp
      rwa [ht, Matrix.smul_mul] at ann
    · intro j
      apply (cancel _ h0 _ _).mp
      have h := tests j
      rwa [ht, Matrix.mul_smul, Matrix.smul_mul] at h

end Primary

section Repair
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]

/-- First use a generalized inverse of B P to turn P into an actual
projection onto ker B. The invisible subspace remains invisible. -/
theorem repair (B P J Z : V →ₗ[R] V)
    (fixed : ∀ x, B x = 0 → P x = x)
    (inverse : ∀ x, B (P (J (B (P x)))) = B (P x))
    (ann : ∀ z, P (Z z) = 0) :
    let H := P - P.comp (J.comp (B.comp P))
    LinearMap.range H = LinearMap.ker B ∧
    (∀ x, H (H x) = H x) ∧ (∀ z, H (Z z) = 0) := by
  intro H
  have zero (x) : B (H x) = 0 := by
    change B (P x - P (J (B (P x)))) = 0
    rw [map_sub, inverse, sub_self]
  have keep (x) (hx : B x = 0) : H x = x := by
    change P x - P (J (B (P x))) = x
    rw [fixed x hx, hx, map_zero, map_zero, sub_zero]
  refine ⟨?_, fun x => keep _ (zero x), ?_⟩
  · ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact zero x
    · intro h
      exact ⟨v,keep v h⟩
  · intro z
    change P (Z z) - P (J (B (P (Z z)))) = 0
    rw [ann, map_zero, map_zero, map_zero, sub_self]

/-- On the second pass, only the columns matching the chosen right
coordinates need to be expanded. -/
theorem selected (H : V →ₗ[R] V) (U : W →ₗ[R] V) (L : V →ₗ[R] W)
    (id : ∀ w, L (H (U w)) = w)
    (complete : ∀ x, H (U (L (H x))) = H x) :
    Function.Injective (H.comp U) ∧ LinearMap.range (H.comp U) = LinearMap.range H := by
  constructor
  · exact Function.LeftInverse.injective (g := L) id
  · ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨U w, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨L (H x), complete x⟩

end Repair
#print axioms repair
#print axioms selected
#print axioms folded_det
#print axioms window_loss
#print axioms two_sided
#print axioms half
#print axioms primary_zero

end Adaptive.Condenser
