import Extension
import RootCRT

/-!
# Exact affine counts from one root per auxiliary prime

The modular checks in this theorem use only one scalar value at each
prime. They certify any candidate polynomial with the indicated bounds.
-/

namespace SingleRoot

open Polynomial Finset LiftedFilter LiftedFilter.Digits LiftedFilter.Height

variable {p m : ℕ}

theorem coeff_le {V : ℤ[X]} (hv : Pos V) (i : ℕ) : V.coeff i ≤ V.eval 1 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one]
  by_cases hi : i ∈ V.support
  · exact single_le_sum (f := fun n => V.coeff n) (fun j _ => hv j) hi
  · rw [Polynomial.notMem_support_iff.mp hi]
    exact sum_nonneg fun j _ => hv j

open scoped Classical in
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
    {H : ℕ} (height : H = budget m (p^m) U ((k*d*W+d)*B) - 1)
    {V : ℤ[X]} (hv : V.natDegree < m)
    (bounds : ∀ i < m, V.coeff i ∈ Set.Icc (0 : ℤ) (2^H))
    (tests : ∀ r ∈ T, ∃ v : ZMod r,
      P.eval₂ (Int.castRingHom (ZMod r)) v = 0 ∧
      V.eval₂ (Int.castRingHom (ZMod r)) v =
        (evaluate (hp.map (Int.castRingHom (ZMod (p^m)))) s x
          (fun i => g ^ w i) (g ^ c * t) B d).eval₂ (Int.castRingHom (ZMod r)) v)
    (large : RootCRT.mass P m ^ (m-1) * ((m : ℤ)*2^(m+H))^m < ((T.prod id : ℕ) : ℤ)) :
    let π := Concrete.reduce hm (P.map (Int.castRingHom (ZMod (p^m))))
    (-((V.coeff 0) : ZMod (p^m))).val =
      (s.filter fun i => (π g)^(c + ∑ j, w j * x i j) = π h).card := by
  classical
  let _ : Fact (1 < p^m) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hm.ne'⟩
  have hi : Irreducible (P.map (Int.castRingHom (ZMod p))) := by
    rw [Polynomial.map_map] at irr
    have hh : (Concrete.lower p hm).comp (Int.castRingHom (ZMod (p^m))) =
        Int.castRingHom (ZMod p) := Subsingleton.elim _ _
    rwa [hh] at irr
  have hvec := vector_bits (hp.map (Int.castRingHom (ZMod (p^m)))) ha hd hu hc
    ((hp.natDegree_map _).trans deg) hb s hs x hw (fun j => g ^ w j) (g ^ c * t) d
  rw [← eq] at hvec
  have he := RootCRT.certify hp hi (deg.symm ▸ hv)
    (H := H) (fun i _ => ⟨hvec.1 i, (coeff_le hvec.1 i).trans (by rw [height]; exact hvec.2)⟩)
    (fun i h => bounds i (h.trans_eq deg)) pr tests (by rw [deg]; exact large)
  rw [he]
  exact count_exponents hm hp deg irr s x w c g h t hg ht hs cover

end SingleRoot

#print axioms SingleRoot.coeff_le
#print axioms SingleRoot.count
