import BinaryHecke.LangClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Descent of Lang solutions

For Q rational of order dividing d, a solution over an algebraic closure
is already defined over the extension of degree d. The descent uses both
coordinates and the actual group homomorphism on points.
-/

namespace BinaryHecke.Model

open WeierstrassCurve

variable {k K L : Type*} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [DecidableEq K] [DecidableEq L] {A C : k}

variable (K L A C) in
noncomputable def extend : Point K A C →+ Point L A C :=
  Affine.Point.baseChange K L (W' := curve A C)

theorem extend_injective : Function.Injective (extend K L A C) :=
  Affine.Point.map_injective (W' := curve A C) (Algebra.ofId K L)

theorem descend [Fintype K] (P : Point L A C)
    (hx : x P ^ Fintype.card K = x P) (hy : y P ^ Fintype.card K = y P) :
    ∃ Q : Point K A C, extend K L A C Q = P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some z w h =>
    obtain ⟨u,rfl⟩ := Kloosterman.preimage (algebraMap K L) rfl
      (show z ^ Fintype.card K = z from hx)
    obtain ⟨v,rfl⟩ := Kloosterman.preimage (algebraMap K L) rfl
      (show w ^ Fintype.card K = w from hy)
    have h' := ((curve A C).baseChange_nonsingular (Algebra.ofId K L).injective u v).mp h
    exact ⟨.some u v h',rfl⟩

variable [Fintype k] {d q : ℕ}

theorem extend_comm (Z : Point K A C) :
    π L A C (extend K L A C Z) = extend K L A C (π K A C Z) := by
  cases Z with
  | zero => rfl
  | some z w h =>
    unfold π extend Affine.Point.baseChange
    rw [Affine.Point.map_some,Affine.Point.map_some,Affine.Point.map_some,
        Affine.Point.map_some,Affine.Point.some.injEq]
    exact ⟨(map_pow (algebraMap K L) z _).symm,(map_pow (algebraMap K L) w _).symm⟩

private theorem shift_power {P Q : Point L A C} (hfix : π L A C Q = Q)
    (hlang : π L A C P = P + Q) (u : Point L A C → L)
    (hu : ∀ Z, u (π L A C Z) = u Z ^ Fintype.card k) (i : ℕ) :
    u P ^ (Fintype.card k ^ i) = u (P + i • Q) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_mul,ih,← hu,map_add,map_nsmul,hfix,hlang,succ_nsmul]
    abel_nf

variable [Fintype K] [CharP k 2] [CharP K 2]

omit [CharP K 2] in
private theorem lang_descent [CharP L 2] [IsAlgClosed L] (hc : C ≠ 0)
    (hK : Fintype.card K = Fintype.card k ^ d) (Q : Point K A C)
    (hfix : π K A C Q = Q) (hQ : d • Q = 0) :
    ∃ P : Point K A C, π K A C P = P+Q := by
  let f := extend K L A C
  have hfix' : π L A C (f Q) = f Q := by rw [extend_comm,hfix]
  obtain ⟨P,hP⟩ := lang_surjective A hc (f Q)
  rw [AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_eq_iff_eq_add'] at hP
  have hu (u : Point L A C → L) (h : ∀ Z, u (π L A C Z) = u Z ^ Fintype.card k) :
      u P ^ Fintype.card K = u P := by
    rw [hK,shift_power hfix' hP u h,← map_nsmul,hQ,map_zero,add_zero]
  obtain ⟨R,rfl⟩ := descend (K:=K) P (hu x x_frob) (hu y y_frob)
  refine ⟨R,extend_injective (L:=L) ?_⟩
  rw [← extend_comm,hP,map_add]

/-- The Lang equation is solvable in the indicated finite field itself.
No geometric existence assumption is used. -/
theorem lang_exists (hc : C ≠ 0) (hk : Fintype.card k = q)
    (hK : Fintype.card K = q^d) (Q : Point K A C)
    (hfix : π K A C Q = Q) (hQ : addOrderOf Q ∣ d) :
    ∃ P : Point K A C, π K A C P = P+Q := by
  classical
  apply lang_descent (L:=AlgebraicClosure K) hc (by rw [hk,hK]) Q hfix
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hQ

/-- Only the rational point of the specified order needs to be supplied. -/
theorem data_of_point [DecidableEq k] (hc : C ≠ 0) (hk : Fintype.card k = q)
    (hK : Fintype.card K = q^d) (hd : 2 < d) (Q : Point k A C)
    (hQ : addOrderOf Q = d) :
    ∃ D : Elliptic.Data q d (Point K A C) K, D.Q = includePoint K A C Q ∧
      D.π = π K A C ∧ D.x = x ∧
      Nonempty (Anti.Ordinary D (algebraMap k K A) (algebraMap k K C)) := by
  have ho : addOrderOf (includePoint K A C Q) = d := (include_order Q).trans hQ
  obtain ⟨P,hP⟩ := lang_exists hc hk hK _ (include_fixed Q) ho.dvd
  exact ⟨data hk hd _ P ho (include_fixed Q) hP,rfl,rfl,rfl,
    ⟨ordinary hk hd _ P ho (include_fixed Q) hP hc⟩⟩

end BinaryHecke.Model
