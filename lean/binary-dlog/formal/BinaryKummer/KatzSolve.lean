import BinaryKummer.KatzTable
import BinaryKummer.FamilySolve

/-!
# Computing the full Kummer linear-factor table under the character bound

This specializes the full-field theorem to the explicit kernel computation.
The character bound occurs only in the proof. The computation takes no
matrix solution or factorization of the retained modulus as input.
-/

namespace BinaryKummer.Full

open BinaryLog BinaryHecke.Normalize Family

variable {q r d : ℕ} {F K U L : Type*} [Field F] [Field K] [CommGroup U] [Field L]
  [Fintype F] [Fintype K] [Fintype U]
  [DecidableEq F] [DecidableEq U] [DecidableEq K] [DecidableEq L]
  {g c : Fˣ} {A : Circle F K U q} {f : K →+* L} {θ : L}

/-- Solve the public homogeneous system, extend its coordinates to the
quadratic field, combine the small-prime part and reconstruct the base. -/
def solveMatrix (H : Global.Retained (Cofactor.kummerPart q r d) q d)
    (hA : Polar A) (D : Global.Data (Cofactor.kummerPart q r d) q d g c)
    (f : K →+* L) (θ : L) (idx : F ≃ Fin q) (cols : List U) (is : List K) :
    L × (K → ℕ) :=
  let x := (matrixPair D A idx cols).1
  let z := fun i => θ + f i
  let t := table H z is (D.extend hA x)
  (recoverBase (q^(2*d)-1) z is t,t)

section Correct

variable [Fintype L] [CharP F 2] [CharP K 2] [CharP L 2]

theorem solveMatrix_correct (hq : 4 ≤ q) (hqr : q = 2^r) (hqd : q = d+1)
    (hA : Polar A) (hc : c^2 = g)
    (D : Global.Data (Cofactor.kummerPart q r d) q d g c)
    (hL : Fintype.card L = q^(2*d))
    (hθq : θ^q = (f (A.e c.val))^2 * θ) (hθ : θ ≠ 0)
    (idx : F ≃ Fin q) (cols : List U) (hc' : ∀ i, i ∈ cols)
    (is : List K) (cover : ∀ i, i ∈ is)
    (hbound : ∀ χ : L →*₀ ℂ, (∃ x : L, x ≠ 0 ∧ χ x ≠ 1) →
      ‖∑ i : K, χ (θ + f i)‖ ≤ ((d:ℝ)-1)*q) :
    let t := solveMatrix (retained hq hqr hqd) hA D f θ idx cols is
    orderOf t.1 = q^(2*d)-1 ∧ ∀ z, t.1 ^ t.2 z = θ + f z ∧ t.2 z < q^(2*d)-1 := by
  let _ : NeZero (Cofactor.kummerPart q r d) := ⟨(retained hq hqr hqd).pos.ne'⟩
  obtain ⟨hex,hv⟩ := of_katz hq hqr hqd hA hc D hL hθq hθ is cover hbound
  exact hv _ _ (matrixPair_valid D A idx cols hc' hex)

end Correct

/-- Build the circle, enumerate both indexes and evaluate the character
directly from the generator, with no precomputed matrix coefficients. -/
def solve (hq : 4 ≤ q) (hqr : q = 2^r) (hqd : q = d+1)
    (hF : Fintype.card F = q) (hK : Fintype.card K = q^2)
    (e : F →+* K) (f : K →+* L) (c : Fˣ) (hc : orderOf (c^2) = d)
    (θ : L) (idx : F ≃ Fin q) (coeff : K ≃ Fin (q^2)) :
    L × (K → ℕ) :=
  let _ := Fintype.ofList (Enumerate.points q coeff) (Enumerate.mem_points coeff)
  let H := retained hq hqr hqd
  let D := Global.buildData (H.data hF hc rfl)
  have hA : Polar (Enumerate.circle hF idx e) := by
    rw [Enumerate.circle_eq]
    exact Realize.polar hF hK e
  solveMatrix H hA D f θ idx (Enumerate.points q coeff) (Search.elements coeff)

variable [Fintype L] [CharP F 2] [CharP K 2] [CharP L 2]

/-- All q² exponents and their common generator are returned by the
computation under the indicated character-sum hypothesis. -/
theorem solve_correct (hq : 4 ≤ q) (hqr : q = 2^r) (hqd : q = d+1)
    (hF : Fintype.card F = q) (hK : Fintype.card K = q^2)
    (hL : Fintype.card L = q^(2*d))
    (e : F →+* K) (f : K →+* L) (c : Fˣ) (hc : orderOf (c^2) = d)
    (θ : L) (hθ : θ^d = f (e ((c^2 : Fˣ) : F)))
    (idx : F ≃ Fin q) (coeff : K ≃ Fin (q^2))
    (hbound : ∀ χ : L →*₀ ℂ, (∃ x : L, x ≠ 0 ∧ χ x ≠ 1) →
      ‖∑ i : K, χ (θ + f i)‖ ≤ ((d:ℝ)-1)*q) :
    let t := solve hq hqr hqd hF hK e f c hc θ idx coeff
    orderOf t.1 = q^(2*d)-1 ∧ ∀ z, t.1 ^ t.2 z = θ + f z ∧ t.2 z < q^(2*d)-1 := by
  let _ := Fintype.ofList (Enumerate.points q coeff) (Enumerate.mem_points coeff)
  let H := retained hq hqr hqd
  let D := Global.buildData (H.data hF hc rfl)
  have hA : Polar (Enumerate.circle hF idx e) := by
    rw [Enumerate.circle_eq]
    exact Realize.polar hF hK e
  have hne : θ ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by omega : d ≠ 0)] at hθ
    exact ((map_ne_zero f).mpr ((map_ne_zero e).mpr (c^2 : Fˣ).ne_zero)) hθ.symm
  have hp : θ^q = (f ((Enumerate.circle hF idx e).e c.val))^2*θ := by
    change θ^q = (f (e c.val))^2*θ
    rw [hqd,pow_succ,hθ,Units.val_pow_eq_pow_val,map_pow,map_pow]
  have cover (i : K) : i ∈ Search.elements coeff :=
    List.mem_map.mpr ⟨coeff i,List.mem_finRange _,coeff.symm_apply_apply i⟩
  exact solveMatrix_correct hq hqr hqd hA rfl D hL hp hne idx
    (Enumerate.points q coeff) (Enumerate.mem_points coeff) (Search.elements coeff) cover hbound

end BinaryKummer.Full
