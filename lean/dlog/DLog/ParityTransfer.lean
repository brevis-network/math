import DLog.VoronoiQuery
import DLog.RationalLLL

/-!
# Transporting a parity table to the original integer basis

An integral change of basis acts on parity classes by reduction modulo two.
Multiplication of the basis by a positive integer scales every squared
length by the same positive factor. The transfer itself evaluates a
matrix-vector product per entry and preserves both signs and all ties.
-/

namespace DLog.ParityTransfer

open Matrix DLog.VoronoiDescent
open DLog.RationalGeometry (QMat castMatrix)

variable {n Q : ℕ} {B U V : Basis n} {L : List (Coeff n)}

/-- Materialize the new coefficient vector of each entry. -/
def transfer (U : Basis n) (L : List (Coeff n)) : List (Coeff n) :=
  L.map (fun z => (Vector.ofFn (U *ᵥ z)).get)

@[simp] theorem transfer_length (U : Basis n) (L : List (Coeff n)) :
    (transfer U L).length = L.length := by rw [transfer, List.length_map]

theorem transfer_eq (U : Basis n) (L : List (Coeff n)) :
    transfer U L = L.map (fun z => U *ᵥ z) := by
  exact List.map_congr_left fun z _ => funext (Vector.get_ofFn _)

theorem mem_transfer (U : Basis n) {z : Coeff n} (hz : z ∈ L) :
    U *ᵥ z ∈ transfer U L := by
  rw [transfer_eq]
  exact List.mem_map.mpr ⟨z,hz,rfl⟩

/-- Reduction of the integer matrix acting on coefficient classes. -/
def modTwo (U : Basis n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  (Int.castRingHom (ZMod 2)).mapMatrix U

theorem residue_mulVec (U : Basis n) (z : Coeff n) :
    residue 2 (U *ᵥ z) = modTwo U *ᵥ residue 2 z := by
  funext i
  exact (Int.castRingHom (ZMod 2)).map_mulVec U z i

theorem modTwo_mul (U V : Basis n) : modTwo (U * V) = modTwo U * modTwo V :=
  map_mul (Int.castRingHom (ZMod 2)).mapMatrix U V

theorem modTwo_one : modTwo (1 : Basis n) = 1 :=
  map_one (Int.castRingHom (ZMod 2)).mapMatrix

theorem lengthSq_scaled (Q : ℕ) (B U : Basis n) (z : Coeff n) :
    lengthSq (Q • (B * U)) z = Q ^ 2 * lengthSq B (U *ᵥ z) := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul, Nat.cast_pow, lengthSq_int, lengthSq_int, smul_mulVec, mulVec_mulVec,
    smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- Pull each class back through the inverse modulo two and push the
chosen shortest coefficient vector forward through the integer matrix. -/
def transport (hUV : U * V = 1) (hQ : 0 < Q)
    (R : Representatives (Q • (B * U))) : Representatives B where
  rep r := U *ᵥ R.rep (modTwo V *ᵥ r)
  class_eq r := by
    rw [residue_mulVec, R.class_eq, mulVec_mulVec, ← modTwo_mul, hUV, modTwo_one, one_mulVec]
  shortest z := by
    have h := R.shortest (V *ᵥ z)
    rw [residue_mulVec, lengthSq_scaled, lengthSq_scaled, mulVec_mulVec z U V,
      hUV, one_mulVec] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos hQ)
  zero := by rw [mulVec_zero, R.zero, mulVec_zero]

theorem covers_transfer (hu : IsUnit U) (hq : 0 < Q) (hl : Covers (Q • (B * U)) L) :
    Covers B (transfer U L) := by
  obtain ⟨V,hUV⟩ := hu.exists_right_inv
  obtain ⟨R,hR⟩ := hl
  let T := transport hUV hq R
  refine ⟨T, ?_⟩
  intro z hz
  obtain ⟨hne, hr⟩ := (T.mem_entries z).mp hz
  rcases hr with ⟨r,rfl⟩ | ⟨r,rfl⟩
  · let w := R.rep (modTwo V *ᵥ r)
    have hw : w ≠ 0 := by
      intro he
      change U *ᵥ w ≠ 0 at hne
      exact hne (by rw [he, mulVec_zero])
    exact mem_transfer U (hR w ((R.mem_entries w).mpr
      ⟨hw, Or.inl ⟨modTwo V *ᵥ r, rfl⟩⟩))
  · let w := R.rep (modTwo V *ᵥ r)
    change -(U *ᵥ w) ≠ 0 at hne
    change -(U *ᵥ w) ∈ transfer U L
    rw [← mulVec_neg] at hne ⊢
    have hw : -w ≠ 0 := by
      intro he
      exact hne (by rw [he, mulVec_zero])
    exact mem_transfer U (hR (-w) ((R.mem_entries (-w)).mpr
      ⟨hw, Or.inr ⟨modTwo V *ᵥ r, rfl⟩⟩))

/-! ## Rational Gram input and the LLL change of basis -/

def gram (B : Basis n) : QMat n :=
  let M := B.map (Int.castRingHom ℚ)
  Mᵀ * M

theorem gram_cast (B : Basis n) :
    castMatrix (gram B) = (Realization.castMat B)ᵀ * Realization.castMat B := by
  have he : castMatrix (B.map (Int.castRingHom ℚ)) = Realization.castMat B := by
    ext i j
    simp [castMatrix, Realization.castMat]
  rw [gram, RationalGeometry.cast_mul, RationalGeometry.cast_transpose, he]

theorem gram_change (B U : Basis n) :
    gram (B * U) = GramMatrix.change (gram B) U := by
  simp only [gram, GramMatrix.change, FastMatrix.tabulate_eq, Matrix.map_mul,
    transpose_mul, Matrix.mul_assoc]

theorem gram_valid (hb : B.det ≠ 0) : GramMatrix.Valid (gram B) := by
  refine ⟨Realization.castMat B, ?_, gram_cast B⟩
  change (B.map (fun x => (x : ℝ))).det ≠ 0
  rw [← Int.cast_det]
  exact_mod_cast hb

/-- Integer coordinate change computed by the rational LLL routine. -/
def reduce (B : Basis n) : Basis n := RationalLLL.lll (gram B)

theorem reduce_isUnit (B : Basis n) : IsUnit (reduce B) :=
  RationalLLL.lll_isUnit (gram B)

theorem reduce_det_ne_zero (hb : B.det ≠ 0) : (B * reduce B).det ≠ 0 := by
  rw [det_mul]
  exact mul_ne_zero hb ((isUnit_iff_isUnit_det _).mp (reduce_isUnit B)).ne_zero

theorem covers_reduce (hq : 0 < Q) (hl : Covers (Q • (B * reduce B)) L) :
    Covers B (transfer (reduce B) L) :=
  covers_transfer (reduce_isUnit B) hq hl

end DLog.ParityTransfer
