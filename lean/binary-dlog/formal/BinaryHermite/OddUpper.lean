import BinaryHermite.OddSquare
import BinaryCircle.Basic

/-!
# Transferring upper-modification counts to the rectangular comparison

The variables of the comparison can be indexed by twist orbits. Each
individual upper modification contributes once, including when different
directions lead to the same orbit. Values outside the finite support
are represented by the empty tag.
-/

namespace BinaryHermite.OddHecke

open Matrix BinaryHecke

variable {O E W F T J : Type*} {L q : ℕ} [DecidableEq F]

/-- The upper count has a minus sign on the even sources. -/
def upperMatrix (L : ℕ) (tag : O → Option F) (source : E → W)
    (upper : T → W → Fin (q+1) → O) (a : T) : Matrix E F (ZMod (L^2)) :=
  Matrix.of fun e f => -(∑ i, if tag (upper a (source e) i) = some f then 1 else 0)

variable [Fintype F]

/-- Applying one reduced row sums the tagged values with multiplicity. -/
theorem upper_apply (L : ℕ) (tag : O → Option F) (source : E → W)
    (upper : T → W → Fin (q+1) → O) (a : T) (e : E) (v : F → ZMod L) :
    ((upperMatrix L tag source upper a).map (reduce L) *ᵥ v) e =
      -(∑ i, (tag (upper a (source e) i)).elim 0 v) := by
  simp only [mulVec,dotProduct,upperMatrix,Matrix.map_apply,Matrix.of_apply,
    map_neg,map_sum,neg_mul,Finset.sum_mul,Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  congr 1
  apply Fintype.sum_congr
  intro i
  cases h : tag (upper a (source e) i) with
  | none => simp
  | some f => simp

variable [VAdd T O]

/-- A finite index for relevant twist orbits. The support inclusion
may contain additional representatives. -/
structure Catalog (T : Type*) {O : Type*} [VAdd T O] (F : Type*) (ι : J ↪ O) where
  tag : O → Option F
  rep : F → O
  outside : ∀ y, tag y = none → y ∉ Set.range ι
  orbit : ∀ y f, tag y = some f → ∃ t : T, y = t +ᵥ rep f

omit [DecidableEq F] [Fintype F] in
theorem Catalog.value {ι : J ↪ O} (C : Catalog T F ι)
    (v : O → ZMod L) (hz : ∀ y, y ∉ Set.range ι → v y = 0)
    (hv : ∀ (t : T) y, v (t +ᵥ y) = v y) (y : O) :
    (C.tag y).elim 0 (v ∘ C.rep) = v y := by
  cases h : C.tag y with
  | none => exact (hz y (C.outside y h)).symm
  | some f =>
    obtain ⟨t,ht⟩ := C.orbit y f h
    rw [ht,hv]
    rfl

/-- Restrict one solution on the whole set of odd bundles to the
columns in a finite catalog and restrict its equations to even rows. -/
theorem Catalog.upper_rows {ι : J ↪ O} (C : Catalog T F ι)
    (source : E → W) (upper : T → W → Fin (q+1) → O)
    {v : O → ZMod L} {d : T → ZMod L} {h : W → ZMod L} {w : E → ZMod (L^2)}
    (hw : ∀ e, h (source e) = reduce L (w e))
    (hz : ∀ y, y ∉ Set.range ι → v y = 0)
    (hv : ∀ (t : T) y, v (t +ᵥ y) = v y)
    (he : ∀ a x, -(∑ i, v (upper a x i)) = d a * h x) :
    ∀ a, (upperMatrix L C.tag source upper a).map (reduce L) *ᵥ (v ∘ C.rep) =
      d a • (reduce L ∘ w) := by
  intro a
  funext e
  rw [upper_apply]
  simp only [C.value v hz hv,he,hw,Pi.smul_apply,smul_eq_mul,Function.comp_apply]

end BinaryHermite.OddHecke
