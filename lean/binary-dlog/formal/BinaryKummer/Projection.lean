import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Projected logarithms as correctness witnesses

The logarithm of the ambient field is used to prove existence of a
primitive vector. It is never used to build a relation matrix or to
select a solution of that matrix.
-/

namespace BinaryKummer

variable {L : Type*} [Field L] {m D : ℕ}

/-- A mathematical witness for the projection to the subgroup of order m. -/
structure Projection (L : Type*) [Field L] (D m : ℕ) where
  γ : L
  log : L → ZMod m
  order : orderOf γ = m
  value : ∀ x, x ≠ 0 → γ ^ (log x).val = x ^ (D/m)
  add : ∀ x y, x ≠ 0 → y ≠ 0 → log (x*y) = log x + log y

namespace Projection

theorem pow (W : Projection L D m) : W.γ ^ m = 1 :=
  by have h := pow_orderOf_eq_one W.γ; rw [W.order] at h; exact h

theorem exists_of_card [Fintype L] (hL : Fintype.card L - 1 = D) (hm : m ∣ D) :
    Nonempty (Projection L D m) := by
  classical
  have hd : 0 < D := by rw [← hL]; exact Nat.sub_pos_of_lt Fintype.one_lt_card
  have : NeZero m := ⟨(Nat.pos_of_dvd_of_pos hm hd).ne'⟩
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
  have hα : orderOf (a : L) = D := by
    rw [orderOf_units, ha, Nat.card_units, Nat.card_eq_fintype_card, hL]
  let γ : L := a.val ^ (D/m)
  have hg : orderOf γ = m := by
    unfold γ
    subst D
    rw [← hα]
    exact orderOf_pow_orderOf_div (by rw [hα]; exact hd.ne') (by rw [hα]; exact hm)
  have hw (x : L) : ∃ i : ZMod m, x ≠ 0 → γ ^ i.val = x ^ (D/m) := by
    by_cases hx : x = 0
    · exact ⟨0, fun h => (h hx).elim⟩
    have hy : (x ^ (D/m))^m = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hm, ← hL, FiniteField.pow_card_sub_one_eq_one _ hx]
    obtain ⟨i, hi, he⟩ := (IsPrimitiveRoot.iff_orderOf.mpr hg).eq_pow_of_pow_eq_one hy
    exact ⟨i, fun _ => by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, he]⟩
  choose log hlog using hw
  refine ⟨⟨γ,log,hg,hlog,?_⟩⟩
  intro x y hx hy
  apply ZMod.val_injective m
  apply pow_injOn_Iio_orderOf (x := γ)
  · rw [Set.mem_Iio, hg]
    exact ZMod.val_lt _
  · rw [Set.mem_Iio, hg]
    exact ZMod.val_lt _
  · dsimp only
    rw [ZMod.val_add, show ∀ n, γ ^ (n % m) = γ ^ n from fun n =>
        by rw [← hg, pow_mod_orderOf], pow_add, hlog _ hx, hlog _ hy,
        hlog _ (mul_ne_zero hx hy), mul_pow]

end Projection

/-- Generation of the projected factors, phrased without any logarithms. -/
def Generate {I : Type*} (z : I → L) (D m : ℕ) : Prop :=
  ∀ r : ℕ, (∀ i, z i ^ (D/m * r) = 1) → m ∣ r

/-- Full generation of the ambient field implies generation of every
projected component. -/
theorem generate_of_full {I : Type*} (z : I → L)
    (hD : 0 < D) (hm : m ∣ D) (h : ∀ t : ℕ, (∀ i, z i ^ t = 1) → D ∣ t) :
    Generate z D m := by
  intro r hr
  have hd := h _ hr
  have hp : 0 < D/m := Nat.div_pos (Nat.le_of_dvd hD hm) (Nat.pos_of_dvd_of_pos hm hD)
  apply Nat.dvd_of_mul_dvd_mul_left hp
  rw [Nat.div_mul_cancel hm]
  exact hd

end BinaryKummer
