import BinaryHecke.OldSelf
import BinaryHecke.Spherical

/-!
# From a primitive spherical vector to exact old-line divisibility

The spherical table forces the first coefficient to divide every
coordinate. Normalization therefore makes this coefficient a unit.
The spherical norm identity then supplies the unit factor in the
marked-level self-pairing.
-/

namespace BinaryHecke

open Parameters Dihedral
open scoped BinaryHecke.Old.IntegralSystem

namespace Spherical

variable {Γ X R : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  [DecidableEq X] [CommRing R]

omit [AddCommGroup Γ] in
/-- Every nonzero entry occurs in at least one of the three families
counted by the spherical table. -/
theorem Counted.cover {T : Finset Γ} {s j c : Γ → X} {F : X → R}
    (h : Counted T s j c F) {x : X} (hx : F x ≠ 0) :
    (∃ z ∈ T, s z = x) ∨ (∃ z ∈ T, j z = x) ∨ (∃ z ∉ T, c z = x) := by
  have hc := h x hx
  by_cases hs : 0 < (T.filter fun z => s z = x).card
  · obtain ⟨z, hz⟩ := Finset.card_pos.mp hs
    exact .inl ⟨z, Finset.mem_filter.mp hz⟩
  by_cases hj : 0 < (T.filter fun z => j z = x).card
  · obtain ⟨z, hz⟩ := Finset.card_pos.mp hj
    exact .inr (.inl ⟨z, Finset.mem_filter.mp hz⟩)
  have hp : 0 < (Tᶜ.filter fun z => c z = x).card := by omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hp
  obtain ⟨hz, hzx⟩ := Finset.mem_filter.mp hz
  exact .inr (.inr ⟨z, Finset.mem_compl.mp hz, hzx⟩)

namespace Table

variable {q a : R} {b F : X → R} (D : Table Γ q a b F)

include D

theorem first_dvd (hq : IsUnit q) (h₁ : IsUnit (q-1)) (x : X) : a ∣ F x := by
  by_cases hx : F x = 0
  · rw [hx]
    exact dvd_zero _
  rcases D.counted.cover hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · rw [(D.rational_values hq hz).1]
    exact dvd_mul_left _ _
  · rw [(D.rational_values hq hz).2, dvd_neg]
  · rw [D.pair_value hq h₁ hz, dvd_neg]
    exact dvd_mul_left _ _

theorem first_unit (hq : IsUnit q) (h₁ : IsUnit (q-1)) (hn : ∃ x, F x = 1) :
    IsUnit a := by
  obtain ⟨x, hx⟩ := hn
  exact isUnit_of_dvd_one (hx ▸ D.first_dvd hq h₁ x)

end Table
end Spherical

namespace Old.IntegralSystem

variable {n a s q N C p e : ℕ} [Fact p.Prime] {T : Type*} [CommRing T] [Algebra ℤ_[p] T]
    {g : Good n a s q N C} {he : 0 < e} {hd : p^e ∣ remaining n q C}
    {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (A : IntegralSystem g he hd T) {c : ℤ_[p]}
    (D : Spherical.Table Γ (q:ℤ_[p]) c A.P.b A.P.F)
    (hΓ : Fintype.card Γ ≤ q^C) {z : Γ}
    (hz : D.η z = (PadicCharacter.lift g he hd).u^2 ∨
      (D.η z)⁻¹ = (PadicCharacter.lift g he hd).u^2)

include hΓ hz

theorem spherical_norm_unit : IsUnit (weighted A.P.b A.P.F A.P.F) := by
  have hp := (dvd_pow_self p he.ne').trans hd
  have h₁ := g.padic_q_power hp (by decide : 0 < 1) (by have := g.c_min; omega)
  rw [pow_one] at h₁
  exact D.padic_norm_unit g he hd (PadicCharacter.lift g he hd).reduction
    (D.first_unit (g.padic_q hp) h₁ A.P.normalized) hΓ hz

theorem self_unit_of_table (hhi : ¬p^(e+1) ∣ q^N-1) :
    ∃ v : ℤ_[p], IsUnit v ∧
      weighted A.P.w (A.ι (A.j A.h)) (A.ι (A.j A.h)) = (p:ℤ_[p])^e * v :=
  A.self_unit hhi (A.spherical_norm_unit D hΓ hz)

end Old.IntegralSystem
end BinaryHecke
