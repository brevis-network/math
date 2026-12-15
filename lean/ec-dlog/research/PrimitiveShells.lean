import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite parts of the primitive-shell obstruction. The modular transformation
    formulas and asymptotic estimates are separate mathematical inputs. -/
namespace ECIdentity.PrimitiveShells

theorem odd_orientation {A : Type*} [AddCommGroup A] (f : A → Bool)
    {v w m : A} (different : f (-v) ≠ f v) (agree : f v = f w)
    (mid : m + m = v + w) : m ≠ 0 := by
  intro h
  rw [h, zero_add] at mid
  have t : -v = w := by
    rw [← zero_add (-v), ← mid.symm]
    simp [add_assoc]
  exact different ((congrArg f t).trans agree.symm)

theorem mod_four_mid {v w : ℤ} (h : v % 4 = w % 4) :
    2*((v+w)/2) = v+w ∧ ((v+w)/2)%2 = v%2 := by omega

theorem shorter {minimum mid diff : ℝ} (pos : 0 < diff)
    (parallelogram : 4*mid+diff=4*minimum) : mid < minimum := by
  linarith

theorem packing {A : Type*} [Fintype A] {r k : ℕ}
    (mark : A → (Fin r → Fin 4) × (Fin k → Fin 2))
    (m : ℝ)
    (hyp : ∀ a b, mark a = mark b → a ≠ b →
      ∃ mid diff : ℝ, m ≤ mid ∧ 0 < diff ∧ 4*mid+diff=4*m) :
    Fintype.card A ≤ 4^r*2^k := by
  have hi : Function.Injective mark := by
    intro a b eq
    by_contra ne
    obtain ⟨mid,diff,h₁,h₂,h₃⟩ := hyp a b eq ne
    exact (shorter h₂ h₃).not_ge h₁
  simpa using Fintype.card_le_of_injective mark hi

theorem nonemptyCoefficient {A k : Type*} [Fintype A] [Field k]
    (f : A → k) (h : ∑ x, f x ≠ 0) : ∃ x, f x ≠ 0 := by
  by_contra! hx
  exact h (by simp [hx])

theorem orbitBudget {G A S : Type*} [Fintype G] [Fintype A] [Fintype S]
    {m : ℕ} (orbit : G → S) (code : S → A × Fin m)
    (free : Function.Injective orbit) (hc : Function.Injective code) :
    Fintype.card G ≤ Fintype.card A * m := by
  simpa using Fintype.card_le_of_injective (code ∘ orbit) (hc.comp free)

theorem indexBudget (J U I R P D : ℕ)
    (orbit : D ≤ R*P) (subgroup : J*U ≤ I*D) : J*U ≤ R*I*P := by
  calc
    J*U ≤ I*D := subgroup
    _ ≤ I*(R*P) := Nat.mul_le_mul_left _ orbit
    _ = R*I*P := by ring

theorem transferStep (j j' v v' c B e : ℤ)
    (h : j-j'=B*c) (relation : B*(v-v')=(j-j')*e) (hB : B ≠ 0) :
    v-v'=c*e := by
  apply mul_left_cancel₀ hB
  rw [relation, h]
  ring

theorem onLine {T : Type*} [Fintype T] {B U : ℕ}
    (index : T → ℤ)
    (res : T → Fin B) (top : T → Fin (2*U+1))
    (unique : ∀ i j, res i = res j → index i = index j → i = j)
    (step : ℤ) (nz : step ≠ 0)
    (h : ∀ i j, res i = res j →
     ((top i).val:ℤ)-(top j).val = (index i-index j)*step) :
    Fintype.card T ≤ B*(2*U+1) := by
  have inj : Function.Injective (fun x => (res x,top x)) := by
    intro i j e
    have a := h i j (congrArg Prod.fst e)
    have b : top i = top j := congrArg Prod.snd e
    rw [b,sub_self] at a
    exact unique i j (congrArg Prod.fst e) (sub_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_right nz))
  simpa using Fintype.card_le_of_injective _ inj

theorem unpaired (b k : ℤ) (hb : 2 ≤ b) (hk : k < b*(2*b+1)) :
    k+b*(2*(-b)-1) < 0 ∧ (-b)*(-b-1) ≤ 8*b^2 ∧ b^2 ≤ b*(2*b+1) := by
  have h := sq_nonneg (b-1)
  constructor
  · linarith
  · constructor <;> linarith

#print axioms odd_orientation
#print axioms mod_four_mid
#print axioms shorter
#print axioms packing
#print axioms nonemptyCoefficient
#print axioms orbitBudget
#print axioms indexBudget
#print axioms transferStep
#print axioms onLine
#print axioms unpaired
end ECIdentity.PrimitiveShells
