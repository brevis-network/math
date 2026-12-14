import BinaryPT.Task
import BinaryPT.SemanticsP

/-!
# Machine-level consequences of the uniform computation certificate

The program and its exponent are chosen before the field degree,
modulus, base and target. The input consists of precisely these four
values. On arbitrary lists the budget uses their total bit length.
On valid lists it is a polynomial in the degree alone.
-/

namespace BinaryPT

open BinaryCircle.BinaryInput (WellFormed check)
open BinaryTwo.Synthetic (poly)
open BinaryHermite (Report)

/-- The computation goal shared by all implementation choices. -/
def Uniform : Prop := P Request.word Request.answer

def inputLength (n : ℕ) (cs xs ys : Bits) : ℕ :=
  n.size + cs.length + xs.length + ys.length

theorem input_bound (n : ℕ) (cs xs ys : Bits) :
    (input n cs xs ys).width + 2 ≤ (inputLength n cs xs ys + 2)^4 := by
  have hh := (input_width n cs xs ys).2
  rw [show (4:ℕ) = 1+3 by decide,pow_add,pow_one]
  have hl : (2:ℕ)^3 ≤ (inputLength n cs xs ys + 2)^3 :=
    Nat.pow_le_pow_left (by omega) _
  apply le_trans _ (Nat.mul_le_mul_left _ hl)
  unfold inputLength
  omega

theorem valid_bound {n : ℕ} {cs xs ys : Bits} (h : WellFormed n cs xs ys) :
    (input n cs xs ys).width + 2 ≤ (n+2)^5 := by
  have hh := (input_width_valid h.length h.xlength h.ylength).2
  rw [show (5:ℕ) = 1+4 by decide,pow_add,pow_one]
  have hl : (2:ℕ)^4 ≤ (n+2)^4 := Nat.pow_le_pow_left (by omega) _
  apply le_trans _ (Nat.mul_le_mul_left _ hl)
  omega

namespace Uniform

theorem machine (h : Uniform) :
    ∃ p : Prog, ∃ k : ℕ, ∀ (n : ℕ) (cs xs ys : Bits),
      let result := p.eval (input n cs xs ys)
      result.out = output (BinarySecant.run n cs xs ys) ∧
      result.cost ≤ (inputLength n cs xs ys + 2)^k ∧
      (result.out = Tree.num 0 ↔ ¬WellFormed n cs xs ys) := by
  obtain ⟨p,k,hp⟩ := P.machine h
  refine ⟨p,4*k,?_⟩
  intro n cs xs ys
  obtain ⟨he,hc⟩ := hp ⟨n,cs,xs,ys⟩
  change (p.eval (input n cs xs ys)).out = output (BinarySecant.run n cs xs ys) at he
  refine ⟨he,hc.trans ?_,?_⟩
  · rw [pow_mul]
    exact Nat.pow_le_pow_left (input_bound _ _ _ _) _
  · rw [he,← output_none,output_injective.eq_iff,← BinaryCM.run_domain]
    cases BinarySecant.run n cs xs ys <;> simp

theorem logarithm (h : Uniform) :
    ∃ p : Prog, ∃ k : ℕ, ∀ (n : ℕ) (cs xs ys : Bits),
      WellFormed n cs xs ys →
      let g := AdjoinRoot.mk (poly cs) (poly xs)
      let t := AdjoinRoot.mk (poly cs) (poly ys)
      let result := p.eval (input n cs xs ys)
      result.cost ≤ (n+2)^k ∧
      ∃ r : Report, result.out = output (some r) ∧
        check n cs xs ys r = true ∧ r.period = orderOf g ∧
        (match r.answer with
         | some j => g^j = t ∧ ∀ l : ℕ, g^l = t → j ≤ l
         | none => (¬∃ j : ℕ, g^j = t) ∧ g^r.period=1 ∧ t^r.period ≠ 1) := by
  obtain ⟨p,k,hp⟩ := P.machine h
  refine ⟨p,5*k,?_⟩
  intro n cs xs ys hw
  obtain ⟨he,hc⟩ := hp ⟨n,cs,xs,ys⟩
  obtain ⟨r,hr,hs⟩ := BinaryCM.discrete_logarithm hw.length hw.monic hw.degree hw.irreducible
    hw.xlength hw.xnonzero hw.ylength hw.ynonzero
  refine ⟨hc.trans ?_,r,he.trans (congrArg output hr),hs⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (valid_bound hw) _

end Uniform
end BinaryPT
