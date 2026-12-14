import BinaryTwo.Dense

/-!
# Division-free reduction in a monic polynomial basis

A modulus of degree d can be truncated once to d+1 coefficients.
Every cancellation then uses the leading coefficient of the dividend
directly. These definitions specialize the existing dense long
division, removing all coefficient-field divisions from multiplication.
-/

namespace BinaryCircle.VectorField.Reduction

open Polynomial BinaryTwo BinaryTwo.Synthetic

variable {k : Type*} [Field k]

def step (a b : List k) (d : ℕ) (u : ℕ × k) : List k :=
  Dense.add a (List.replicate (u.1-d) 0 ++ Dense.scale (-u.2) b)

variable [DecidableEq k]

def aux : ℕ → List k → List k → ℕ → List k
  | 0, a, _, _ => a
  | n+1, a, b, d =>
    let u := Dense.top a
    if u.2 = 0 ∨ u.1 < d then a else aux n (step a b d u) b d

def rem (a cs : List k) (d : ℕ) : List k :=
  Dense.trim (aux ((Dense.top a).1+1) a (cs.take (d+1)) d)

variable {cs : List k} {d : ℕ}

theorem step_eq (hm : (poly cs).Monic) (hd : (poly cs).natDegree = d) (a : List k) :
    step a (cs.take (d+1)) d (Dense.top a) = Dense.step a cs := by
  change (poly cs).leadingCoeff = 1 at hm
  simp [step,Dense.step,Dense.trim,Dense.top_spec,hm,hd]

theorem aux_eq (hm : (poly cs).Monic) (hd : (poly cs).natDegree = d) (n : ℕ) (a : List k) :
    aux n a (cs.take (d+1)) d = Dense.remAux n a cs := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [aux,Dense.remAux]
    rw [step_eq hm hd,ih,Dense.top_spec cs]
    change (poly cs).leadingCoeff = 1 at hm
    simp [hm,hd]

theorem rem_spec (hm : (poly cs).Monic) (hd : (poly cs).natDegree = d) (a : List k) :
    poly (rem a cs d) = poly a % poly cs := by
  rw [rem,aux_eq hm hd]
  exact Dense.rem_spec _ _

end BinaryCircle.VectorField.Reduction
