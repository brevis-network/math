import QuantPT.PublicStatement

/-! # Public all-input problem with the exponent fixed numerically

The imported specification is a byte-for-byte copy of BinaryPT.PublicStatement.
Only the quantifier over the exponent has changed.
-/

open Turing
namespace SingleDLP

def PolynomialTime : Prop :=
  ∃ (a s : ℕ) (M : TM0.Machine (Fin (a+3)) (Fin (s+1))),
    ∀ w : List Bool, ∃ j ≤ (w.length+2)^(2^(2^1139)), ∃ (q : Fin (s+1)) (out : List Bool),
      (fun z : Option (TM0.Cfg (Fin (a+3)) (Fin (s+1))) =>
        z.bind (TM0.step M))^[j] (some ⟨0,BinaryDLP.tape w⟩) =
          some ⟨q,BinaryDLP.tape out⟩ ∧
      TM0.step M ⟨q,BinaryDLP.tape out⟩ = none ∧ BinaryDLP.Correct w out

end SingleDLP
