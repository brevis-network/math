import QuantPT.PriceProof

/-!
# An explicit single-tape bound

The two closed natural-number calculations use kernel reduction.
The final inequality is proved for abstract grades before applying it
to the closed program, avoiding evaluation of the exponent itself.
-/

namespace BinaryPT.Price
open Guard

set_option maxRecDepth 240000
set_option maxHeartbeats 0
set_option Elab.async false

theorem finalBound {h r d : ℕ}
    (p : code Raw.computed.1 h ∧ number Raw.computed.2.1 r)
    (ph : h = 23911) (pr : r + (200+4*23911) + 5 ≤ 2^d) :
    K ≤ 2^(2^d) := by
  subst h
  exact (to_log (r := r) (h := 23911) p.2 p.1).trans (Nat.pow_le_pow_right (by decide) pr)

theorem checked_height : Grade.BinaryPT.Raw.computed.out0 = 23911 := by decide +kernel

theorem checked_trace : Grade.BinaryPT.Raw.computed.out1 + (200+4*23911) + 5 ≤ 2^1139 := by
  decide +kernel

theorem numerical : K ≤ 2^(2^1139) :=
  finalBound Pricer.Rules.BinaryPT.Raw.computed checked_height checked_trace

end BinaryPT.Price

namespace BinaryDLP.Fixed

theorem numerical_time : Priced (2^(2^1139)) :=
  monotone explicit_time BinaryPT.Price.numerical

/-- The explicit statement uses only the public input and output convention. -/
theorem bit_bound :
    ∃ (a s : ℕ) (M : Turing.TM0.Machine (Fin (a+3)) (Fin (s+1))),
    ∀ w : List Bool, ∃ j ≤ (w.length+2)^(2^(2^1139)), ∃ (q : Fin (s+1)) (out : List Bool),
      (fun z : Option (Turing.TM0.Cfg (Fin (a+3)) (Fin (s+1))) =>
        z.bind (Turing.TM0.step M))^[j] (some ⟨0,tape w⟩) = some ⟨q,tape out⟩ ∧
      Turing.TM0.step M ⟨q,tape out⟩ = none ∧ Correct w out :=
  numerical_time

/-- Specialize the same bit bound to a legal input in degree n. -/
theorem degree_bound :
    ∃ (a s : ℕ) (M : Turing.TM0.Machine (Fin (a+3)) (Fin (s+1))),
    ∀ (n : ℕ) (cs xs ys : List Bool), Valid n cs xs ys →
      ∃ j ≤ (3*n+3)^(2^(2^1139)), ∃ (q : Fin (s+1)) (out : List Bool),
        (fun z : Option (Turing.TM0.Cfg (Fin (a+3)) (Fin (s+1))) =>
          z.bind (Turing.TM0.step M))^[j] (some ⟨0,tape (cs ++ xs ++ ys)⟩) =
            some ⟨q,tape out⟩ ∧ Turing.TM0.step M ⟨q,tape out⟩ = none ∧
          Answer (poly cs) (poly xs) (poly ys) out := by
  obtain ⟨a,s,M,all⟩ := bit_bound
  refine ⟨a,s,M,fun n cs xs ys h => ?_⟩
  have hl : (cs ++ xs ++ ys).length + 2 = 3*n+3 := by
    obtain ⟨_, hc, _, _, _, hx, _, hy, _⟩ := h
    rw [List.length_append,List.length_append,hc,hx,hy]
    ring
  obtain ⟨j,hj,q,out,hr,hs,hc⟩ := all (cs ++ xs ++ ys)
  rw [hl] at hj
  exact ⟨j,hj,q,out,hr,hs,hc.2 n cs xs ys h rfl⟩

end BinaryDLP.Fixed
