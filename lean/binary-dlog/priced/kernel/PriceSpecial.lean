import QuantPT.PriceRules

/-! # Finite cases in the typed program -/

open BinaryPT BinaryPT.Price
namespace BinaryPT.Price.Guard

theorem opCost {I : Type} {X : I → Tree} {x y : I → ℕ}
    (op : Op) (hx : Small X (fun i => (x i).size))
    (hy : Small X (fun i => (y i).size)) (hp : op = .pow → Small X y)
    (a b c : ℕ)
    (h₁ : number hx.1 a) (h₂ : number hy.1 b)
    (h₃ : ∀ h, number (hp h).1 c) :
    number (op.small_size hx hy hp).1 (arithmeticCost a b c) := by
  let t := peak a (peak b c)
  have ha : a ≤ t := le_peak_left _ _
  have hb : b ≤ t := (le_peak_left _ _).trans (le_peak_right _ _)
  have hc : c ≤ t := (le_peak_right _ _).trans (le_peak_right _ _)
  have one : number 1 t := Nat.one_le_two_pow
  have promote {z : ℕ} (hz : number z t) : number z (arithmeticCost a b c) :=
    n_weaken _ t (t+2) (Nat.le_add_right _ _) hz
  have raise {z : ℕ} (hz : number z t) : number z (t+1) :=
    n_weaken _ _ _ (Nat.le_succ _) hz
  have plus {m n u : ℕ} (hm : number m u) (hn : number n u) : number (m+n) (u+1) := by
    simpa only [bump,peak_eq,Nat.max_self] using add _ _ _ _ hm hn
  have inc {z : ℕ} (hz : number z (t+1)) : number (max z 1 + 1) (arithmeticCost a b c) :=
    plus (max_le hz (raise one)) (raise one)
  rcases hx with ⟨m,hx⟩
  rcases hy with ⟨n,hy⟩
  have p : number m t := n_weaken _ _ _ ha h₁
  have q : number n t := n_weaken _ _ _ hb h₂
  cases op with
  | add => exact inc (raise (max_le p q))
  | sub | div | mod | log2 | size => exact promote p
  | gcd => exact promote (max_le p q)
  | magA => exact promote (max_le one q)
  | magB => exact promote (max_le one p)
  | mul => exact plus (raise (max_le p q)) (raise one)
  | pow =>
    have v := n_weaken _ _ _ hc (h₃ rfl)
    simp only [Op.small_size]
    generalize hp rfl = e at v ⊢
    rcases e with ⟨k,hk⟩
    exact inc (plus p (show number k t from v))
  | _ => exact promote one

def isPow : Op → Bool
  | .pow => true
  | _ => false

theorem noPow (x : Op) (h : isPow x = false) (hx : x = .pow) : False := by
  subst x
  contradiction

abbrev j0 : Fin 4 := ⟨0,by decide⟩
abbrev j1 : Fin 4 := ⟨1,by decide⟩
abbrev j2 : Fin 4 := ⟨2,by decide⟩
abbrev j3 : Fin 4 := ⟨3,by decide⟩

theorem four (p : Fin 4 → Prop) (a : p j0) (b : p j1) (c : p j2) (d : p j3) :
    ∀ j, p j := by
  intro j
  fin_cases j
  · exact a
  · exact b
  · exact c
  · exact d

end BinaryPT.Price.Guard
