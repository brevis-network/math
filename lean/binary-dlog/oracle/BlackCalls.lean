import BlackDefs

/-!
# Counting operations in a field given by abstract labels
-/

namespace BlackDLP

inductive Calls (K α : Type) where
  | done (v : α)
  | plus (x y : K) (next : K → Calls K α)
  | times (x y : K) (next : K → Calls K α)
  | equal (x y : K) (next : Bool → Calls K α)

namespace Calls

variable {K α β : Type}

def seq (p : Calls K α) (f : α → Calls K β) : Calls K β :=
  match p with
  | .done v => f v
  | .plus x y n => .plus x y fun a => seq (n a) f
  | .times x y n => .times x y fun a => seq (n a) f
  | .equal x y n => .equal x y fun b => seq (n b) f

instance : Monad (Calls K) where
  pure := .done
  bind := seq

def add (x y : K) : Calls K K := .plus x y .done
def mul (x y : K) : Calls K K := .times x y .done
def test (x y : K) : Calls K Bool := .equal x y .done

variable [Field K] [DecidableEq K]

def value : Calls K α → α
  | .done v => v
  | .plus x y f => value (f (x+y))
  | .times x y f => value (f (x*y))
  | .equal x y f => value (f (decide (x=y)))

def cost : Calls K α → ℕ
  | .done _ => 0
  | .plus x y f => cost (f (x+y)) + 1
  | .times x y f => cost (f (x*y)) + 1
  | .equal x y f => cost (f (decide (x=y))) + 1

def Runs (p : Calls K α) (x : α) (n : ℕ) : Prop := p.value = x ∧ p.cost ≤ n

@[simp] theorem value_pure (x : α) : value (pure x : Calls K α) = x := rfl
@[simp] theorem cost_pure (x : α) : cost (pure x : Calls K α) = 0 := rfl
@[simp] theorem value_add (x y : K) : (add x y).value = x+y := rfl
@[simp] theorem cost_add (x y : K) : (add x y).cost = 1 := rfl
@[simp] theorem value_mul (x y : K) : (mul x y).value = x*y := rfl
@[simp] theorem cost_mul (x y : K) : (mul x y).cost = 1 := rfl
@[simp] theorem value_test (x y : K) : (test x y).value = decide (x=y) := rfl
@[simp] theorem cost_test (x y : K) : (test x y).cost = 1 := rfl

@[simp] theorem value_bind (p : Calls K α) (f : α → Calls K β) :
    value (p >>= f) = (f p.value).value := by
  change value (seq p f) = _
  induction p <;> simp_all only [seq, value]

@[simp] theorem cost_bind (p : Calls K α) (f : α → Calls K β) :
    cost (p >>= f) = p.cost + (f p.value).cost := by
  change cost (seq p f) = _
  induction p <;> simp_all only [seq, value, cost, zero_add, add_right_comm]

theorem Runs.mono {p : Calls K α} {x : α} {n m : ℕ} (h : p.Runs x n) (le : n ≤ m) :
    p.Runs x m := ⟨h.1, h.2.trans le⟩

theorem Runs.bind {p : Calls K α} {f : α → Calls K β} {x : α} {y : β} {n m : ℕ}
    (h : p.Runs x n) (k : (f x).Runs y m) : (p >>= f).Runs y (n+m) := by
  simp only [Runs, value_bind, cost_bind, h.1]
  exact ⟨k.1, Nat.add_le_add h.2 k.2⟩

end Calls

end BlackDLP
