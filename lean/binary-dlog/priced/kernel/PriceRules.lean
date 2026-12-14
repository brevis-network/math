import QuantPT.Bound

/-! # Bounds for the two coordinates of a program certificate

The program coordinate is a depth. The other coordinate r certifies
that the trace exponent is at most 2^r. The output grade of a product
of two numerical exponents is the sum of their grades.
-/

namespace BinaryPT.Price.Guard

def number (x r : ℕ) := x ≤ 2^r
def code (x : Prog) (r : ℕ) := height x ≤ r
/-- The kernel evaluates addition and truncated subtraction directly. -/
def peak (a b : ℕ) := Nat.add a (Nat.sub b a)
theorem peak_eq (a b : ℕ) : peak a b = Nat.max a b := by
  change a+(b-a) = max a b
  omega
theorem le_peak_left (a b : ℕ) : a ≤ peak a b := (peak_eq a b).symm ▸ Nat.le_max_left a b
theorem le_peak_right (a b : ℕ) : b ≤ peak a b := (peak_eq a b).symm ▸ Nat.le_max_right a b
theorem below_peak {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) : max a b ≤ peak c d :=
  (peak_eq c d).symm ▸ max_le_max ha hb

def bump (a b : ℕ) := Nat.succ (peak a b)
def total (a b : ℕ) := Nat.add a b
def fork (a b c : ℕ) := bump a (peak b c)
def arithmeticCost (a b c : ℕ) := Nat.succ (fork a b c)

theorem n_weaken (x r s : ℕ) (h : r ≤ s) (p : number x r) : number x s :=
  Nat.le_trans p (Nat.pow_le_pow_right (by decide) h)
theorem c_weaken (x : Prog) (r s : ℕ) (h : r ≤ s) (p : code x r) :
    code x s := Nat.le_trans p h

theorem maximum (x y r s : ℕ) (hx : number x r) (hy : number y s) :
    number (max x y) (peak r s) :=
  max_le (n_weaken x r _ (le_peak_left _ _) hx) (n_weaken y s _ (le_peak_right _ _) hy)

theorem add (x y r s : ℕ) (hx : number x r) (hy : number y s) :
    number (x+y) (bump r s) := by
  have h₁ : x ≤ 2^peak r s := n_weaken x r _ (le_peak_left _ _) hx
  have h₂ : y ≤ 2^peak r s := n_weaken y s _ (le_peak_right _ _) hy
  unfold number bump
  rw [pow_succ,Nat.mul_two]
  exact Nat.add_le_add h₁ h₂

theorem mul (x y r s : ℕ) (hx : number x r) (hy : number y s) :
    number (x*y) (total r s) := by
  change x*y ≤ 2^(r+s)
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

theorem size (x r : ℕ) (h : number x r) : number x.size r :=
  (Nat.size_le.mpr (show x < 2^x from Nat.lt_two_pow_self)).trans h
theorem literal (n r : ℕ) (h : n ≤ 2^r) : number n r := h
theorem prim (p : Prim) : code (.prim p) 0 := Nat.le_refl _
theorem seq (x y : Prog) (r s : ℕ) (hx : code x r) (hy : code y s) :
    code (.seq x y) (bump r s) := Nat.succ_le_succ (below_peak hx hy)
theorem pair (x y : Prog) (r s : ℕ) (hx : code x r) (hy : code y s) :
    code (.pair x y) (bump r s) := Nat.succ_le_succ (below_peak hx hy)
theorem branch (z x y : Prog) (t r s : ℕ) (hz : code z t) (hx : code x r) (hy : code y s) :
    code (.branch z x y) (fork t r s) :=
  Nat.succ_le_succ (below_peak hz (below_peak hx hy))
theorem loop (z x y : Prog) (t r s : ℕ) (hz : code z t) (hx : code x r) (hy : code y s) :
    code (.loop z x y) (fork t r s) :=
  Nat.succ_le_succ (below_peak hz (below_peak hx hy))

theorem congrRule {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]
    {x z : ∀ i,A i} (h : P X x) (he : ∀ i, x i = z i) (b u : ℕ)
    (hp : code h.1 b ∧ number h.2.1 u) :
    code (h.congr he).1 b ∧ number (h.congr he).2.1 u := by
  have hz := funext he
  subst z
  exact hp

universe w u v
theorem psigmaCases {α : Sort u} {β : α → Sort v} {motive : PSigma β → Sort w}
    (t : PSigma β) (f : (a : α) → (b : β a) → motive ⟨a,b⟩) :
    PSigma.casesOn (motive:=motive) t f = f t.1 t.2 := by cases t; rfl
theorem prodCases {α : Type u} {β : Type v} {motive : α × β → Sort w}
    (t : α × β) (f : (a : α) → (b : β) → motive (a,b)) :
    Prod.casesOn (motive:=motive) t f = f t.1 t.2 := by cases t; rfl

end BinaryPT.Price.Guard
