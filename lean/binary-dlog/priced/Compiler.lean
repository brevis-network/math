import QuantPT.Arithmetic
import QuantPT.SemanticsMachine

namespace BinaryPT.Price
open StackVM

set_option maxHeartbeats 15000000
set_option maxRecDepth 30000

def height : Prog → ℕ
  | .prim _ => 0
  | .seq a b | .pair a b => max (height a) (height b) + 1
  | .branch c a b | .loop c a b => max (height c) (max (height a) (height b)) + 1

theorem arithmeticBound (v : Prim) : (arithmetic.prim v).2.1 ≤ 2^164 := by
  cases v with
  | lit x => change 7 ≤ (2:ℕ)^164; decide
  | op a => cases a <;> decide +kernel
  | _ => decide +kernel

def union (a b : ℕ) := max a b + 1

def pair (a b : ℕ) := union 5 (union b (union 5 (union a 1)))

def branch (c a b : ℕ) := union (union 5 c) (union (union (union 5 5) (union a b)) 1)

def loop (c a b x y : ℕ) : ℕ :=
  let ds := pair (pair 21 c) (pair 21 a)
  let dg := union (pair 22 22) (3*y)
  let inc := union (pair 22 21) (3*x)
  let du := pair 21 (pair inc (union (pair 22 21) b))
  let df := 22
  let test := union 10 (7*dg)
  let reset := union 10 10
  let body := union reset (union (7*du) test)
  let cycle := union (1 + union body 1) 1
  union (union (7*ds) test) (union cycle (union reset (7*df)))

variable {a b c : Prog}

theorem seq_cost (ha : Compiled a) (hb : Compiled b) :
    (ha.seq hb).2.1 = union ha.2.1 hb.2.1 := by
  rcases ha with ⟨_,_,_⟩
  rcases hb with ⟨_,_,_⟩
  rfl

theorem pair_cost (ha : Compiled a) (hb : Compiled b) :
    (ha.pair hb).2.1 = pair ha.2.1 hb.2.1 := by
  rcases ha with ⟨_,_,_⟩
  rcases hb with ⟨_,_,_⟩
  rfl

theorem branch_cost (hc : Compiled c) (ha : Compiled a) (hb : Compiled b) :
    (hc.branch ha hb).2.1 = branch hc.2.1 ha.2.1 hb.2.1 := by
  rcases hc with ⟨_,_,_⟩
  rcases ha with ⟨_,_,_⟩
  rcases hb with ⟨_,_,_⟩
  rfl

theorem loop_cost (hc : Compiled c) (ha : Compiled a) (hb : Compiled b)
    (hx : Implements (.op .add)) (hy : Implements (.op .lt)) :
    (hc.loop ha hb hx hy).2.1 = loop hc.2.1 ha.2.1 hb.2.1 hx.2.1 hy.2.1 := by
  rcases hx with ⟨_,_,_⟩
  rcases hy with ⟨_,_,_⟩
  rcases hc with ⟨_,_,_⟩
  rcases ha with ⟨_,_,_⟩
  rcases hb with ⟨_,_,_⟩
  rfl

theorem prim_cost {v : Prim} (hv : Implements v) :
    (Compiled.prim hv).2.1 = 3*hv.2.1 := by
  rcases hv with ⟨_,_,_⟩
  rfl

theorem union_le {x y N : ℕ} (h : x ≤ N) (h' : y ≤ N) : union x y ≤ N+1 :=
  Nat.succ_le_succ (max_le h h')

theorem pair_le {x y N : ℕ} (h0 : 5 ≤ N) (h : x ≤ N) (h' : y ≤ N) :
    pair x y ≤ N+4 := by
  exact union_le (by omega) (union_le (by omega)
    (union_le (by omega) (union_le h (by omega))))

theorem branch_le {x y z N : ℕ} (h0 : 5 ≤ N) (h : x ≤ N) (h' : y ≤ N) (h'' : z ≤ N) :
    branch x y z ≤ N+4 := by
  exact union_le (union_le (by omega) (by omega)) (union_le
    (union_le (union_le h0 h0) (union_le h' h'')) (by omega))

theorem loop_le {x y z a b N : ℕ} (h0 : 32 ≤ N) (h : x ≤ N) (h' : y ≤ N) (h'' : z ≤ N)
    (ha : 3*a ≤ N) (hb : 3*b ≤ N) : loop x y z a b ≤ 16*N := by
  have ds : pair (pair 21 x) (pair 21 y) ≤ N+8 :=
    pair_le (by omega) (pair_le (by omega) (by omega) h) (pair_le (by omega) (by omega) h')
  have dg : union (pair 22 22) (3*b) ≤ N+1 := union_le (show 26 ≤ N by omega) hb
  have inc : union (pair 22 21) (3*a) ≤ N+1 := union_le (show 26 ≤ N by omega) ha
  have du : pair 21 (pair (union (pair 22 21) (3*a)) (union (pair 22 21) z)) ≤ N+9 :=
    pair_le (by omega) (by omega) (pair_le (by omega) inc (union_le (show 26 ≤ N by omega) h''))
  have test : union 10 (7 * union (pair 22 22) (3*b)) ≤ 7*(N+1)+1 :=
    union_le (by omega) (Nat.mul_le_mul_left 7 dg)
  have body := union_le (show union 10 10 ≤ 7*(N+9)+1 by change 11 ≤ _; omega)
    (union_le (Nat.mul_le_mul_left 7 du) (test.trans (by omega)))
  have cycle := Nat.add_le_add_left (union_le body (by omega : 1 ≤ 7*(N+9)+1+1)) 1
  unfold loop
  apply le_trans _ (show 7*(N+9)+7 ≤ 16*N by omega)
  exact union_le (union_le ((Nat.mul_le_mul_left 7 ds).trans (by omega)) (test.trans (by omega)))
    (union_le (union_le (cycle.trans (by omega)) (by omega)) (by change 155 ≤ _; omega))

def budget (h : ℕ) := 2^(200+4*h)

theorem big (h : ℕ) : 32 ≤ budget h ∧ 3*2^164 ≤ budget h := by
  have hi : 2^200 ≤ budget h := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨(by decide : 32 ≤ (2:ℕ)^200).trans hi,(by decide : 3*2^164 ≤ (2:ℕ)^200).trans hi⟩

theorem budget_step (h : ℕ) : budget (h+1) = 16*budget h := by
  unfold budget
  rw [show 200+4*(h+1) = 4+(200+4*h) by omega, pow_add, show (2:ℕ)^4 = 16 by decide]

theorem budget_mono {h k : ℕ} (hle : h ≤ k) : budget h ≤ budget k :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem compiler (arith : Arithmetic) (h₀ : ∀ v, (arith.prim v).2.1 ≤ 2^164) (p : Prog) :
    (Compiled.all arith p).2.1 ≤ budget (height p) := by
  induction p with
  | prim v =>
    rw [Compiled.all, prim_cost, height]
    exact (Nat.mul_le_mul_left 3 (h₀ v)).trans (big 0).2
  | pair x y hx hy =>
    rw [Compiled.all, pair_cost, height, budget_step]
    have h := (big (max (height x) (height y))).1
    exact (pair_le (by omega) (hx.trans (budget_mono (le_max_left _ _)))
        (hy.trans (budget_mono (le_max_right _ _)))).trans (by omega)
  | seq x y hx hy =>
    rw [Compiled.all, seq_cost, height, budget_step]
    have h := (big (max (height x) (height y))).1
    exact (union_le (hx.trans (budget_mono (le_max_left _ (height y))))
      (hy.trans (budget_mono (le_max_right _ _)))).trans (by omega)
  | branch c a b hc ha hb =>
    rw [Compiled.all, branch_cost, height, budget_step]
    have h := (big (max (height c) (max (height a) (height b)))).1
    refine (branch_le (N:=budget (max (height c) (max (height a) (height b)))) (by omega)
      (hc.trans (budget_mono (by omega))) (ha.trans (budget_mono (by omega)))
      (hb.trans (budget_mono (by omega)))).trans (by omega)
  | loop c a b hc ha hb =>
    rw [Compiled.all, loop_cost, height, budget_step]
    obtain ⟨h,h'⟩ := big (max (height c) (max (height a) (height b)))
    exact loop_le h (hc.trans (budget_mono (by omega))) (ha.trans (budget_mono (by omega)))
      (hb.trans (budget_mono (by omega)))
      ((Nat.mul_le_mul_left 3 (h₀ (.op .add))).trans h')
      ((Nat.mul_le_mul_left 3 (h₀ (.op .lt))).trans h')

end BinaryPT.Price
