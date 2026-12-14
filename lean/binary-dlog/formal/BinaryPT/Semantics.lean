import BinaryPT.Syntax

/-!
# Deterministic execution and bit charges

Execution is a total function of the syntax and input. A trace supplies
bounds and certifies the shapes of guards. It plays no part in choosing a
branch, the loop length, or the next state.

The machine charges a fourth power of the combined input and output widths
for a primitive, including arithmetic. In particular a power with a large
output incurs a large charge. Control pays a linear allowance for scanning,
copying, joining and discarding trees and handling counters. These are
charges of this machine model. The arithmetic tariff itself is a definition.
-/

namespace BinaryPT

structure Result where
  out : Tree
  cost : ℕ
  deriving Repr

namespace Prog

/-- A primitive reads the input and writes the result. -/
def primCost (x y : Tree) : ℕ := (x.width + y.width + 2) ^ 4

/-- The charge for handling three trees, including their tags. At a pair
node the last tree contains both children. At a loop step the first tree
contains the original input, counter and old state, the second is the
loop limit and the last is the new state. -/
def controlCost (x y z : Tree) : ℕ := 16 * (x.width + y.width + z.width + 1)

/-- The body is called once per step. The previous output and accumulated
charge are carried forward together. No prefix of the loop is rerun. -/
def iterate (body : Tree → Result) (x limit : Tree) : ℕ → ℕ → Result → Result
  | 0, _, r => r
  | k + 1, j, r =>
    let u := Tree.pair x (.pair (.num j) r.out)
    let v := body u
    iterate body x limit k (j+1)
      ⟨v.out, r.cost + v.cost + controlCost u limit v.out⟩

/-- Guards on certified runs are binary booleans for branches and binary
naturals for loops. On other inputs, a non-numeric guard has value zero. -/
def eval : Prog → Tree → Result
  | .prim p, x =>
    let y := p.act x
    ⟨y, primCost x y⟩
  | .pair a b, x =>
    let u := eval a x
    let v := eval b x
    let y := Tree.pair u.out v.out
    ⟨y, u.cost + v.cost + controlCost x u.out y⟩
  | .seq a b, x =>
    let u := eval a x
    let v := eval b u.out
    ⟨v.out, u.cost + v.cost + controlCost x u.out v.out⟩
  | .branch c a b, x =>
    let u := eval c x
    let v := if u.out.val = 1 then eval a x else eval b x
    ⟨v.out, u.cost + v.cost + controlCost x u.out v.out⟩
  | .loop c a b, x =>
    let u := eval c x
    let v := eval a x
    iterate (eval b) x u.out u.out.val 0
      ⟨v.out, u.cost + v.cost + controlCost x u.out v.out⟩

/-- An exponent obtained entirely from the finite program. -/
def degree : Prog → ℕ
  | .prim _ => 8
  | .pair a b | .seq a b => max a.degree b.degree + 2
  | .branch c a b | .loop c a b => max c.degree (max a.degree b.degree) + 2

theorem degree_ge (p : Prog) : 8 ≤ p.degree := by
  induction p <;> simp only [degree] <;> omega

private theorem primCost_le {B : ℕ} {x y : Tree} (hx : x.width ≤ B) (hy : y.width ≤ B) :
    primCost x y ≤ (B + 2) ^ 8 := by
  have h : x.width + y.width + 2 ≤ (B + 2) ^ 2 := calc
    _ ≤ 2 * (B + 2) := by omega
    _ ≤ (B + 2) * (B + 2) := Nat.mul_le_mul_right _ (by omega)
    _ = (B + 2) ^ 2 := (sq _).symm
  exact (Nat.pow_le_pow_left h 4).trans_eq (Nat.pow_mul _ 2 4).symm

private theorem controlCost_le {B d : ℕ} {x y z : Tree}
    (hx : x.width ≤ B) (hy : y.width ≤ B) (hz : z.width ≤ B) (hd : 8 ≤ d) :
    controlCost x y z ≤ (B + 2) ^ d := calc
  _ ≤ 2 ^ 7 * (B + 2) := by unfold controlCost; omega
  _ ≤ (B + 2) ^ 7 * (B + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  _ = (B + 2) ^ 8 := (Nat.pow_succ _ _).symm
  _ ≤ _ := Nat.pow_le_pow_right (by omega) hd

private theorem combine_le {B d : ℕ} {x y z : Tree} {p q : Prog} {u v : ℕ}
    (hx : x.width ≤ B) (hy : y.width ≤ B) (hz : z.width ≤ B)
    (hu : u ≤ (B + 2) ^ p.degree) (hv : v ≤ (B + 2) ^ q.degree)
    (hp : p.degree ≤ d) (hq : q.degree ≤ d) :
    u + v + controlCost x y z ≤ (B + 2) ^ d * 3 := by
  have hu' := hu.trans (Nat.pow_le_pow_right (by omega) hp)
  have hv' := hv.trans (Nat.pow_le_pow_right (by omega) hq)
  have hc := controlCost_le hx hy hz (p.degree_ge.trans hp)
  omega

private theorem budget_le (B d : ℕ) :
    (B + 2) ^ d * 3 + (B + 2) ^ d * (2 * B) ≤ (B + 2) ^ (d + 2) := by
  rw [← Nat.mul_add, Nat.pow_add, sq]
  apply Nat.mul_le_mul_left
  exact (show 3 + 2 * B ≤ 2 * (B + 2) by omega).trans
    (Nat.mul_le_mul_right _ (by omega))

private theorem base_le (B d : ℕ) : (B + 2) ^ d * 3 ≤ (B + 2) ^ (d + 2) :=
  (Nat.le_add_right _ _).trans (budget_le B d)

private theorem iterate_spec {B d n : ℕ} {x : Tree} {body : Prog} {st : ℕ → Tree}
    (hd : body.degree ≤ d) (hn : (Tree.num n).width ≤ B)
    (hi : ∀ j < n, (Tree.pair x (.pair (.num j) (st j))).width ≤ B)
    (ho : ∀ j < n, (st (j+1)).width ≤ B)
    (hb : ∀ j < n, let t := body.eval (.pair x (.pair (.num j) (st j)))
      t.out = st (j+1) ∧ t.cost ≤ (B + 2) ^ body.degree)
    (k j : ℕ) (hjk : j + k = n) (r : Result) (hr : r.out = st j) :
    let t := iterate body.eval x (.num n) k j r
    t.out = st n ∧ t.cost ≤ r.cost + (B + 2) ^ d * (2 * k) := by
  induction k generalizing j r with
  | zero =>
    simp only [Nat.add_zero] at hjk
    subst j
    simp [iterate, hr]
  | succ k ih =>
    have hj : j < n := by omega
    let u := Tree.pair x (.pair (.num j) r.out)
    let v := body.eval u
    have hvo : v.out = st (j+1) := by simpa only [v, u, hr] using (hb j hj).1
    have hvc : v.cost ≤ (B + 2) ^ d := by
      simpa only [v, u, hr] using
        ((hb j hj).2.trans (Nat.pow_le_pow_right (by omega) hd))
    have hu : u.width ≤ B := by simpa only [u, hr] using hi j hj
    have hv : v.out.width ≤ B := by rw [hvo]; exact ho j hj
    have hc := controlCost_le hu hn hv (body.degree_ge.trans hd)
    let r' : Result := ⟨v.out, r.cost + v.cost + controlCost u (.num n) v.out⟩
    have hnext := ih (j+1) (by omega) r' hvo
    refine ⟨hnext.1, hnext.2.trans ?_⟩
    change r.cost + v.cost + controlCost u (.num n) v.out + _ ≤ _
    rw [Nat.mul_succ 2 k, Nat.mul_add]
    omega

end Prog

namespace Run
open Prog

variable {B B' : ℕ} {p : Prog} {x y y' : Tree}

theorem inputWidth (h : Run B p x y) : x.width ≤ B := by
  induction h with
  | prim _ hx _ => exact hx
  | pair _ _ _ ih _ | seq _ _ ih _ | yes _ _ ih _ | no _ _ ih _ => exact ih
  | loop _ _ _ _ _ ih _ _ => exact ih

/-- The operational value and charge are certified together by induction
on the trace, including all nested body runs. -/
theorem eval_spec (h : Run B p x y) :
    (p.eval x).out = y ∧ (p.eval x).cost ≤ (B + 2) ^ p.degree := by
  induction h with
  | prim _ hx hy => exact ⟨rfl, primCost_le hx hy⟩
  | @pair x y z a b ha _ hy ia ib =>
    let d := max a.degree b.degree
    have hc := combine_le ha.inputWidth ha.out hy ia.2 ib.2 (d := d)
      (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    simp only [eval, degree, ia.1, ib.1, true_and]
    exact hc.trans (base_le B d)
  | @seq x y z a b ha hb ia ib =>
    let d := max a.degree b.degree
    have hc := combine_le ha.inputWidth ha.out hb.out ia.2 ib.2 (d := d)
      (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    simp only [eval, degree, ia.1, ib.1, true_and]
    exact hc.trans (base_le B d)
  | @yes x y c a b hc ha ic ia =>
    let d := max c.degree (max a.degree b.degree)
    have hfee := combine_le hc.inputWidth hc.out ha.out ic.2 ia.2 (d := d)
      (by unfold d; omega) (by unfold d; omega)
    simp only [eval, degree, ic.1, Tree.val, if_true, ia.1, true_and]
    exact hfee.trans (base_le B d)
  | @no x y c a b hc hb ic ib =>
    let d := max c.degree (max a.degree b.degree)
    have hfee := combine_le hc.inputWidth hc.out hb.out ic.2 ib.2 (d := d)
      (by unfold d; omega) (by unfold d; omega)
    simp only [eval, degree, ic.1, Tree.val, Nat.zero_ne_one, if_false, ib.1, true_and]
    exact hfee.trans (base_le B d)
  | @loop x c a b n st hc hn ha hb ic ia ib =>
    let d := max c.degree (max a.degree b.degree)
    have hfee := combine_le hc.inputWidth hc.out ha.out ic.2 ia.2 (d := d)
      (by unfold d; omega) (by unfold d; omega)
    let r : Result := ⟨st 0, (eval c x).cost + (eval a x).cost + controlCost x (.num n) (st 0)⟩
    have ht := iterate_spec (x := x) (st := st) (body := b) (d := d)
      (by unfold d; omega) hc.out (fun j hj => (hb j hj).inputWidth)
      (fun j hj => (hb j hj).out) ib n 0 (Nat.zero_add n) r rfl
    have hstep := Nat.mul_le_mul_left ((B + 2)^d) (Nat.mul_le_mul_left 2 hn)
    simp only [eval, degree, ic.1, Tree.val, ia.1]
    exact ⟨ht.1, ht.2.trans ((Nat.add_le_add hfee hstep).trans (budget_le B d))⟩

theorem eval_out (h : Run B p x y) : (p.eval x).out = y := h.eval_spec.1

theorem eval_cost (h : Run B p x y) : (p.eval x).cost ≤ (B + 2) ^ p.degree :=
  h.eval_spec.2

/-- Even distinct certificates, with different caps, force the same output. -/
theorem deterministic (h : Run B p x y) (h' : Run B' p x y') : y = y' :=
  h.eval_out.symm.trans h'.eval_out

end Run
end BinaryPT
