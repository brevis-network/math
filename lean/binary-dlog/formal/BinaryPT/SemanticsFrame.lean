import BinaryPT.SemanticsPrim

/-!
# Fixed tree programs for a loop iteration

The frame contains the permanent pair of input and limit and the
changing pair of index and state. The tests and updates reuse compiled
tree programs. The only arithmetic needed here is addition and strict
comparison. No transition looks up a previously computed state.
-/

namespace BinaryPT.StackVM.Frame

def data (x : Tree) (n j : ℕ) (s : Tree) : Tree :=
  .pair (.pair x (.num n)) (.pair (.num j) s)

def start (c a : Prog) : Prog :=
  .pair (.pair (.prim .copy) c) (.pair (.prim (.lit (.num 0))) a)

def index : Prog := .seq (.prim .right) (.prim .left)
def limit : Prog := .seq (.prim .left) (.prim .right)
def arg : Prog := .pair (.seq (.prim .left) (.prim .left)) (.prim .right)

def check : Prog := .seq (.pair index limit) (.prim (.op .lt))

def increment : Prog := .seq (.pair index (.prim (.lit (.num 1)))) (.prim (.op .add))

def update (b : Prog) : Prog :=
  .pair (.prim .left) (.pair increment (.seq arg b))

def finish : Prog := .seq (.prim .right) (.prim .right)

theorem compiled_start {c a : Prog} (hc : Compiled c) (ha : Compiled a) :
    Compiled (start c a) :=
  .pair (.pair (.prim .copy) hc) (.pair (.prim (.lit _)) ha)

theorem compiled_index : Compiled index := .seq (.prim .right) (.prim .left)

theorem compiled_check (hlt : Implements (.op .lt)) : Compiled check :=
  .seq (.pair compiled_index (.seq (.prim .left) (.prim .right))) (.prim hlt)

theorem compiled_update {b : Prog} (hb : Compiled b) (hadd : Implements (.op .add)) :
    Compiled (update b) :=
  .pair (.prim .left) (.pair
    (.seq (.pair compiled_index (.prim (.lit _))) (.prim hadd))
    (.seq (.pair (.seq (.prim .left) (.prim .left)) (.prim .right)) hb))

theorem compiled_finish : Compiled finish := .seq (.prim .right) (.prim .right)

/-- The original cap covers the two invariant fields and the state.
The index has at most as many digits as the loop limit. -/
def cap (B : ℕ) : ℕ := 8 * B + 8

theorem poly_cap : PolyBound cap :=
  ((PolyBound.const 8).mul .id).add (.const 8)

variable {B n j : ℕ} {x s t : Tree} {c a b : Prog}

theorem le_cap (B : ℕ) : B ≤ cap B := by unfold cap; omega

theorem data_width (hx : x.width ≤ B) (hn : (Tree.num n).width ≤ B)
    (hj : j ≤ n) (hs : s.width ≤ B) : (data x n j s).width ≤ cap B := by
  have hj' := Nat.size_le_size hj
  simp only [data, Tree.width, cap] at hn ⊢
  omega

private theorem left_run {C : ℕ} {y z : Tree} (h : (Tree.pair y z).width ≤ C) :
    Run C (.prim .left) (.pair y z) y := by
  refine .prim .left h ?_
  change y.width ≤ C
  rw [Tree.width] at h
  omega

private theorem right_run {C : ℕ} {y z : Tree} (h : (Tree.pair y z).width ≤ C) :
    Run C (.prim .right) (.pair y z) z := by
  refine .prim .right h ?_
  change z.width ≤ C
  rw [Tree.width] at h
  omega

theorem start_run (hc : Run B c x (.num n)) (ha : Run B a x s) :
    Run (cap B) (start c a) x (data x n 0 s) := by
  have h := data_width hc.inputWidth hc.out (Nat.zero_le n) ha.out
  have hx := hc.inputWidth.trans (le_cap B)
  exact .pair (.pair (.prim .copy hx hx) (hc.mono (le_cap B)) (left_run h).out)
    (.pair (.prim (.lit (.num 0)) hx (left_run (right_run h).out).out)
      (ha.mono (le_cap B)) (right_run h).out) h

theorem check_run (hx : x.width ≤ B) (hn : (Tree.num n).width ≤ B)
    (hj : j ≤ n) (hs : s.width ≤ B) :
    Run (cap B) check (data x n j s) (.num (decide (j < n)).toNat) := by
  have h := data_width hx hn hj hs
  have hpair : (Tree.pair (.num j) (.num n)).width ≤ cap B := by
    have := Nat.size_le_size hj
    simp only [Tree.width, cap] at hn ⊢
    omega
  have hbool : (Tree.num (decide (j < n)).toNat).width ≤ cap B := by
    cases decide (j < n) <;> simp [Tree.width, cap]
  exact .seq (.pair (.seq (right_run h) (left_run (right_run h).out))
      (.seq (left_run h) (right_run (left_run h).out)) hpair)
    (.prim (.op .lt) hpair hbool)

theorem update_run (hx : x.width ≤ B) (hn : (Tree.num n).width ≤ B)
    (hj : j < n) (hs : s.width ≤ B)
    (hb : Run B b (.pair x (.pair (.num j) s)) t) :
    Run (cap B) (update b) (data x n j s) (data x n (j+1) t) := by
  have h := data_width hx hn hj.le hs
  have h' := data_width hx hn hj hb.out
  have hi : (Tree.pair (.num j) (.num 1)).width ≤ cap B := by
    have := Nat.size_le_size hj.le
    simp only [Tree.width, cap, Nat.size_one] at hn ⊢
    omega
  have hinc : Run (cap B) increment (data x n j s) (.num (j+1)) :=
    .seq (.pair (.seq (right_run h) (left_run (right_run h).out))
        (.prim (.lit (.num 1)) h (right_run hi).out) hi)
      (.prim (.op .add) hi (left_run (right_run h').out).out)
  have harg : Run (cap B) arg (data x n j s) (.pair x (.pair (.num j) s)) :=
    .pair (.seq (left_run h) (left_run (left_run h).out)) (right_run h)
      (hb.inputWidth.trans (le_cap B))
  exact .pair (left_run h)
    (.pair hinc (.seq harg (hb.mono (le_cap B))) (right_run h').out) h'

theorem finish_run (hx : x.width ≤ B) (hn : (Tree.num n).width ≤ B)
    (hs : s.width ≤ B) : Run (cap B) finish (data x n n s) s := by
  have h := data_width hx hn (le_refl n) hs
  exact .seq (right_run h) (right_run (right_run h).out)

end BinaryPT.StackVM.Frame
