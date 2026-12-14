import BinaryPT.SemanticsVM

/-!
# Computing the width of a self-delimiting tree

A scan consumes one two-bit token per pending-stack update. Each token
deposits one bit above a delimiter on the auxiliary stack. The second
loop consumes these bits and increments a binary counter using the given
addition routine. Both loop guards are independent of the caller suffixes.
-/

namespace BinaryPT.StackVM

open Machine

namespace BitWidth

private def ticks : ℕ → Word → Word
  | 0, a => a
  | n + 1, a => true :: ticks n a

private theorem ticks_add (n m : ℕ) (a : Word) :
    ticks (n + m) a = ticks n (ticks m a) := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add, ticks, ih, ticks]

private def marked (s a d : Word) : Store := ⟨s, a, [], d, fun _ => []⟩

private def pending (v : View) := v.marks.1.isSome

private def token (v : View) : Action :=
  let e : Edit := match v.main with
    | (some false, some false) => .pop
    | (some false, some true) => .push true
    | _ => .keep
  { idle with main := .pop₂, aux := .push true, marks := e }

private def scan := loop pending (atom token)

private theorem scan_digits (bs s a d : Word) {u : Store} {i : ℕ}
    (h : scan.Runs (marked s (ticks (bs.length + 1) a) d) u i) :
    scan.Runs (marked (Tree.digits bs ++ s) a (true :: d)) u (2 * (bs.length + 1) + i) := by
  induction bs generalizing a with
  | nil =>
    have r := Runs.loop_go (g := pending) (s := marked (false :: false :: s) a (true :: d))
      rfl (atom_runs token _) h
    exact r.mono (by simp only [List.length_nil]; omega)
  | cons b bs ih =>
    rw [List.length_cons, ticks_add _ 1] at h
    have r := Runs.loop_go (g := pending)
      (s := marked (true :: b :: (Tree.digits bs ++ s)) a (true :: d))
      rfl (atom_runs token _) (ih (true :: a) h)
    exact r.mono (by simp only [List.length_cons]; omega)

/-- A continuation at the residual input lets the same loop process a
whole subtree while other roots remain pending. -/
private theorem scan_bits (x : Tree) (s a d : Word) {u : Store} {i : ℕ}
    (h : scan.Runs (marked s (ticks x.width a) d) u i) :
    scan.Runs (marked (x.bits ++ s) a (true :: d)) u (2 * x.width + i) := by
  induction x generalizing s a d i with
  | num n =>
    rw [Tree.width, ← Nat.size_eq_bits_len] at h ⊢
    exact scan_digits n.bits s a d h
  | pair x y hx hy =>
    rw [Tree.width, Nat.add_comm x.width y.width, ticks_add _ 1, ticks_add] at h
    have ry := hy s (ticks x.width (true :: a)) d h
    have rx := hx (y.bits ++ s) (true :: a) (true :: d) ry
    have r := Runs.loop_go (g := pending)
      (s := marked (false :: true :: (x.bits ++ (y.bits ++ s))) a (true :: d))
      rfl (atom_runs token _) rx
    simp only [Tree.width, Tree.bits, List.cons_append, List.append_assoc]
    exact r.mono (by omega)

private def start : Machine :=
  atom fun _ => { idle with aux := .push false, marks := .push true }

private theorem read_runs (x : Tree) (s a : Word) :
    (start.seq scan).Runs (io (x.bits ++ s) a)
      (io s (ticks x.width (false :: a))) (1 + (2 * x.width + 1)) := by
  have hstop : scan.Runs (marked s (ticks x.width (false :: a)) [])
      (io s (ticks x.width (false :: a))) 1 :=
    loop_stop (g := pending) rfl _
  have hstart : start.Runs (io (x.bits ++ s) a)
      (marked (x.bits ++ s) (false :: a) [true]) 1 :=
    atom_runs (fun _ => { idle with aux := .push false, marks := .push true }) _
  exact hstart.seq (scan_bits x s _ [] hstop)

private def putZero := atom fun _ => { idle with main := .push₂ false false }

private def dropDelimiter := atom fun _ => { idle with aux := .pop }

private def prefixOne : Machine :=
  let endOne := atom fun _ => { idle with main := .push₂ false false, aux := .pop }
  let digit := atom fun _ => { idle with main := .push₂ true true }
  let tag := atom fun _ => { idle with main := .push₂ false true }
  (endOne.seq digit).seq tag

private theorem prefixOne_runs (j : ℕ) (s a : Word) :
    prefixOne.Runs (io ((Tree.num j).bits ++ s) (true :: a))
      (io ((Tree.pair (.num 1) (.num j)).bits ++ s) a) 3 := by
  have h₁ := atom_runs (fun _ => { idle with main := .push₂ false false, aux := .pop })
    (io ((Tree.num j).bits ++ s) (true :: a))
  have h₂ := h₁.seq (atom_runs (fun _ => { idle with main := .push₂ true true }) _)
  exact h₂.seq (atom_runs (fun _ => { idle with main := .push₂ false true }) _)

private def more (v : View) : Bool := v.aux.1 == some true

private def count (m : Machine) := loop more (prefixOne.seq m)

/-- The remaining unary count plus the current binary counter is constant. -/
private theorem count_runs (m : Machine) (n D : ℕ)
    (hm : ∀ j < n, ∀ s a : Word,
      m.Runs (io ((Tree.pair (.num 1) (.num j)).bits ++ s) a)
        (io ((Tree.num (j+1)).bits ++ s) a) D)
    (s a : Word) (j k : ℕ) (hk : j + k = n) :
    (count m).Runs (io ((Tree.num j).bits ++ s) (ticks k (false :: a)))
      (io ((Tree.num n).bits ++ s) (false :: a)) (k * (D + 4) + 1) := by
  induction k generalizing j with
  | zero =>
    rw [Nat.add_zero] at hk
    rw [Nat.zero_mul, hk]
    exact loop_stop (g := more) rfl _
  | succ k ih =>
    let tail := ticks k (false :: a)
    have inc := (prefixOne_runs j s tail).seq (hm j (by omega) s tail)
    have r := Runs.loop_go (g := more) rfl inc (ih (j+1) (by omega))
    rw [Nat.succ_mul]
    exact r.mono (by omega)

private def compute (m : Machine) :=
  (((start.seq scan).seq putZero).seq (count m)).seq dropDelimiter

private theorem compute_runs (m : Machine) (d : ℕ)
    (hm : ∀ (x : Tree) (s a : Word),
      m.Runs (io (x.bits ++ s) a) (io (((Prim.op .add).act x).bits ++ s) a)
        ((x.width + ((Prim.op .add).act x).width + 2)^d))
    (x : Tree) (s a : Word) :
    (compute m).Runs (io (x.bits ++ s) a) (io ((Tree.num x.width).bits ++ s) a)
      (1 + (2 * x.width + 1) + 1 + (x.width * ((2 * x.width + 7)^d + 4) + 1) + 1) := by
  let D := (2 * x.width + 7)^d
  have inc (j : ℕ) (hj : j < x.width) (s a : Word) :
      m.Runs (io ((Tree.pair (.num 1) (.num j)).bits ++ s) a)
        (io ((Tree.num (j+1)).bits ++ s) a) D := by
    have h := hm (.pair (.num 1) (.num j)) s a
    simp only [Prim.act, Tree.left, Tree.right, Tree.val, Op.act, Nat.add_comm 1 j,
      Tree.width, Nat.size_one] at h
    apply h.mono
    apply Nat.pow_le_pow_left
    have hj₁ : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
    have hj₂ : (j+1).size ≤ j+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have init : putZero.Runs (io s (ticks x.width (false :: a)))
      (io ((Tree.num 0).bits ++ s) (ticks x.width (false :: a))) 1 :=
    atom_runs (fun _ => { idle with main := .push₂ false false }) _
  have counter := count_runs m x.width D inc s a 0 x.width (Nat.zero_add _)
  have finish : dropDelimiter.Runs (io ((Tree.num x.width).bits ++ s) (false :: a))
      (io ((Tree.num x.width).bits ++ s) a) 1 :=
    atom_runs (fun _ => { idle with aux := .pop }) _
  exact (((read_runs x s a).seq init).seq counter).seq finish

private theorem cost {n B : ℕ} (h : n + 3 ≤ B) (d : ℕ) :
    1 + (2 * n + 1) + 1 + (n * ((2 * n + 7)^d + 4) + 1) + 1 ≤ B^(2*d+3) := by
  have hbase : 2 * n + 7 ≤ B^2 := by
    rw [pow_two]
    exact (show 2 * n + 7 ≤ 3 * B by omega).trans (Nat.mul_le_mul_right _ (by omega))
  let D := (2 * n + 7)^d
  have hD : D ≤ B^(2*d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hbase _
  have hpos : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hinc : D + 6 ≤ B^(2*d) * B^2 :=
    (show D + 6 ≤ D * 7 by omega).trans (Nat.mul_le_mul hD (by omega))
  calc
    _ ≤ (n + 1) * (D + 6) := by
      rw [Nat.succ_mul n (D + 6)]
      simp only [D, Nat.mul_add]
      omega
    _ ≤ B * (B^(2*d) * B^2) := Nat.mul_le_mul (by omega) hinc
    _ = B^(2*d+3) := by rw [← pow_add, ← pow_succ']

end BitWidth

/-- Binary addition suffices to compute tree width. An addition exponent
of `d` yields a width exponent of `2*d + 3`, uniformly over all suffixes. -/
theorem width_of_add (ha : Implements (.op .add)) : Implements .width := by
  obtain ⟨m, d, hm⟩ := ha
  refine ⟨BitWidth.compute m, 2*d + 3, fun x s a => ?_⟩
  apply (BitWidth.compute_runs m d hm x s a).mono
  apply BitWidth.cost
  simp only [Prim.act, Tree.width]
  omega

end BinaryPT.StackVM
