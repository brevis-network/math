import BinaryPT.SemanticsTransfer

/-!
# Compiling tree programs into finite-control stack machines

Compilation preserves all stack suffixes. Bounds concern the number of
local machine transitions. The compiled machine is fixed for all inputs
and all certificates, including those with distinct resource caps.
-/

namespace BinaryPT.StackVM

/-- An ordinary polynomial upper bound in the common trace cap. -/
def PolyBound (f : ℕ → ℕ) : Prop := ∃ d : ℕ, ∀ n, f n ≤ (n + 2)^d

namespace PolyBound

variable {f g : ℕ → ℕ}

theorem cap (d : ℕ) : PolyBound (fun n => (n+2)^d) := ⟨d, fun _ => le_rfl⟩

theorem const (k : ℕ) : PolyBound (fun _ => k) :=
  ⟨k.size, fun n => (Nat.lt_size_self k).le.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem id : PolyBound (fun n => n) :=
  ⟨1, fun n => by rw [pow_one]; exact Nat.le_add_right _ 2⟩

theorem add (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun n => f n + g n) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b + 1, fun n => ?_⟩
  have h₁ := (ha n).trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left a b))
  have h₂ := (hb n).trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_right a b))
  rw [Nat.pow_succ]
  exact (Nat.add_le_add h₁ h₂).trans
    ((Nat.mul_two _).symm.le.trans (Nat.mul_le_mul_left _ (by omega)))

theorem mul (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun n => f n * g n) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, fun n => ?_⟩
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (ha n) (hb n)

theorem pow (hf : PolyBound f) (k : ℕ) : PolyBound (fun n => f n ^ k) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a * k, fun n => ?_⟩
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (ha n) _

theorem move : PolyBound (fun n => 6 * n + 3) := ((const 6).mul id).add (const 3)

end PolyBound

/-- The machine works on a complete tree at the head of the main stack.
No timing information is given to it. -/
def Compiled (p : Prog) : Prop :=
  ∃ m : Machine, ∃ d : ℕ, ∀ {B : ℕ} {x y : Tree}, Run B p x y → ∀ s a : Word,
    m.Runs (io (x.bits ++ s) a) (io (y.bits ++ s) a) ((B + 2)^d)

def truth (v : View) : Bool := v.main.1 == some true

theorem truth_one (s a : Word) : truth (observe (io ((Tree.num 1).bits ++ s) a)) = true :=
  rfl

theorem truth_zero (s a : Word) : truth (observe (io ((Tree.num 0).bits ++ s) a)) = false :=
  rfl

/-- Preserve the original argument during a guard computation. -/
def test (c : Machine) : Machine := duplicate.seq c

def reset : Machine := discard.seq restore

theorem reset_runs (x y : Tree) (s a : Word) :
    reset.Runs (io (y.bits ++ s) (x.bits ++ a)) (io (x.bits ++ s) a)
      (moveCost y + moveCost x) :=
  (discard_runs y s (x.bits ++ a)).seq (restore_runs x s a)

namespace Compiled

variable {a b c : Prog}

theorem build {m : Machine} {f : ℕ → ℕ} (hf : PolyBound f)
    (hr : ∀ {B : ℕ} {x y : Tree}, Run B a x y → ∀ s u : Word,
      m.Runs (io (x.bits ++ s) u) (io (y.bits ++ s) u) (f B)) : Compiled a := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨m, d, fun h s u => (hr h s u).mono (hd _)⟩

theorem prim {p : Prim} (h : Implements p) : Compiled (.prim p) := by
  obtain ⟨m, d, hm⟩ := h
  refine build (m := m) (((PolyBound.id.add .id).add (.const 2)).pow d) ?_
  intro B x y h s u
  cases h with
  | prim _ hx hy =>
    exact (hm x s u).mono (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.add_le_add hx hy) 2) _)

theorem seq (ha : Compiled a) (hb : Compiled b) : Compiled (.seq a b) := by
  obtain ⟨ma, da, ha⟩ := ha
  obtain ⟨mb, db, hb⟩ := hb
  refine build (m := ma.seq mb) ((PolyBound.cap da).add (.cap db)) ?_
  intro B x y h s u
  cases h with
  | seq h₁ h₂ => exact (ha h₁ s u).seq (hb h₂ s u)

/-- The second component is computed first. Restoring the input above it
allows the first component to be computed in its final stack position. -/
theorem pair (ha : Compiled a) (hb : Compiled b) : Compiled (.pair a b) := by
  obtain ⟨ma, da, ha⟩ := ha
  obtain ⟨mb, db, hb⟩ := hb
  refine build (m := duplicate.seq (mb.seq (restore.seq (ma.seq pairTag))))
    (PolyBound.move.add ((PolyBound.cap db).add
      (PolyBound.move.add ((PolyBound.cap da).add (.const 1))))) ?_
  intro B x y h s u
  cases h with
  | @pair _ y z _ _ h₁ h₂ _ =>
    have hx := h₁.inputWidth
    have hr := (duplicate_runs x s u).seq ((hb h₂ s (x.bits ++ u)).seq
      ((restore_runs x (z.bits ++ s) u).seq
        ((ha h₁ (z.bits ++ s) u).seq (pairTag_runs y z s u))))
    exact hr.mono (by unfold moveCost; omega)

theorem branch (hc : Compiled c) (ha : Compiled a) (hb : Compiled b) :
    Compiled (.branch c a b) := by
  obtain ⟨mc, dc, hc⟩ := hc
  obtain ⟨ma, da, ha⟩ := ha
  obtain ⟨mb, db, hb⟩ := hb
  refine build (m := (test mc).seq (Machine.branch truth (reset.seq ma) (reset.seq mb)))
    ((PolyBound.move.add (.cap dc)).add
      (((PolyBound.move.add .move).add ((PolyBound.cap da).add (.cap db))).add (.const 1))) ?_
  intro B x y h s u
  cases h with
  | yes h₁ h₂ =>
    have hx := h₁.inputWidth
    have hg := h₁.out
    have hr := ((duplicate_runs x s u).seq (hc h₁ s (x.bits ++ u))).seq
      (Machine.Runs.yes (b := reset.seq mb) (truth_one s (x.bits ++ u))
        ((reset_runs x (.num 1) s u).seq (ha h₂ s u)))
    exact hr.mono (by unfold moveCost; omega)
  | no h₁ h₂ =>
    have hx := h₁.inputWidth
    have hg := h₁.out
    have hr := ((duplicate_runs x s u).seq (hc h₁ s (x.bits ++ u))).seq
      (Machine.Runs.no (a := reset.seq ma) (truth_zero s (x.bits ++ u))
        ((reset_runs x (.num 0) s u).seq (hb h₂ s u)))
    exact hr.mono (by unfold moveCost; omega)

end Compiled
end BinaryPT.StackVM
