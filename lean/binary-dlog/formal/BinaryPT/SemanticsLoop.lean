import BinaryPT.SemanticsFrame

/-!
# Compiling bounded loops

The compiled guard puts a boolean on the main stack and keeps the
current frame on the auxiliary stack. A successful guard restores that
frame, updates it once, and computes the next guard. A failing guard
restores the final frame and extracts its state. The control loop reads
the actual guard bit. The length of the trace is used only in the proof.
-/

namespace BinaryPT.StackVM

namespace Frame

def cost (d B : ℕ) : ℕ := (cap B + 2)^d

def move (B : ℕ) : ℕ := 6 * cap B + 3

theorem poly_cost (d : ℕ) : PolyBound (cost d) :=
  (poly_cap.add (.const 2)).pow d

theorem poly_move : PolyBound move :=
  ((PolyBound.const 6).mul poly_cap).add (.const 3)

theorem move_le {x : Tree} {B : ℕ} (hx : x.width ≤ cap B) : moveCost x ≤ move B :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ hx) _

def body (mu mg : Machine) : Machine := reset.seq (mu.seq (test mg))

def compile (ms mg mu mf : Machine) : Machine :=
  (ms.seq (test mg)).seq ((Machine.loop truth (body mu mg)).seq (reset.seq mf))

end Frame

open Frame

/-- The only additional primitive implementations used for compiling a
loop are binary addition and comparison. -/
theorem Compiled.loop {c a b : Prog} (hc : Compiled c) (ha : Compiled a) (hb : Compiled b)
    (hadd : Implements (.op .add)) (hlt : Implements (.op .lt)) :
    Compiled (.loop c a b) := by
  obtain ⟨ms, ds, hs⟩ := compiled_start hc ha
  obtain ⟨mg, dg, hg⟩ := compiled_check hlt
  obtain ⟨mu, du, hu⟩ := compiled_update hb hadd
  obtain ⟨mf, df, hf⟩ := compiled_finish
  have ptest := poly_move.add (poly_cost dg)
  have preset := poly_move.add poly_move
  have pbody := preset.add ((poly_cost du).add ptest)
  have ploop := (PolyBound.id.mul (pbody.add (.const 1))).add (.const 1)
  refine build (m := compile ms mg mu mf)
    (((poly_cost ds).add ptest).add (ploop.add (preset.add (poly_cost df)))) ?_
  intro B x y h s a'
  cases h with
  | @loop _ _ _ _ n st hcount hn hinit hbody =>
    let fr := fun j => data x n j (st j)
    let flag := fun j => Tree.num (decide (j < n)).toNat
    let states := fun j => io ((flag j).bits ++ s) ((fr j).bits ++ a')
    have hw (j : ℕ) (hj : j ≤ n) : (st j).width ≤ B := by
      cases j with
      | zero => exact hinit.out
      | succ k => exact (hbody k hj).out
    have hcheck (j : ℕ) (hj : j ≤ n) : Run (cap B) check (fr j) (flag j) :=
      check_run hcount.inputWidth hcount.out hj (hw j hj)
    have htest (j : ℕ) (hj : j ≤ n) :
        (test mg).Runs (io ((fr j).bits ++ s) a') (states j) (move B + cost dg B) := by
      have ht := hcheck j hj
      exact ((duplicate_runs (fr j) s a').mono (move_le ht.inputWidth)).seq
        (hg ht s ((fr j).bits ++ a'))
    have hreset (j : ℕ) (hj : j ≤ n) :
        reset.Runs (states j) (io ((fr j).bits ++ s) a') (move B + move B) :=
      (reset_runs (fr j) (flag j) s a').mono
        (Nat.add_le_add (move_le (hcheck j hj).out) (move_le (hcheck j hj).inputWidth))
    have hstep (j : ℕ) (hj : j < n) :
        (body mu mg).Runs (states j) (states (j+1))
          ((move B + move B) + (cost du B + (move B + cost dg B))) := by
      have hupdate := update_run hcount.inputWidth hcount.out hj (hw j hj.le) (hbody j hj)
      exact (hreset j hj.le).seq ((hu hupdate s a').seq (htest (j+1) hj))
    have hgo (j : ℕ) (hj : j < n) : truth (observe (states j)) = true := by
      simp only [states, flag, decide_eq_true hj, Bool.toNat_true]
      exact truth_one _ _
    have hend : truth (observe (states n)) = false := by
      simp only [states, flag, decide_eq_false (Nat.lt_irrefl n), Bool.toNat_false]
      exact truth_zero _ _
    have hwhile := Machine.loop_series states n hgo hstep hend
    have hwhile' := hwhile.mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1)
    have hstart := (hs (start_run hcount hinit) s a').seq (htest 0 (Nat.zero_le n))
    have hout := finish_run hcount.inputWidth hcount.out (hw n le_rfl)
    exact hstart.seq (hwhile'.seq ((hreset n le_rfl).seq (hf hout s a')))

end BinaryPT.StackVM
