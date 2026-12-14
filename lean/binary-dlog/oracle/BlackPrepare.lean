import BlackModulus
import BlackInterpolation
import BlackComputeRows
import BlackScale
import BlackFind
import BlackBits

/-!
# A uniform reduction to coefficient words

The program itself is polymorphic in the label type. In particular it
has no field operations on labels apart from the recorded queries.
A false flag asks for the order alone, using target 1 in the reduction.
-/

namespace BlackDLP

open BinaryDLP (poly Valid)
open Polynomial

variable {K : Type}

private def makeUnit (g : K) : ℕ → Calls K K
  | 0 => pure g
  | i+1 => do
    let a ← makeUnit g i
    let b ← Calls.mul a a
    Calls.mul b g

def prepareInput (g h : K) (n : ℕ) : Calls K (Bool × List Bool) := do
  let a ← findOrbit g h n
  let z ← Calls.add g g
  let u ← makeUnit g (a.1-1)
  let c ← computeScale u g (if a.2 then h else u) a.1
  let ps ← buildRows z u g c a.1
  let f ← readBits u (ps.map Prod.fst)
  let y ← readBits u ((ps.map Prod.snd).take a.1)
  pure (a.2, f ++ baseWord a.1 ++ y)

def bound (d : ℕ) : ℕ := 3*d*d + 17*d

variable [Field K]

private theorem mod_list (g c : K) (d : ℕ) :
    (rows g c d).map Prod.fst =
    List.ofFn fun i : Fin (d+1) => (modulus g d).coeff i.val := by
  rw [rows, List.map_ofFn]
  rfl

private theorem num_list (g c : K) (d : ℕ) :
    ((rows g c d).map Prod.snd).take d =
    List.ofFn fun i : Fin d => (numerator g c d).coeff i.val := by
  rw [rows]
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.getElem_take, List.getElem_map, List.getElem_ofFn]

variable [CharP K 2] [DecidableEq K]

omit [CharP K 2] [DecidableEq K] in
private theorem has_bit (ι : ZMod 2 →+* K) (g : K) {v : List Bool}
    (h : ((poly v).map ι).eval g ≠ 0) : true ∈ v := by
  apply PublicAudit.polyNe.mp
  intro hv
  exact h (by rw [hv, Polynomial.map_zero, eval_zero])

omit [CharP K 2] in
private theorem makeUnit_aux (g : K) (i : ℕ) :
    (makeUnit g i).value * g = orb g (i+1) ∧ (makeUnit g i).cost = 2*i := by
  induction i with
  | zero => simp [makeUnit, orb, pow_two]
  | succ i ih =>
    simp only [makeUnit, Calls.value_bind, Calls.value_mul, Calls.cost_bind,
      Calls.cost_mul, ih.2]
    refine ⟨?_, by omega⟩
    have he : orb g (i+1+1) = (orb g (i+1))^2 := by
      rw [orb, orb, pow_succ (2 : ℕ) (i+1), pow_mul]
    rw [he, ← ih.1, pow_two]
    ac_rfl

omit [CharP K 2] in
private theorem makeUnit_spec {g : K} (hg : g ≠ 0) {d : ℕ} (o : Orbit g d) :
    (makeUnit g (d-1)).value = 1 ∧ (makeUnit g (d-1)).cost = 2*(d-1) := by
  obtain ⟨hv, hc⟩ := makeUnit_aux g (d-1)
  rw [Nat.sub_add_cancel o.pos, o.back] at hv
  exact ⟨mul_right_cancel₀ hg (hv.trans (one_mul g).symm), hc⟩

theorem prepare_spec (ι : ZMod 2 →+* K) {g h : K} (hg : g ≠ 0) (hh : h ≠ 0)
    {d n : ℕ} (o : Orbit g d) (hd : d ≤ n) :
    ∃ f y : List Bool,
      (prepareInput g h n).Runs
        (decide (orb h d = h), f ++ baseWord d ++ y) (bound d) ∧
      Valid d f (baseWord d) y ∧
      ((poly f).map ι).eval g = 0 ∧
      ((poly (baseWord d)).map ι).eval g = g ∧
      ((poly y).map ι).eval g = (if orb h d = h then h else 1) := by
  let t := if orb h d = h then h else (1 : K)
  have ht : t ≠ 0 := by unfold t; split <;> simp [hh]
  have hb : orb t d = t := by
    unfold t
    split
    · assumption
    · simp [orb]
  obtain ⟨hf, hm, deg, root⟩ := modulus_spec o
  obtain ⟨f, ef, lf, mf⟩ := readBits_runs ι _ (d+1) hf (by omega)
  obtain ⟨lx, mx⟩ := baseWord_spec ι hg o
  obtain ⟨hy, dy, ry⟩ := interpolation o hb
  obtain ⟨y, ey, ly, my⟩ := readBits_runs ι _ d hy dy
  have ym : ((poly y).map ι).eval g = t := by rw [my, ry]
  refine ⟨f, y, ?_, ?_, by rw [mf, root], mx, ym⟩
  · have oa := findOrbit_runs_of_orbit h o hd
    have hu := makeUnit_spec hg o
    have sc := computeScale_runs g t d
    have br := buildRows_tight g (scale g t d) d
    have t_eq : (if decide (orb h d = h) then h else 1) = t := by simp [t]
    simp only [prepareInput, Calls.Runs, Calls.cost_bind, Calls.value_bind, oa.1, Calls.value_add,
      Calls.cost_add, CharTwo.add_self_eq_zero, hu.1, t_eq,
      sc.1, br.1, mod_list, num_list, ef.1, ey.1, Calls.value_pure, Calls.cost_pure, true_and]
    have a := oa.2
    have b := sc.2
    have c := buildRows_cost g (scale g t d) d
    have u := hu.2
    have dp := o.pos
    have e := ef.2
    have v := ey.2
    unfold bound
    omega
  · rw [← mf, monic_map_iff] at hm
    rw [← mf, natDegree_map] at deg
    exact ⟨o.pos, lf, hm, deg, irreducible_of_map o _ mf, lx,
      has_bit ι g (by rw [mx]; exact hg), ly, has_bit ι g (by rw [ym]; exact ht)⟩

end BlackDLP
