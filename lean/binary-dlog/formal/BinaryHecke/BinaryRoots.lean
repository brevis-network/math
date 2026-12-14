import BinaryHecke.OrbitBasic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Trace

/-!
# Deterministic root extraction over a binary field

A list of trace coordinates and their dual vectors separates the
field elements. At each node the two gcds split the roots according
to the next bit. The trace polynomials are reduced after every square.
The positive degrees at any level add up to at most the input degree,
even when the input does not split or has repeated roots.
-/

namespace BinaryHecke.BinaryRoots

open Polynomial Orbit

variable {K : Type*} [Field K] {m : ℕ}

/-- A linear projection of x onto the supplied binary coordinates. -/
def decode (m : ℕ) (bs : List (K × K)) (x : K) : K :=
  (bs.map fun v => tr m (v.1*x) * v.2).sum

/-- A basis specifying binary coordinates and the corresponding dual
basis. The algorithm reads only the list. -/
structure Coordinates (K : Type*) [Field K] (m : ℕ) where
  pairs : List (K × K)
  length : pairs.length = m
  reconstruct : ∀ x, decode m pairs x = x

section Basis

variable [Fintype K]

/-- Any basis with its trace dual gives the required data. -/
noncomputable def ofBasis [Algebra (ZMod 2) K] (b : Module.Basis (Fin m) (ZMod 2) K) :
    Coordinates K m where
  pairs := List.ofFn fun i => (b i,b.traceDual i)
  length := List.length_ofFn
  reconstruct x := by
    have hdim : Module.finrank (ZMod 2) K = m := by
      rw [Module.finrank_eq_card_basis b,Fintype.card_fin]
    rw [decode,List.map_ofFn,List.sum_ofFn]
    refine Eq.trans ?_ (b.traceDual.sum_repr x)
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply,Module.Basis.traceDual_repr_apply,Algebra.traceForm_apply,
      Algebra.smul_def,FiniteField.algebraMap_trace_eq_sum_pow,Nat.card_zmod,hdim,tr]
    rw [mul_comm (b i) x]

theorem exists_coordinates [CharP K 2] (hK : Fintype.card K = 2^m) :
    Nonempty (Coordinates K m) := by
  let _ := ZMod.algebra K 2
  have hdim : Module.finrank (ZMod 2) K = m := by
    apply Nat.pow_right_injective (a:=2) (by decide)
    have h := Module.card_eq_pow_finrank (K:=ZMod 2) (V:=K)
    rw [ZMod.card] at h
    exact h.symm.trans hK
  exact ⟨ofBasis (Module.finBasisOfFinrankEq (ZMod 2) K hdim)⟩

end Basis

noncomputable section

/-- Horner recurrence for the binary trace modulo f. -/
def traceMod (f : K[X]) (a : K) : ℕ → K[X]
  | 0 => 0
  | n+1 => ((traceMod f a n)^2 + C a * X) % f

theorem trace_degree (f : K[X]) (a : K) (n : ℕ) (hf : f.natDegree ≠ 0) :
    (traceMod f a n).natDegree < f.natDegree := by
  cases n with
  | zero => simpa [traceMod] using Nat.pos_of_ne_zero hf
  | succ _ => exact natDegree_mod_lt _ hf

theorem square_degree (f : K[X]) (a : K) (n : ℕ) (hf : f.natDegree ≠ 0) :
    ((traceMod f a n)^2 + C a * X).natDegree ≤ 2*f.natDegree := by
  have h := trace_degree f a n hf
  apply (natDegree_add_le _ _).trans
  apply max_le
  · rw [natDegree_pow]; omega
  · apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X]
    omega

theorem trace_eval [CharP K 2] {f : K[X]} {z : K} (hz : f.eval z = 0) (a : K) (n : ℕ) :
    (traceMod f a n).eval z = tr n (a*z) := by
  induction n with
  | zero => simp [traceMod,tr]
  | succ i ih =>
    rw [traceMod,EuclideanDomain.mod_eq_sub_mul_div,eval_sub,eval_mul,hz,zero_mul,
      sub_zero,eval_add,eval_pow,ih,eval_mul,eval_C,eval_X]
    have ht := tr_sq_add i (a*z)
    rw [tr_add,← tr_sq] at ht
    rw [show tr (i+1) (a*z) = tr i (a*z) + (a*z)^(2^i) from Finset.sum_range_succ _ _]
    grind

variable [DecidableEq K]

/-- Return candidate roots and the number of trace splits actually performed. -/
def search (m : ℕ) : List (K × K) → K[X] → List K × ℕ
  | [], f => if f.natDegree = 0 then ([],0) else ([0],0)
  | v::vs, f =>
    if f.natDegree = 0 then ([],0) else
      let g := traceMod f v.1 m
      let left := search m vs (EuclideanDomain.gcd f g)
      let right := search m vs (EuclideanDomain.gcd f (g-1))
      (left.1 ++ right.1.map (v.2+·), left.2+right.2+1)

/-- The final evaluation handles factors without base-field roots. -/
def roots (b : Coordinates K m) (f : K[X]) : List K :=
  (search m b.pairs f).1.filter fun z => decide (f.eval z = 0)

private theorem child_ne {f : K[X]} (hf : f ≠ 0) (g : K[X]) :
    EuclideanDomain.gcd f g ≠ 0 := by
  intro he
  have h := EuclideanDomain.gcd_dvd_left f g
  rw [he,zero_dvd_iff] at h
  exact hf h

private theorem split_degree {f : K[X]} (hf : f ≠ 0) (g : K[X]) :
    (EuclideanDomain.gcd f g).natDegree +
      (EuclideanDomain.gcd f (g-1)).natDegree ≤ f.natDegree := by
  have hc : IsCoprime g (g-1) := ⟨1,-1,by ring⟩
  have hl := hc.of_isCoprime_of_dvd_left (EuclideanDomain.gcd_dvd_right f g)
  have hd := hl.of_isCoprime_of_dvd_right (EuclideanDomain.gcd_dvd_right f (g-1))
  have he := natDegree_le_of_dvd (hd.mul_dvd
    (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _)) hf
  rwa [natDegree_mul (child_ne hf _) (child_ne hf _)] at he

/-- At most degree-many candidates survive and at most one trace split
per coordinate and per degree is performed. -/
theorem search_bounds (m : ℕ) (bs : List (K × K)) (f : K[X]) :
    (search m bs f).1.length ≤ f.natDegree ∧ (search m bs f).2 ≤ bs.length * f.natDegree := by
  induction bs generalizing f with
  | nil =>
    rw [search]
    split <;> simp
    omega
  | cons v vs ih =>
    rw [search]
    split
    · simp
    rename_i h
    have hf : f ≠ 0 := by intro he; simp [he] at h
    let g := traceMod f v.1 m
    have hl := ih (EuclideanDomain.gcd f g)
    have hr := ih (EuclideanDomain.gcd f (g-1))
    have ht := split_degree hf g
    have hmul := Nat.mul_le_mul_left vs.length ht
    rw [Nat.mul_add] at hmul
    simp only [List.length_append,List.length_map,List.length_cons,Nat.add_mul,one_mul]
    unfold g at *
    omega

theorem bounds (b : Coordinates K m) (f : K[X]) :
    (roots b f).length ≤ f.natDegree ∧ (search m b.pairs f).2 ≤ m * f.natDegree := by
  obtain ⟨h₀,h₁⟩ := search_bounds m b.pairs f
  rw [b.length] at h₁
  exact ⟨(List.length_filter_le _ _).trans h₀,h₁⟩

omit [DecidableEq K] in
private theorem root_degree {f : K[X]} (hf : f ≠ 0) {z : K} (hz : f.eval z = 0) :
    f.natDegree ≠ 0 := by
  intro h
  have he := eq_C_of_natDegree_eq_zero h
  rw [he,eval_C] at hz
  exact hf (he.trans (by rw [hz,map_zero]))

variable [CharP K 2] [Fintype K]

private theorem search_mem (hK : Fintype.card K = 2^m) (bs : List (K × K)) {f : K[X]}
    (hf : f ≠ 0) {z : K} (hz : f.eval z = 0) : decode m bs z ∈ (search m bs f).1 := by
  induction bs generalizing f with
  | nil => simp [search,root_degree hf hz,decode]
  | cons v vs ih =>
    let g := traceMod f v.1 m
    have hg : g.eval z = tr m (v.1*z) := trace_eval hz _ _
    have ht := tr_bit (k:=m) (x:=v.1*z) (by rw [← hK,FiniteField.pow_card])
    rw [search,if_neg (root_degree hf hz)]
    change tr m (v.1*z) * v.2 + decode m vs z ∈
      (search m vs (EuclideanDomain.gcd f g)).1 ++
        (search m vs (EuclideanDomain.gcd f (g-1))).1.map (v.2+·)
    rw [List.mem_append]
    rcases ht with ht|ht
    · rw [ht,zero_mul,zero_add]
      apply Or.inl
      have hs := eval_gcd_eq_zero hz (hg.trans ht)
      exact ih (child_ne hf _) hs
    · rw [ht,one_mul,List.mem_map]
      refine Or.inr ⟨decode m vs z,?_,rfl⟩
      have hs := eval_gcd_eq_zero hz (show (g-1).eval z = 0 by rw [eval_sub,hg,ht,eval_one,sub_self])
      exact ih (child_ne hf _) hs

/-- Correctness requires only that the input is not the zero polynomial.
No squarefreeness or splitting assumption is used. -/
theorem mem_roots (b : Coordinates K m) (hK : Fintype.card K = 2^m)
    {f : K[X]} (hf : f ≠ 0) (z : K) :
    z ∈ roots b f ↔ f.eval z = 0 := by
  rw [roots,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun hz => ⟨?_,hz⟩⟩
  simpa only [b.reconstruct] using search_mem hK b.pairs hf hz

end

end BinaryHecke.BinaryRoots
