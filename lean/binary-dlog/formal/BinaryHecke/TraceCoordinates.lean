import BinaryHecke.BinaryRoots
import BinaryTwo.Cached

/-!
# Computing the trace coordinates by one linear system

Given an ordinary binary spanning list b of length m, solve
∑ᵢ Tr(bᵢ bⱼ) wᵢ = bⱼ over the ambient field. Additivity extends
the equation to every field element. The abstract trace dual is used
only to prove consistency of this system.
-/

namespace BinaryHecke.BinaryRoots

open Matrix Orbit BinaryLog

variable {K : Type*} [Field K] {m : ℕ}

def Spans (b : Fin m → K) : Prop :=
  ∀ x : K, ∃ s : Finset (Fin m), ∑ i ∈ s, b i = x

def gram (b : Fin m → K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun j i => tr m (b i * b j)

def weights [DecidableEq K] (b : Fin m → K) : Fin m → K :=
  let cs := List.finRange m
  let vs := BinaryTwo.Cached.cachedKernel (Eliminate.augment (gram b) b)
    (none :: cs.map some) cs
  (BinaryTwo.Cached.particular cs vs).read

variable [CharP K 2]

private theorem tr_sum (s : Finset (Fin m)) (f : Fin m → K) :
    tr m (∑ i ∈ s, f i) = ∑ i ∈ s, tr m (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [tr]
  | @insert j s hj ih => rw [Finset.sum_insert hj,tr_add,ih,Finset.sum_insert hj]

/-- Reexpress any list of trace functionals using the input spanning set. -/
private theorem represent (b : Fin m → K) (hb : Spans b) (bs : List (K × K)) :
    ∃ w : Fin m → K, ∀ z, decode m bs z = ∑ i, tr m (b i * z) * w i := by
  induction bs with
  | nil => exact ⟨0,by simp [decode]⟩
  | cons v vs ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨s,hs⟩ := hb v.1
    refine ⟨fun i => (if i ∈ s then v.2 else 0) + w i,?_⟩
    intro z
    change tr m (v.1*z) * v.2 + decode m vs z = _
    rw [← hs,Finset.sum_mul,tr_sum,Finset.sum_mul,hw]
    simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_mem,
      Finset.univ_inter]

variable [Fintype K]

private theorem consistent (hK : Fintype.card K = 2^m) (b : Fin m → K) (hb : Spans b) :
    ∃ w, gram b *ᵥ w = b := by
  obtain ⟨B⟩ := exists_coordinates hK
  obtain ⟨w,hw⟩ := represent b hb B.pairs
  refine ⟨w,?_⟩
  funext j
  exact (hw (b j)).symm.trans (B.reconstruct _)

variable [DecidableEq K]

theorem weights_spec (hK : Fintype.card K = 2^m) (b : Fin m → K) (hb : Spans b) :
    gram b *ᵥ weights b = b := by
  have h := BinaryTwo.Cached.particular_eq (gram b) b (cs:=List.finRange m)
    (fun i => List.mem_finRange i) (List.finRange m)
  change weights b = _ at h
  rw [h]
  exact Eliminate.solve_correct (gram b) b (List.finRange m) (List.finRange m)
    (fun i => List.mem_finRange i) (fun i => List.mem_finRange i) (consistent hK b hb)

/-- Construct the coordinates using only a binary spanning list and
field operations. There is no enumeration of the ambient field. -/
def fromSpanning (hK : Fintype.card K = 2^m) (b : Fin m → K) (hb : Spans b) :
    Coordinates K m where
  pairs := let w := weights b; List.ofFn fun i => (b i,w i)
  length := List.length_ofFn
  reconstruct z := by
    obtain ⟨s,rfl⟩ := hb z
    rw [decode,List.map_ofFn,List.sum_ofFn]
    simp only [Function.comp_apply,Finset.mul_sum,tr_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact congrFun (weights_spec hK b hb) i

omit [DecidableEq K] [Fintype K] [CharP K 2] in
theorem spans_of_basis [Algebra (ZMod 2) K] (b : Module.Basis (Fin m) (ZMod 2) K) :
    Spans (fun i => b i) := by
  intro x
  refine ⟨Finset.univ.filter (fun i => b.repr x i = 1),?_⟩
  rw [Finset.sum_filter]
  refine Eq.trans ?_ (b.sum_repr x)
  apply Finset.sum_congr rfl
  intro i _
  rcases (show ∀ u : ZMod 2, u = 0 ∨ u = 1 by decide) (b.repr x i) with he|he <;>
    simp [he]

end BinaryHecke.BinaryRoots
