import BinaryTwo.Dense
import BinaryHecke.TraceCoordinates

/-!
# Binary root extraction on coefficient lists

The two branch computations agree exactly with the polynomial version,
including the number of trace splits. Every trace polynomial is kept
to the width of the current modulus, and the gcds lose no field roots.
-/

namespace BinaryTwo.RootLists

open BinaryHecke BinaryHecke.BinaryRoots BinaryTwo.Synthetic Polynomial

variable {K : Type*} [Field K] [DecidableEq K] {m : ℕ}

def trace (f : List K) (a : K) : ℕ → List K
  | 0 => []
  | n+1 =>
    let t := trace f a n
    Dense.rem (Dense.add (Dense.mul t t) (Dense.mon 1 a)) f

theorem trace_eq (f : List K) (a : K) (n : ℕ) :
    poly (trace f a n) = BinaryRoots.traceMod (poly f) a n := by
  induction n with
  | zero => simp [trace,BinaryRoots.traceMod,poly]
  | succ n ih =>
    simp only [trace,BinaryRoots.traceMod,Dense.rem_spec,Dense.add_spec,
      Dense.mul_spec,Dense.mon_spec,ih,pow_one,sq]

theorem trace_length (f : List K) (a : K) (n : ℕ) (hf : (poly f).natDegree ≠ 0) :
    (trace f a n).length ≤ (poly f).natDegree := by
  cases n with
  | zero => simp [trace]
  | succ n =>
    unfold trace
    apply (Dense.rem_length _ _).trans
    exact Nat.succ_le_of_lt (natDegree_mod_lt _ hf)

def split (m : ℕ) : List (K × K) → List K → List K × ℕ
  | [], f => if (Dense.top f).1 = 0 then ([],0) else ([0],0)
  | v::vs, f =>
    if (Dense.top f).1 = 0 then ([],0) else
      let g := trace f v.1 m
      let left := split m vs (Dense.gcd f g)
      let right := split m vs (Dense.gcd f (Dense.add g [-1]))
      (left.1 ++ right.1.map (v.2+·), left.2+right.2+1)

theorem split_eq (m : ℕ) (bs : List (K×K)) (f : List K) :
    split m bs f = BinaryRoots.search m bs (poly f) := by
  induction bs generalizing f with
  | nil => simp only [split,BinaryRoots.search,Dense.top_spec]
  | cons v vs ih =>
    have hneg : poly ([-1] : List K) = -1 := by simp [poly]
    simp only [split,BinaryRoots.search,Dense.top_spec,ih,Dense.gcd_spec,Dense.add_spec,
      trace_eq,hneg,sub_eq_add_neg]

/-- All base-field roots in the input polynomial, in trace split order. -/
def roots (b : Coordinates K m) (f : List K) : List K :=
  (split m b.pairs f).1.filter fun z => decide ((Synthetic.divide z f).1 = 0)

theorem roots_eq (b : Coordinates K m) (f : List K) :
    roots b f = BinaryRoots.roots b (poly f) := by
  simp only [roots,BinaryRoots.roots,split_eq,Synthetic.remainder]

theorem bounds (b : Coordinates K m) (f : List K) :
    (roots b f).length ≤ (poly f).natDegree ∧
      (split m b.pairs f).2 ≤ m * (poly f).natDegree := by
  rw [roots_eq,split_eq]
  exact BinaryRoots.bounds b _

theorem mem_roots [CharP K 2] [Fintype K] (b : Coordinates K m)
    (hK : Fintype.card K = 2^m) {f : List K} (hf : poly f ≠ 0) (z : K) :
    z ∈ roots b f ↔ (poly f).eval z = 0 := by
  rw [roots_eq,BinaryRoots.mem_roots b hK hf]

end BinaryTwo.RootLists
