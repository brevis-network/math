import BinaryHecke.BinaryRoots
import BinaryHecke.CurveSelect

/-!
# Deterministic search for the Lang point

The sparse equation for x(P) limits the first search to at most 2q+2
abscissae. A quadratic root search at each of them gives at most two
ordinates. A final group equality checks each candidate. Neither search
enumerates the ambient field.
-/

namespace BinaryHecke.LangSearch

open Polynomial Model BinaryRoots

noncomputable section

variable {k K : Type*} [Field k] [Field K] {m q d : ℕ}

/-- Equation satisfied by the abscissa of a Lang solution. -/
def horizontal (q : ℕ) (a c : K) : K[X] :=
  X^(2*q+2) + C (a^2) * (X^2 + X^(2*q)) + C a * X^(q+1) + C (c^2)

/-- Equation for an ordinate above z. -/
def vertical (A c z : K) : K[X] :=
  X^2 + C z * X - C (z^3 + A*z^2 + c^2)

theorem horizontal_degree (q : ℕ) (a c : K) :
    (horizontal q a c).natDegree ≤ 2*q+2 := by
  unfold horizontal
  apply (natDegree_add_le _ _).trans
  refine max_le ?_ (by simp)
  apply (natDegree_add_le _ _).trans
  refine max_le ?_ ((natDegree_C_mul_le _ _).trans ?_)
  · apply (natDegree_add_le _ _).trans
    rw [natDegree_X_pow]
    apply max_le le_rfl
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_add_le _ _).trans
    rw [natDegree_X_pow,natDegree_X_pow]
    omega
  rw [natDegree_X_pow]
  omega

theorem horizontal_ne (q : ℕ) (a : K) {c : K} (hc : c ≠ 0) (hq : 0 < q) :
    horizontal q a c ≠ 0 := by
  intro h
  have he := congrArg (eval 0) h
  simp [horizontal,zero_pow (by omega : 2*q ≠ 0),hc] at he

theorem vertical_degree (A c z : K) : (vertical A c z).natDegree = 2 := by
  have h : (C z * X).natDegree < 2 :=
    lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
  have he : (X^2 + C z * X).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    simpa only [natDegree_X_pow] using h
  rw [vertical,natDegree_sub_eq_left_of_natDegree_lt,he]
  rw [natDegree_C,he]
  decide

theorem vertical_ne (A c z : K) : vertical A c z ≠ 0 := by
  intro h
  have he := vertical_degree A c z
  simp [h] at he

variable [Algebra k K] [CharP k 2] [DecidableEq K] {A c : k}

theorem mk_point (hc : c ≠ 0) (P : Point K A c) (hp : P ≠ 0) :
    Model.mk A hc (x P) (y P) = P := by
  rw [Model.mk,dif_pos (affine P hp)]
  cases P with
  | zero => exact (hp rfl).elim
  | some _ _ _ => rfl

/-- Enumerate candidate points, with z and then its ordinates obtained
by the same binary trace splitting procedure. -/
def candidates (b : Coordinates K m) (q : ℕ) (hc : c ≠ 0)
    (Q : Point K A c) : List (Point K A c) :=
  let a := algebraMap k K A
  let v := algebraMap k K c
  (BinaryRoots.roots b (horizontal q (x Q) v)).flatMap fun z =>
    (BinaryRoots.roots b (vertical a v z)).map (Model.mk A hc z)

/-- Total number of trace splits in both searches. -/
def splits (b : Coordinates K m) (q : ℕ) (Q : Point K A c) : ℕ :=
  let a := algebraMap k K A
  let v := algebraMap k K c
  let f := horizontal q (x Q) v
  (search m b.pairs f).2 +
    ((BinaryRoots.roots b f).map fun z => (search m b.pairs (vertical a v z)).2).sum

private theorem list_bound {ι : Type*} (xs : List ι) (f : ι → ℕ) (n : ℕ) (hf : ∀ x, f x ≤ n) :
    (xs.map f).sum ≤ xs.length * n := by
  have h := List.sum_le_card_nsmul (xs.map f) n (by
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact hf x)
  simpa using h

theorem cost (b : Coordinates K m) (q : ℕ) (hc : c ≠ 0) (Q : Point K A c) :
    (candidates b q hc Q).length ≤ (2*q+2)*2 ∧ splits b q Q ≤ (2*q+2)*(3*m) := by
  let a := algebraMap k K A
  let v := algebraMap k K c
  let f := horizontal q (x Q) v
  have hd : f.natDegree ≤ 2*q+2 := horizontal_degree _ _ _
  have hr := (bounds b f).1.trans hd
  constructor
  · rw [candidates,List.length_flatMap]
    apply le_trans _ (Nat.mul_le_mul_right 2 hr)
    apply list_bound
    intro z
    rw [List.length_map]
    exact (bounds b _).1.trans (vertical_degree a v z).le
  · have ht := (bounds b f).2.trans (Nat.mul_le_mul_left m hd)
    have hz (z : K) : (search m b.pairs (vertical a v z)).2 ≤ m*2 :=
      (bounds b _).2.trans (Nat.mul_le_mul_left m (vertical_degree a v z).le)
    have hs := list_bound (BinaryRoots.roots b f) _ (m*2) hz
    exact (Nat.add_le_add ht (hs.trans (Nat.mul_le_mul_right _ hr))).trans (by ring_nf; exact le_rfl)

variable [Fintype k]

def solve (b : Coordinates K m) (q : ℕ) (hc : c ≠ 0) (Q : Point K A c) :
    Option (Point K A c) :=
  (candidates b q hc Q).find? fun P => decide (π K A c P = P + Q)

theorem sound (b : Coordinates K m) (q : ℕ) (hc : c ≠ 0) (Q P : Point K A c)
    (he : solve b q hc Q = some P) : π K A c P = P + Q := by
  unfold solve at he
  have ht := List.find?_some he
  exact of_decide_eq_true ht

variable [CharP K 2] [Fintype K]

theorem mem_candidates (b : Coordinates K m) (hcard : Fintype.card K = 2^m)
    (hk : Fintype.card k = q) (hc : c ≠ 0) (hd : 2 < d)
    (Q P : Point K A c) (hQ : addOrderOf Q = d) (hfix : π K A c Q = Q)
    (hlang : π K A c P = P + Q) : P ∈ candidates b q hc Q := by
  have hp : P ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_add] at hlang
    rw [← hlang,addOrderOf_zero] at hQ
    omega
  have hq : 0 < q := hk ▸ Fintype.card_pos
  have hc' : algebraMap k K c ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).mpr hc
  rw [candidates,List.mem_flatMap]
  refine ⟨x P,?_,List.mem_map.mpr ⟨y P,?_,mk_point hc P hp⟩⟩
  · rw [BinaryRoots.mem_roots b hcard (horizontal_ne _ _ hc' hq)]
    simpa only [horizontal,eval_add,eval_pow,eval_mul,eval_C,eval_X] using
      lang_polynomial hk hd Q P hQ hfix hlang
  · rw [BinaryRoots.mem_roots b hcard (vertical_ne _ _ _),vertical,eval_sub,eval_add,
      eval_pow,eval_mul,eval_C,eval_X,eval_C,sub_eq_zero]
    exact affine P hp

/-- The first candidate satisfying the group equation exists and is
a genuine solution whenever the field has the required degree. -/
theorem solve_spec (b : Coordinates K m) (hcard : Fintype.card K = 2^m)
    (hk : Fintype.card k = q) (hK : Fintype.card K = q^d)
    (hc : c ≠ 0) (hd : 2 < d) (Q : Point K A c)
    (hQ : addOrderOf Q = d) (hfix : π K A c Q = Q) :
    ∃ P : Point K A c, solve b q hc Q = some P ∧ π K A c P = P + Q := by
  obtain ⟨P,hP⟩ := lang_exists hc hk hK Q hfix hQ.dvd
  have hm := mem_candidates b hcard hk hc hd Q P hQ hfix hP
  cases he : solve b q hc Q with
  | none => exact ((List.find?_eq_none.mp he) P hm (decide_eq_true hP)).elim
  | some Z => exact ⟨Z,rfl,sound b q hc Q Z he⟩

end

end BinaryHecke.LangSearch
