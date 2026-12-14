import BinaryTwo.PreparedReport
import BinaryTwo.Cost
import BinaryTwo.VerifyCost

/-!
# Sizes for the prepared two-polynomial computation

The finite base-field search, the Lang trace splits and the two common
power calls use the same q and d. We record the list sizes for curve
selection separately. The online accounting combines the decoder schedule
with the binary exponentiation and verification charges. It excludes
curve and table construction, point selection, and integer arithmetic.
-/

namespace BinaryTwo.PreparedCost

open BinaryHermite (Square Report)
open BinaryHermite.Family (points units_spec)
open BinaryHecke BinaryHecke.BinaryRoots BinaryLog
open BinaryTwo.PreparedLog (Bundle Table large)

variable {K k J : Type*} [Field K] [DecidableEq K] [Field k] [DecidableEq k]
  {n a q s d : ℕ}

/-- The missing zero position leaves space for the normalization row. -/
theorem points_strict (e : k →+* K) (enc : k ≃ Fin q) (A c : K) :
    (points e enc A c).length+1 ≤ q := by
  let zs := (Search.elements enc).map e
  have h₀ : (0:K) ∈ zs := List.mem_map.mpr ⟨0,
    List.mem_map.mpr ⟨enc 0,List.mem_finRange _,enc.symm_apply_apply _⟩,map_zero _⟩
  have hz : zs.length = q := by rw [show zs = _ by rfl,List.length_map,Search.length_elements]
  have hl := BinaryHermite.Family.points_length e enc A c
  suffices h : (points e enc A c).length ≠ q by omega
  intro he
  have hsub : (points e enc A c).Sublist zs := List.filter_sublist
  have heq := hsub.eq_of_length_le (hz.trans he.symm).le
  have hu := (BinaryHermite.Family.points_iff e enc A c 0).mp (heq.symm ▸ h₀)
  exact (units_spec e enc).nz 0 (Finset.mem_filter.mp hu).1 rfl

section Curve
variable [Fintype k] [CharP k 2]

omit [CharP k 2] in
/-- Number of coefficient pairs, point-count equation tests and
possible curve-point order tests in the small field. -/
theorem base_search (p : Size d s) (enc : k ≃ Fin (s*s)) (H : ℕ) :
    (CurveSearch.pairs enc).length = (s*s)^2 ∧
    (CurveSearch.pairs enc).length * Fintype.card (k×k) = (s*s)^4 ∧
    (CurveSearch.tuples enc H).length * ((d+1)*d) ≤ 2*(s*s)^5 := by
  have hk := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  refine ⟨CurveSearch.pairs_length _,?_,?_⟩
  · rw [CurveSearch.pairs_length,Fintype.card_prod,hk]
    ring
  · have hs : (d+1)*d ≤ 2*(s*s) := by
      have h := p.d_sq_le
      have h' := p.d_le
      rw [Nat.add_mul,one_mul,← sq]
      omega
    exact (Nat.mul_le_mul (CurveSearch.tuples_length enc H) hs).trans_eq (by ring)

variable [Algebra k K] {A c : k}

def splits (basis : Coordinates K ((s*s).log2*d)) (q : ℕ) (Q : Model.Point K A c) : ℕ :=
  let x := algebraMap k K A
  let y := algebraMap k K c
  let f := LangLists.horizontal q (Model.x Q) y
  let count := fun g => (RootLists.split ((s*s).log2*d) basis.pairs g).2
  count f + ((RootLists.roots basis f).map fun z => count (LangLists.vertical x y z)).sum

omit [DecidableEq k] [Fintype k] in
/-- The executable coefficient-list splitter has the same node budget
as the polynomial splitter. No elements of the ambient field are listed. -/
theorem lang_search (basis : Coordinates K ((s*s).log2*d)) (hc : c ≠ 0)
    (Q : Model.Point K A c) :
    (LangLists.candidates basis (s*s) hc Q).length ≤ (2*(s*s)+2)*2 ∧
      splits (s:=s) (d:=d) basis (s*s) Q ≤ (2*(s*s)+2)*(3*((s*s).log2*d)) := by
  have h := LangSearch.cost basis (s*s) hc Q
  refine ⟨LangLists.length_le _ _ _ _,?_⟩
  simpa only [splits,LangSearch.splits,RootLists.split_eq,RootLists.roots_eq,
    LangLists.horizontal_eq,LangLists.vertical_eq] using h.2

end Curve

/-- A schedule for both targets. Slots count the peak decoder storage
in field elements. The two decodings can reuse the same workspace. -/
structure Work where
  arithmetic : ℕ
  slots : ℕ
  listComparisons : ℕ

def work (d s z checks : ℕ) : Work :=
  ⟨checks+2*Cost.arithmetic d s z,Cost.storage d s z,2*Cost.listComparisons d s z⟩

structure Within (n : ℕ) (w : Work) : Prop where
  arithmetic : w.arithmetic ≤ 2^50*n^6
  slots : w.slots ≤ 2^34*n^4
  listComparisons : w.listComparisons ≤ 2^65*n^8

theorem work_bound (p : Size d s) (hn : 4 ≤ n) (hq : s*s ≤ 2^14*n^2) {z checks : ℕ}
    (hz : z+1 ≤ s*s) (hc : checks ≤ 2^22*n^4) : Within n (work d s z checks) := by
  have h₁ : n^4 ≤ n^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₂ : Cost.arithmetic d s z ≤ 96*2^42*n^6 := by
    apply (Cost.arithmetic_bound p hz).trans
    exact (Nat.mul_le_mul_left 96 (Nat.pow_le_pow_left hq 3)).trans_eq (by ring)
  have h₃ : Cost.storage d s z ≤ 44*2^28*n^4 := by
    apply (Cost.storage_bound p hz).trans
    exact (Nat.mul_le_mul_left 44 (Nat.pow_le_pow_left hq 2)).trans_eq (by ring)
  have h₄ : Cost.listComparisons d s z ≤ 192*2^56*n^8 := by
    apply (Cost.listComparisons_bound p hz).trans
    exact (Nat.mul_le_mul_left 192 (Nat.pow_le_pow_left hq 4)).trans_eq (by ring)
  constructor <;> dsimp only [work] <;> omega

variable [CharP k 2] [Fintype k] [CharP K 2] [Algebra k K] [Field J]
  (p : Size d s) (P : Square n a (s*s) d)
  (enc : k ≃ Fin (s*s)) (basis : Coordinates K ((s*s).log2*d))
  (ι : J →+* K) (labels : J ≃ Fin ((s*s)^2))
  (build : (B : Bundle k K s d) → Table n B) (x y : K)

/-- Use the explicit binary powers with the prepared ordinary model.
The budget may charge both decodings on a table rejection. -/
def run : Option Report × Work :=
  match prepareCurve enc basis (large P) with
  | none => (none,⟨0,0,0⟩)
  | some B =>
    let e := algebraMap k K
    let t := build B
    let z := (points e enc (e B.A) (e B.c)).length
    let r := VerifyCost.report (decoder p) P B.D (e B.A) (e B.c)
      (Model.mk B.A B.hc) e ι enc labels t x y
    (r.1,work d s z r.2)

theorem run_eq [Fintype K] (hK : Fintype.card K=(s*s)^d) :
    (run p P enc basis ι labels build x y).1 =
      PreparedLog.report p P enc basis ι labels build x y := by
  unfold run PreparedLog.report PreparedLog.withCurve
  cases prepareCurve enc basis (large P) with
  | none => rfl
  | some B =>
    exact VerifyCost.report_eq (decoder p) P B.D (algebraMap k K B.A) (algebraMap k K B.c)
      (Model.mk B.A B.hc) (algebraMap k K) ι enc labels (build B) x y hK

theorem run_cost (hn : 4 ≤ n) (hq : s*s ≤ 2^14*n^2) :
    Within n (run p P enc basis ι labels build x y).2 := by
  unfold run
  cases prepareCurve enc basis (large P) with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | some B =>
    let e := algebraMap k K
    exact work_bound p hn hq (points_strict e enc (e B.A) (e B.c))
      (VerifyCost.report_cost (decoder p) P B.D (e B.A) (e B.c)
        (Model.mk B.A B.hc) e ι enc labels (build B) x y hn hq)

/-- Specializing to the actual choices fixes the decoder, the two
field cardinalities and the curve degree simultaneously. -/
theorem standard [Fintype K] (hn : 4 ≤ n)
    (enc : k ≃ Fin (Parameters.q (2*n)))
    (basis : Coordinates K ((Parameters.q (2*n)).log2*(2*n)))
    (ι : J →+* K) (labels : J ≃ Fin ((Parameters.q (2*n))^2))
    (build : (B : Bundle k K (Parameters.s (2*n)) (2*n)) → Table n B)
    (hK : Fintype.card K=(Parameters.q (2*n))^(2*n)) :
    let p := Parameters.size_input hn
    let P := Parameters.square (by omega : 2 ≤ n)
    let z := run p P enc basis ι labels build x y
    z.1 = PreparedLog.report p P enc basis ι labels build x y ∧ Within n z.2 := by
  exact ⟨run_eq _ _ _ _ _ _ _ _ _ hK,run_cost _ _ _ _ _ _ _ _ _ hn (Parameters.q_bound_input hn)⟩

end BinaryTwo.PreparedCost
