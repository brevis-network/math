import BinarySecant.Biased
import BinarySecant.ProjectedLookup
import BinarySecant.RatioReport

/-!
# Access costs for the projected secant table

The projected column has already been computed. The counters follow
the two first-match searches and the actual stored-column lookup. Each
ordinate trial reserves seven field products, three additions, two
embedding evaluations and one equality test. A point constructor,
Frobenius, point negation, point comparison, and the map to the scalar
label each cost one call, as does the final ordinate embedding. An
index evaluation and an equality test cost two calls. This is an oracle
count, excluding the implementation of the maps, bit arithmetic, list
allocation and the preceding linear solve.
-/

namespace BinarySecant.Sample.Cost

open BinaryHecke BinaryHermite

def scan {α : Type*} (p : α → Bool) : List α → Option α × ℕ
  | [] => (none,0)
  | x::xs => if p x then (some x,1) else
    let r := scan p xs
    (r.1,r.2+1)

theorem scan_eq {α : Type*} (p : α → Bool) (xs : List α) : (scan p xs).1 = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [scan,h,ih]

theorem scan_bound {α : Type*} (p : α → Bool) (xs : List α) : (scan p xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [scan,List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.succ_le_succ ih

variable {q d n L : ℕ} {K E T Γ X I J U : Type*}
  [Field K] [DecidableEq K] [AddCommGroup E] [DecidableEq E] [DecidableEq T]
  [Field U]
  (D : Elliptic.Data q d E K) (φ : D.twist → T) (index : J → T) (js : List J)
  (A c : K) (mk : K → K → E) (ι : U →+* K) (labels : U ≃ Fin (q^2))

def measured (w : J → ZMod L × ℕ) (z : K) : ZMod L × ℕ :=
  let ys := scan (fun y => decide ((ι y)^2 + z*ι y = z^3+A*z^2+c^2))
    (BinaryLog.Search.elements labels)
  let p := mk z (ι (ys.1.getD 0))
  let target := φ (point D (fun _ => p) z)
  let ids := scan (fun j => decide (index j = target)) js
  let r := (ids.1.map w).getD (0,0)
  (r.1,13*ys.2+6+2*ids.2+r.2)

theorem measured_eq (w : J → ZMod L × ℕ) (z : K) :
    (measured D φ index js A c mk ι labels w z).1 =
      read D φ index js (Samples.sample A c mk ι labels) (fun j => (w j).1) z := by
  simp only [measured,scan_eq,read,Samples.sample,Finish.PlanSearch.ordinate,point]
  have he (o : Option J) : ((o.map w).getD (0,0)).1 = (o.map (fun j => (w j).1)).getD 0 := by
    cases o <;> rfl
  exact he _

theorem measured_bound (w : J → ZMod L × ℕ) (z : K) (hq : 8 ≤ q)
    (hjs : js.length ≤ 2*q) (hw : ∀ j, (w j).2 ≤ 2*q^2) :
    (measured D φ index js A c mk ι labels w z).2 ≤ 16*q^2 := by
  let test := fun y => decide ((ι y)^2 + z*ι y = z^3+A*z^2+c^2)
  have hys := scan_bound test (BinaryLog.Search.elements labels)
  rw [BinaryLog.Search.length_elements] at hys
  have hi (t : T) := (scan_bound (fun j => decide (index j = t)) js).trans hjs
  have hk (oid : Option J) : ((oid.map w).getD (0,0)).2 ≤ 2*q^2 := by
    cases oid with
    | none => exact Nat.zero_le _
    | some j => exact hw j
  unfold measured
  dsimp only
  refine (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 13 hys) le_rfl)
    (Nat.mul_le_mul_left 2 (hi _))) (hk _)).trans ?_
  nlinarith

section Column

variable [AddCommGroup T] [AddCommGroup Γ] [DecidableEq X] [DecidableEq J]
  (C : BinaryCircle.Data T Γ X I (ZMod L)) (ts : List T) (gs : List Γ)
  (xs : List X) (is : List I)

/-- Share the projected column among all subsequent index lookups. -/
def observed : K → ZMod L × ℕ :=
  if L=1 then fun _ => (0,0) else
    let column := Projected.column C index ts gs xs is js
    let w := fun j =>
      let r := Projected.lookupTrace (.inr j) column.entries
      (r.1.getD 0,r.2)
    measured D φ index js A c mk ι labels w

theorem observed_eq (z : K) :
    (observed D φ index js A c mk ι labels C ts gs xs is z).1 =
      withBias D C φ index ts gs xs is js A c mk ι labels z := by
  rw [observed,withBias]
  split
  · rfl
  rw [measured_eq]
  unfold Sample.observed
  have he := funext (Projected.solve_lookup C index ts gs xs is js)
  rw [he]

variable [Fintype T] [Fintype X] [Fintype J]
  (ht : ∀ t, t ∈ ts) (hx : ∀ x, x ∈ xs) (hj : ∀ j, j ∈ js)
  (hq : 8 ≤ q) (hts : ts.length ≤ 2*q) (hjs : js.length ≤ 2*q)
  (hX : Fintype.card X ≤ q^2+1)

include ht hx hj hq hts hjs hX

theorem observed_bound (z : K) :
    (observed D φ index js A c mk ι labels C ts gs xs is z).2 ≤ 16*q^2 := by
  rw [observed]
  split
  · exact Nat.zero_le _
  apply measured_bound _ _ _ _ _ _ _ _ _ _ _ hq hjs
  exact Projected.lookupCost_bound C index ts gs xs is js ht hx hj hq hts hjs hX

end Column

section Entries

/-- Cache the label of the first sample once and read the remaining
list once, including a second read of the first sample. Charge one
product and one subtraction per scaled entry. -/
def entries (δ : K) (zs : List K) (w : K → ZMod L × ℕ) : List (K × ZMod L) × ℕ :=
  let b := w (zs.head?.getD 0)
  let v := zs.map (fun z => (z,w z))
  (v.map (fun r => (r.1*δ,r.2.1-b.1)), b.2+(v.map (fun r => r.2.2+2)).sum)

omit [DecidableEq K] in
theorem entries_eq (δ : K) (zs : List K) (w : K → ZMod L × ℕ) :
    (entries δ zs w).1 = RatioReport.entries δ zs (fun z => (w z).1) := by
  rw [entries,RatioReport.entries,List.map_map]
  rfl

omit [DecidableEq K] in
theorem entries_bound (δ : K) (zs : List K) (w : K → ZMod L × ℕ)
    (hq : 8 ≤ q) (hzs : zs.length ≤ q) (hw : ∀ z, (w z).2 ≤ 16*q^2) :
    (entries δ zs w).2 ≤ 32*q^3 := by
  have hsum (xs : List K) : (xs.map (fun z => (w z).2+2)).sum ≤ (16*q^2+2)*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,add_comm (_*xs.length)]
      exact Nat.add_le_add (Nat.add_le_add_right (hw x) _) ih
  simp only [entries,List.map_map]
  apply (Nat.add_le_add (hw _) ((hsum zs).trans (Nat.mul_le_mul_left _ hzs))).trans
  nlinarith [Nat.mul_le_mul_left (q^2) hq]

variable [AddCommGroup T] [AddCommGroup Γ] [DecidableEq X] [DecidableEq J]
  (C : BinaryCircle.Data T Γ X I (ZMod L)) (ts : List T) (gs : List Γ)
  (xs : List X) (is : List I)

/-- The counted list has the same values and order as the ratio decoder. -/
theorem projected_entries (δ : K) (zs : List K) :
    (entries δ zs (observed D φ index js A c mk ι labels C ts gs xs is)).1 =
      RatioReport.entries δ zs (withBias D C φ index ts gs xs is js A c mk ι labels) := by
  rw [entries_eq]
  exact congrArg (RatioReport.entries δ zs)
    (funext (observed_eq D φ index js A c mk ι labels C ts gs xs is))

theorem standard [Fintype T] [Fintype X] [Fintype J] (δ : K) (zs : List K)
    (ht : ∀ t, t ∈ ts) (hx : ∀ x, x ∈ xs) (hj : ∀ j, j ∈ js)
    (hq : 8 ≤ q) (hts : ts.length ≤ 2*q) (hjs : js.length ≤ 2*q)
    (hX : Fintype.card X ≤ q^2+1) (hzs : zs.length ≤ q) (hsize : q ≤ 2^14*n^2) :
    (entries δ zs (observed D φ index js A c mk ι labels C ts gs xs is)).2 ≤ 2^47*n^6 := by
  have h := entries_bound δ zs _ hq hzs
    (observed_bound D φ index js A c mk ι labels C ts gs xs is ht hx hj hq hts hjs hX)
  exact h.trans ((Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hsize 3)).trans_eq (by ring))

end Entries

end BinarySecant.Sample.Cost
