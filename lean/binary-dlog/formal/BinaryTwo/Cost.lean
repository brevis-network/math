import BinaryTwo.Fast

/-!
# Arithmetic budget of the two cached interpolations

The accounting uses field operations and table accesses as primitives.
Lists hold evaluated entries, scores, and coefficient vectors. A score
is formed once and reused across all coordinates of its column. Index
lookups in a list can take a linear scan, so a field operation bound is
separate from the number of index comparisons in a concrete implementation.

The dependence on the number of roots in the synthetic division stage is
additive to the polynomial degree. Each actual zero remainder consumes one
unit of the total multiplicity of the polynomial.
-/

namespace BinaryTwo.Cost

open Polynomial Finset BinaryLog.Eliminate

variable {K : Type*} [Field K] [DecidableEq K] {n d s q : ℕ}

section Rows

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Elimination maintains exactly the original number of stored columns. -/
theorem run_length (cs : List I) (rs : List (Column I K)) :
    (Cached.run cs rs).length = cs.length := by
  induction rs with
  | nil => simp [Cached.run,standard]
  | cons r rs ih => simp [Cached.run,Cached.step,Cached.scores,ih]

theorem stored_length (cs : List I) (rs : List (Column I K)) :
    ∀ v ∈ Cached.run cs rs, v.entries.length = cs.length := by
  cases rs with
  | nil => simp [Cached.run,standard,save]
  | cons r rs =>
    intro v hv
    rw [Cached.run,Cached.step] at hv
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    exact List.length_map _

/-- Number of scores computed at the row steps. The expression is
an instrument for the proof, not an extra run of the solver. -/
def rowScores (cs : List I) : List (Column I K) → ℕ
  | [] => 0
  | r :: rs => (Cached.scores r.read (Cached.run cs rs)).length + rowScores cs rs

theorem rowScores_eq (cs : List I) (rs : List (Column I K)) :
    rowScores cs rs = rs.length * cs.length := by
  induction rs with
  | nil => simp [rowScores]
  | cons r rs ih =>
    rw [rowScores,Cached.scores,List.length_map,run_length,ih,List.length_cons,
      Nat.succ_mul, Nat.add_comm]

end Rows

/-- Include the final normalization score for each augmented column. -/
def scoreCount (d s : ℕ) (zs : List K) (R : K → K) : ℕ :=
  rowScores (Cached.augmentedCols d s) (Cached.matrixRows d s zs R) +
    (Cached.scores (Pi.single none 1) (Cached.columns d s zs R)).length

theorem scoreCount_eq (d s : ℕ) (zs : List K) (R : K → K) :
    scoreCount d s zs R = (zs.length+2)*(2*(d*s+1)+1) := by
  rw [scoreCount,rowScores_eq,Cached.scores,List.length_map,Cached.columns,run_length,
    Cached.augmented_length,Cached.matrixRows,List.length_map,Cached.parameters_length]
  ring

theorem two_scoreCount (d s : ℕ) (zs : List K) (R R' : K → K) :
    scoreCount d s zs R + scoreCount d s zs R' =
      2*(zs.length+2)*(2*(d*s+1)+1) := by
  rw [scoreCount_eq,scoreCount_eq]
  ring

section Reads

/-- Count executions of the synthetic division pass, including the
last pass that returns a nonzero remainder. -/
def passes (ξ : K) : ℕ → List K → ℕ
  | 0, _ => 0
  | n+1, cs =>
    let z := Synthetic.divide ξ cs
    1 + if z.1 = 0 then passes ξ n z.2 else 0

theorem passes_le (ξ : K) (n : ℕ) (cs : List K) :
    passes ξ n cs ≤ Synthetic.count ξ n cs + 1 := by
  induction n generalizing cs with
  | zero => simp [passes,Synthetic.count]
  | succ n ih =>
    rw [passes,Synthetic.count]
    split
    · have := ih (Synthetic.divide ξ cs).2
      omega
    · omega

/-- The root multiset accounts for all successful divisions. -/
theorem order_sum (P : K[X]) (ξ : Fin d → K) (hi : Function.Injective ξ) :
    ∑ i, P.rootMultiplicity (ξ i) ≤ P.natDegree := by
  let U := Finset.univ.image ξ
  calc
    _ = ∑ x ∈ U, P.roots.count x := by
      rw [Finset.sum_image hi.injOn]
      simp only [Polynomial.count_roots]
    _ ≤ ∑ x ∈ U ∪ P.roots.toFinset, P.roots.count x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => Nat.zero_le _)
    _ = P.roots.card := Multiset.sum_count_eq_card
      (fun x hx => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx))
    _ ≤ P.natDegree := Polynomial.card_roots' P

theorem passes_sum (v : Fin (n+1) → K) (hn : BinaryHermite.polynomial v ≠ 0)
    (ξ : Fin d → K) (hi : Function.Injective ξ) :
    ∑ i, passes (ξ i) n (List.ofFn v) ≤ n+d := by
  calc
    _ ≤ ∑ i, ((BinaryHermite.polynomial v).rootMultiplicity (ξ i) + 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Synthetic.read_eq v _ hn]
      exact passes_le _ _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul,mul_one]
      exact Nat.add_le_add_right
        ((order_sum _ ξ hi).trans (BinaryHermite.polynomial_degree v)) _

/-- One pair at the two sets of known roots. -/
def pairPasses (p : Pair d s K) (b : Fin d → K) : ℕ :=
  (∑ i, passes (-(b i ^ s)⁻¹) (d*s) (List.ofFn p.1)) +
  (∑ i, passes (-(b i)⁻¹) (d*s) (List.ofFn p.2))

theorem pairPasses_le (p : Pair d s K) (b : Fin d → K)
    (hi : Function.Injective b) (hi' : Function.Injective fun i => b i ^ s)
    (hD : (toPoly p).1 ≠ 0) (hA : (toPoly p).2 ≠ 0) :
    pairPasses p b ≤ 2*(d*s+d) := by
  rw [two_mul]
  exact Nat.add_le_add
    (passes_sum p.1 hD _ (neg_injective.comp (inv_injective.comp hi')))
    (passes_sum p.2 hA _ (neg_injective.comp (inv_injective.comp hi)))

/-- Total passes on a materialized list. -/
def listPasses (l : List (Pair d s K)) (b : Fin d → K) : ℕ :=
  (l.map fun p => pairPasses p b).sum

theorem listPasses_le {Ω : Finset K} {R : K → K} (l : List (Pair d s K)) (b : Fin d → K)
    (hi : Function.Injective b) (hi' : Function.Injective fun i => b i ^ s)
    (hl : ∀ p ∈ l, Fits d s Ω R (toPoly p).1 (toPoly p).2)
    (hc : d*s < Ω.card) (hz : ∀ z ∈ Ω, z^(s*s)=z) :
    listPasses l b ≤ l.length * (2*(d*s+d)) := by
  have h := List.sum_le_card_nsmul (l.map fun p => pairPasses p b) (2*(d*s+d)) (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact pairPasses_le p b hi hi' (hl p hp).left_ne ((hl p hp).right_ne hc hz))
  rw [List.length_map,smul_eq_mul] at h
  exact h

theorem both_passes {Ω : Finset K} {R R' : K → K} {zs : List K} (_h : Size d s)
    (b : Fin d → K) (hi : Function.Injective b) (hi' : Function.Injective fun i => b i ^ s)
    (hcover : ∀ z, z ∈ zs ↔ z ∈ Ω) (hc : d*s < Ω.card) (hz : ∀ z ∈ Ω, z^(s*s)=z)
    (he : ∃ D A, Fits d s Ω R D A) (he' : ∃ D A, Fits d s Ω R' D A) :
    pairPasses (Cached.fit d s zs R) b + listPasses (Cached.family d s zs R') b ≤
      (2*(d*s+1)+3) * (2*(d*s+d)) := by
  have hf := Cached.fit_spec hcover he
  have hs := (Cached.family_spec hcover he').1
  have h₁ := pairPasses_le _ b hi hi' hf.left_ne (hf.right_ne hc hz)
  have h₂ := listPasses_le _ b hi hi' hs hc hz
  rw [Cached.family_length] at h₂
  apply (Nat.add_le_add h₁ h₂).trans
  exact le_of_eq (by ring)

end Reads

/-- In the degree-minimizing variant only the two particular solutions
are read. This bound is independent of the rank of the second matrix. -/
theorem direct_passes {Ω : Finset K} {R R' : K → K} {zs : List K}
    (b : Fin d → K) (hi : Function.Injective b) (hi' : Function.Injective fun i => b i ^ s)
    (hcover : ∀ z, z ∈ zs ↔ z ∈ Ω) (hc : d*s < Ω.card) (hz : ∀ z ∈ Ω, z^(s*s)=z)
    (he : ∃ D A, Fits d s Ω R D A) (he' : ∃ D A, Fits d s Ω R' D A) :
    pairPasses (Cached.fit d s zs R) b + pairPasses (Cached.fit d s zs R') b ≤
      4*(d*s+d) := by
  have hf := Cached.fit_spec hcover he
  have hg := Cached.fit_spec hcover he'
  have h₁ := pairPasses_le _ b hi hi' hf.left_ne (hf.right_ne hc hz)
  have h₂ := pairPasses_le _ b hi hi' hg.left_ne (hg.right_ne hc hz)
  omega

/-- Augmented column count, including the normalization scalar. -/
def width (d s : ℕ) := 2*(d*s+1)+1

/-- The larger of the two order-reading workloads. -/
def totalPasses (d s : ℕ) := (width d s+2) * (2*(d*s+d))

/-- Conservative field-operation schedule for both matrices. Each
augmented column needs one length-c score and one length-c update,
with room for the pivot scan, normalization and affine translation.
The row construction permits ordinary powering up to the degree cap.
Large powers use the separately verified binary loop. -/
def arithmetic (d s z : ℕ) :=
  let n := d*s
  let c := width d s
  let r := z+1
  let linear := 16*(r+1)*c*c
  let rows := 2*r*c*(c+2)
  let powers := (2*r+d)*(4*n+s+4)
  let roots := (c+2)*d*(s+6)
  let divisions := totalPasses d s * (2*(n+1)+1)
  linear + rows + powers + roots + divisions

/-- Storage in coefficient slots. The two eliminations are sequential,
and old columns are released after clearing the next row. -/
def storage (d s z : ℕ) :=
  let c := width d s
  let r := z+1
  4*r*c + 8*c*c + 8*(r+c+d+1)

/-- A coarse budget for the additional comparisons if all saved
coordinates are located by scanning lists. -/
def listComparisons (d s z : ℕ) := (width d s + z + 1) * arithmetic d s z

theorem dimensions (p : Size d s) :
    1 ≤ s*s ∧ d ≤ d*s ∧ d*s ≤ s*s ∧ s ≤ s*s ∧ width d s + 2 ≤ s*s := by
  have hd := p.hd
  have hs := p.hs
  have h₁ := Nat.le_mul_of_pos_right d (by omega : 0 < s)
  have h₂ := Nat.le_mul_of_pos_right s (by omega : 0 < s)
  have h₃ : 8*d*s ≤ s*s := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_assoc] at h₃
  unfold width
  omega

theorem pass_bound (p : Size d s) : totalPasses d s ≤ 4*(s*s)^2 := by
  obtain ⟨_,h₁,h₂,_,hw⟩ := dimensions p
  unfold totalPasses
  calc
    _ ≤ (s*s)*(4*(s*s)) := Nat.mul_le_mul hw (by omega)
    _ = _ := by ring

theorem arithmetic_bound (p : Size d s) {z : ℕ} (hz : z+1 ≤ s*s) :
    arithmetic d s z ≤ 96*(s*s)^3 := by
  obtain ⟨hpos,hd,hn,hs,hw⟩ := dimensions p
  have hc : width d s ≤ s*s := by omega
  have hq : s*s ≤ (s*s)^2 := Nat.le_self_pow (by decide) _
  have h₂ : (s*s)^2 ≤ (s*s)^3 := Nat.pow_le_pow_right hpos (by decide)
  have hlin : 16*(z+1+1)*width d s*width d s ≤ 32*(s*s)^3 := by
    calc
      _ ≤ 16*(2*(s*s))*(s*s)*(s*s) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hc) hc
      _ = _ := by ring
  have hrow : 2*(z+1)*width d s*(width d s+2) ≤ 2*(s*s)^3 := by
    calc
      _ ≤ 2*(s*s)*(s*s)*(s*s) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hz) hc) hw
      _ = _ := by ring
  have hpow : (2*(z+1)+d)*(4*(d*s)+s+4) ≤ 27*(s*s)^2 := by
    calc
      _ ≤ (3*(s*s))*(9*(s*s)) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hroot : (width d s+2)*d*(s+6) ≤ 7*(s*s)^3 := by
    calc
      _ ≤ (s*s)*(s*s)*(7*(s*s)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hw (by omega)) (by omega)
      _ = _ := by ring
  have hdiv : totalPasses d s * (2*(d*s+1)+1) ≤ 4*(s*s)^3 := by
    calc
      _ ≤ 4*(s*s)^2*(s*s) := Nat.mul_le_mul (pass_bound p) hc
      _ = _ := by ring
  unfold arithmetic
  dsimp only
  omega

theorem storage_bound (p : Size d s) {z : ℕ} (hz : z+1 ≤ s*s) :
    storage d s z ≤ 44*(s*s)^2 := by
  obtain ⟨hpos,hd,hn,_,hw⟩ := dimensions p
  have hc : width d s ≤ s*s := by omega
  have hq : s*s ≤ (s*s)^2 := Nat.le_self_pow (by decide) _
  have h₁ := Nat.mul_le_mul hz hc
  have h₂ := Nat.mul_le_mul hc hc
  rw [← sq (s*s)] at h₁ h₂
  unfold storage
  dsimp only
  rw [Nat.mul_assoc 4, Nat.mul_assoc 8 (width d s)]
  omega

theorem listComparisons_bound (p : Size d s) {z : ℕ} (hz : z+1 ≤ s*s) :
    listComparisons d s z ≤ 192*(s*s)^4 := by
  have hw := (dimensions p).2.2.2.2
  calc
    _ ≤ 2*(s*s)*(96*(s*s)^3) := Nat.mul_le_mul (by omega) (arithmetic_bound p hz)
    _ = _ := by ring

end BinaryTwo.Cost
