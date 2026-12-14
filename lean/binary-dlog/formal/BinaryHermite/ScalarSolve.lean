import BinaryHermite.Normalize
import BinaryHermite.Scalars
import BinaryKummer.FamilyModel
import BinaryLog.PrimePowerCost

/-!
# Projected logarithms for a square-field power decoder

Any decoder recovering exponents up to a common multiplier can use this
procedure. All auxiliary factorizations come from the small-prime bound.
The certificate is checked before applying the decoder. Rejection is
different from a successful negative discrete-logarithm result.
-/

namespace BinaryHermite.Scalars

open BinaryLog BinaryKummer BinaryHecke.Parameters

variable {n a q d C : ℕ} {K G E : Type*} [Field K] {Ω : Finset K} {α : K}
  {recover : (K → K) → ℕ}

section Lists

variable [DecidableEq K]

/-- Convert a supplied list to sample indices without enumerating K. -/
def indices (Ω : Finset K) (zs : List K) : List Ω :=
  zs.filterMap fun z => if h : z ∈ Ω then some ⟨z,h⟩ else none

omit [Field K] in
theorem indices_cover {zs : List K} (h : ∀ z ∈ Ω, z ∈ zs) (i : Ω) :
    i ∈ indices Ω zs :=
  List.mem_filterMap.mpr ⟨i.val,h i.val i.property,by rw [dif_pos i.property]⟩

omit [Field K] in
theorem indices_length (Ω : Finset K) (zs : List K) : (indices Ω zs).length ≤ zs.length :=
  List.length_filterMap_le _ _

/-- The entire large-component verification. -/
def verify (_s : Scalars n a q d C) (Ω : Finset K) (α : K)
    (sample : K → E) (log : E → ZMod (remaining n q C)) (zs : List K) : Bool :=
  Normalize.verify Ω α (norm n q d) (smooth n q C) (remaining n q C)
    (Normalize.large Ω sample log) (indices Ω zs)

/-- The computation after the projected logarithms have been checked. -/
def solve (s : Scalars n a q d C) (Ω : Finset K) (α : K) (recover : (K → K) → ℕ)
    (sample : K → E) (log : E → ZMod (remaining n q C)) (zs : List K)
    (x y : K) : Option ℕ :=
  Normalize.solve Ω α recover (norm n q d) s.strip_disjoint
    (Normalize.large Ω sample log) s.factors (indices Ω zs) x y

/-- The outer option indicates rejection of the supplied logarithms. -/
def run (s : Scalars n a q d C) (Ω : Finset K) (α : K) (recover : (K → K) → ℕ)
    (sample : K → E) (log : E → ZMod (remaining n q C)) (zs : List K)
    (x y : K) : Option (Option ℕ) :=
  if s.verify Ω α sample log zs then some (s.solve Ω α recover sample log zs x y) else none

theorem run_none (s : Scalars n a q d C) (Ω : Finset K) (α : K) (recover : (K → K) → ℕ)
    (sample : K → E) (log : E → ZMod (remaining n q C)) (zs : List K) (x y : K) :
    s.run Ω α recover sample log zs x y = none ↔ s.verify Ω α sample log zs = false := by
  unfold run
  split <;> simp_all

theorem run_some (s : Scalars n a q d C) (Ω : Finset K) (α : K) (recover : (K → K) → ℕ)
    (sample : K → E) (log : E → ZMod (remaining n q C)) (zs : List K) (x y : K)
    (answer : Option ℕ) :
    s.run Ω α recover sample log zs x y = some answer ↔
      s.verify Ω α sample log zs = true ∧ s.solve Ω α recover sample log zs x y = answer := by
  unfold run
  split <;> simp_all

theorem comparisons (s : Scalars n a q d C) (Ω : Finset K) (α : K) (zs : List K) :
    let is := indices Ω zs
    let A := Normalize.bases Ω α (norm n q d)
    (is.map fun i => (PrimePower.measuredTable A (smooth n q C * remaining n q C)
      (smooth n q C) s.factors is i).2).sum ≤ zs.length * (n*(zs.length+q^C)) := by
  intro is A
  have hs : smooth n q C < 2^n := (Nat.div_le_self _ _).trans_lt (Good.M_lt n)
  have hb (p : ℕ) (hp : p.Prime) (hd : p ∣ smooth n q C) : p ≤ q^C := s.small_prime hp hd
  have hl : is.length ≤ zs.length := indices_length Ω zs
  exact (PrimePower.measuredTable_total A _ s.factors hs hb is is).trans
    (Nat.mul_le_mul hl (Nat.mul_le_mul_left _ (Nat.add_le_add_right hl _)))

end Lists

variable [Fintype K] [Field G] [Fintype G]

theorem projection_exists (s : Scalars n a q d C) (hK : Fintype.card K = q^d) :
    Nonempty (Projection K (q^d-1) (remaining n q C)) :=
  Projection.exists_of_card (by rw [hK]) s.full_order_dvd

theorem input_embedding [CharP G 2] [CharP K 2] (s : Scalars n a q d C)
    (hK : Fintype.card K = q^d) (hG : Fintype.card G = 2^n) : Nonempty (G →+* K) :=
  Family.binary_embedding s.binary_degree_dvd hG (by rw [hK,s.q_power,pow_mul 2 (2*a)])

theorem primitive (s : Scalars n a q d C)
    (hrec : Normalize.RecoverSpec Ω α⁻¹ (q^d-1) recover) (hα : α ≠ 0)
    (hn : ∀ z ∈ Ω, α+z ≠ 0) (hK : Fintype.card K = q^d)
    (W : Projection K (q^d-1) (remaining n q C))
    (sample : K → E) (log : E → ZMod (remaining n q C))
    (ht : ∃ t : ZMod (remaining n q C), IsUnit t ∧
      ∀ z ∈ Ω, log (sample z) = t * W.log (α+z)) :
    Presentation.Primitive (fun i : Ω => log (sample i.val)) :=
  Normalize.large_primitive hrec hα hn (by rw [hK])
    (show 0 < smooth n q C * remaining n q C by rw [s.smooth_mul]; exact s.M_pos)
    s.norm_pos (by rw [s.smooth_mul,s.norm_mul]) W sample log ht

variable [DecidableEq K]

/-- Acceptance is enough for correctness, regardless of how the
untrusted sample table was computed. -/
theorem run_correct (s : Scalars n a q d C)
    (hrec : Normalize.RecoverSpec Ω α⁻¹ (q^d-1) recover) (hα : α ≠ 0)
    (hn : ∀ z ∈ Ω, α+z ≠ 0) (hK : Fintype.card K = q^d)
    (sample : K → E) (log : E → ZMod (remaining n q C))
    (zs : List K) (cover : ∀ z ∈ Ω, z ∈ zs)
    (hG : Fintype.card G = 2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
    (answer : Option ℕ) (ha : s.run Ω α recover sample log zs (f x) (f y) = some answer) :
    Correct x y answer := by
  obtain ⟨hv,he⟩ := (run_some _ _ _ _ _ _ _ _ _ _).mp ha
  rw [← he]
  exact Normalize.solve_verified hrec hα hn (by rw [hK]) s.smooth_mul s.strip_disjoint
    s.norm_pos s.norm_mul _ s.factors _ (indices_cover cover) hv (by rw [hG]) f x y hx hy

/-- A single unit rescaling of the true coordinates always passes. -/
theorem run_relative (s : Scalars n a q d C)
    (hrec : Normalize.RecoverSpec Ω α⁻¹ (q^d-1) recover) (hα : α ≠ 0)
    (hn : ∀ z ∈ Ω, α+z ≠ 0) (hK : Fintype.card K = q^d)
    (W : Projection K (q^d-1) (remaining n q C))
    (sample : K → E) (log : E → ZMod (remaining n q C))
    (ht : ∃ t : ZMod (remaining n q C), IsUnit t ∧
      ∀ z ∈ Ω, log (sample z) = t * W.log (α+z))
    (zs : List K) (cover : ∀ z ∈ Ω, z ∈ zs)
    (hG : Fintype.card G = 2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ answer, s.run Ω α recover sample log zs (f x) (f y) = some answer ∧
      Correct x y answer := by
  obtain ⟨hv,hc⟩ := Normalize.solve_relative hrec hα hn (by rw [hK]) s.smooth_mul
    s.strip_disjoint s.norm_pos s.norm_mul W sample log ht s.factors _
    (indices_cover cover) (by rw [hG]) f x y hx hy
  exact ⟨_,(run_some _ _ _ _ _ _ _ _ _ _).mpr ⟨hv,rfl⟩,hc⟩

/-- A correct relative table can be certified before input elements
or even the input presentation have been chosen. -/
theorem verify_relative (s : Scalars n a q d C)
    (hrec : Normalize.RecoverSpec Ω α⁻¹ (q^d-1) recover) (hα : α ≠ 0)
    (hn : ∀ z ∈ Ω, α+z ≠ 0) (hK : Fintype.card K = q^d)
    (W : Projection K (q^d-1) (remaining n q C))
    (sample : K → E) (log : E → ZMod (remaining n q C))
    (ht : ∃ t : ZMod (remaining n q C), IsUnit t ∧
      ∀ z ∈ Ω, log (sample z) = t * W.log (α+z))
    (zs : List K) (cover : ∀ z ∈ Ω, z ∈ zs) :
    s.verify Ω α sample log zs = true := by
  have hM : 0 < smooth n q C * remaining n q C := by rw [s.smooth_mul]; exact s.M_pos
  have hB : norm n q d * (smooth n q C * remaining n q C) = q^d-1 := by
    rw [s.smooth_mul,s.norm_mul]
  exact (Normalize.verify_iff hrec.separates hα (Normalize.periods hn (by rw [hK]))
    hM s.norm_pos hB _ _ (indices_cover cover)).mpr
    (Normalize.large_spec W sample log hn hM hB ht)

end BinaryHermite.Scalars
