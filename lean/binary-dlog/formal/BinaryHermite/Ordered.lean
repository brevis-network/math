import BinaryHermite.Execute
import BinaryLog.EliminatePrefix

/-!
# A single field solve for each minimum-degree probe

The auxiliary columns come first, followed by the main polynomial in
increasing degree order. The field solver uses the earliest available
pivot, so any feasible prefix already supports its returned solution.
A shared initial solve and a final interpolation suffice in addition
to the probes counted by the outer bisections.
-/

namespace BinaryHermite.Ordered

open Polynomial Matrix
open BinaryLog.Radix
open BinaryHermite.System

variable {d r Q N n h : ℕ} {K : Type*} [Field K]

def auxCols (d r N : ℕ) : List (Col d r N) :=
  (List.finRange r ×ˢ List.finRange (r*(d-1)+1)).map Sum.inr

def order (d r N : ℕ) : List (Col d r N) :=
  auxCols d r N ++ (List.finRange (N+1)).map Sum.inl

def front (d r N n : ℕ) : List (Col d r N) :=
  auxCols d r N ++ ((List.finRange (N+1)).take (n+1)).map Sum.inl

theorem in_order (i : Col d r N) : i ∈ order d r N := by
  rcases i with i | ⟨j,k⟩
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(j,k),
      List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,rfl⟩))

theorem order_length (d r N : ℕ) : (order d r N).length = N+1+r*(r*(d-1)+1) := by
  simp [order,auxCols,List.length_product,Nat.add_comm]

theorem front_prefix (d r N n : ℕ) : front d r N n <+: order d r N := by
  obtain ⟨t,ht⟩ := (List.take_prefix (n+1) (List.finRange (N+1))).map
    (Sum.inl (β := Aux d r))
  exact ⟨t,by rw [front,order,List.append_assoc,ht]⟩

theorem in_front (i : Fin (N+1)) : Sum.inl i ∈ front d r N n ↔ i.val ≤ n := by
  have ht : i ∈ (List.finRange (N+1)).take (n+1) ↔ i.val ≤ n := by
    rw [List.mem_take_iff_getElem]
    constructor
    · rintro ⟨j,hj,he⟩
      rw [List.getElem_finRange] at he
      have he' : j = i.val := congrArg Fin.val he
      omega
    · intro hi
      refine ⟨i.val,by rw [List.length_finRange]; omega,?_⟩
      rw [List.getElem_finRange]
      exact Fin.ext rfl
  rw [front,List.mem_append,← ht]
  constructor
  · rintro (h | h)
    · obtain ⟨_,_,he⟩ := List.mem_map.mp h
      contradiction
    · obtain ⟨j,hj,he⟩ := List.mem_map.mp h
      exact Sum.inl.inj he ▸ hj
  · exact fun h => Or.inr (List.mem_map.mpr ⟨i,h,rfl⟩)

variable [DecidableEq K] {b : Fin d → K} {zs : List K} {Ω : Finset K} {R : K → K}

def attempt (r : ℕ) (b : Fin d → K) (zs : List K) (R : K → K)
    (N : ℕ) : Col d r N → K :=
  BinaryLog.Eliminate.solve (matrix r N b zs R) (rhs r zs R)
    (rows zs.length r) (order d r N)

def lowest (r : ℕ) (b : Fin d → K) (zs : List K) (R : K → K)
    (N : ℕ) : Fin (N+1) → K :=
  main (attempt r b zs R N)

/-- Largest nonzero coefficient index, with zero for the zero vector. -/
def degreeOf (x : Fin (N+1) → K) : ℕ :=
  Finset.univ.sup fun i => if x i = 0 then 0 else i.val

theorem degreeOf_eq (x : Fin (N+1) → K) : degreeOf x = (polynomial x).natDegree := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro i _
    split
    · omega
    next hi =>
      apply le_of_not_gt
      intro h
      exact hi ((polynomial_coeff x i).symm.trans (coeff_eq_zero_of_natDegree_lt h))
  · apply natDegree_sum_le_of_forall_le
    intro i _
    have h := Finset.le_sup (s := Finset.univ)
      (f := fun j => if x j = 0 then 0 else j.val) (Finset.mem_univ i)
    rw [natDegree_monomial]
    exact h

def degree (r : ℕ) (b : Fin d → K) (zs : List K) (R : K → K) (N : ℕ) : ℕ :=
  degreeOf (lowest r b zs R N)

variable [CharP K 2]

theorem support (hz : ∀ z, z ∈ zs ↔ z ∈ Ω)
    (hn : HasSolution r b Ω R n) (hN : n ≤ N) (i : Fin (N+1)) (hi : n < i.val) :
    lowest r b zs R N i = 0 := by
  obtain ⟨P,⟨A,hA⟩,hp⟩ := hn
  apply BinaryLog.Eliminate.solve_prefix (matrix r N b zs R) (rhs r zs R)
    (rows zs.length r) (order d r N) (front d r N n) in_order (front_prefix ..)
    _ (.inl i) (fun h => hi.not_ge ((in_front _).mp h))
  refine ⟨flatten d r N P A,(matrix_iff hz _).mpr ?_,?_⟩
  · have hP : polynomial (main (flatten d r N P A)) = P :=
      polynomial_of_coeff P (hp.trans hN)
    rw [hP]
    refine ⟨aux_zero _,fun _ hj => aux_degree _ hj,?_⟩
    intro z hmem j hj
    rw [aux_flatten P A hA.first hA.degree ⟨j,hj⟩]
    exact hA.value _ hmem _ hj
  · rintro (k | ⟨j,k⟩) hk
    · have hlt : n < k.val := lt_of_not_ge (fun hh => hk ((in_front _).mpr hh))
      exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt hlt)
    · exact (hk (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(j,k),
        List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,rfl⟩)))).elim

theorem lowest_spec (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) (hn : HasSolution r b Ω R N) :
    Solves r b Ω R (polynomial (lowest r b zs R N)) ∧
    (polynomial (lowest r b zs R N)).natDegree = minDegree r b Ω R := by
  have hs : Solves r b Ω R (polynomial (lowest r b zs R N)) := by
    refine ⟨_,(matrix_iff hz (attempt r b zs R N)).mp ?_⟩
    exact BinaryLog.Eliminate.solve_correct _ _ _ _ mem_rows in_order
      ((consistent_iff hz).mpr hn)
  refine ⟨hs,Nat.le_antisymm ?_ hs.minDegree_le⟩
  have hmin : HasSolution r b Ω R (minDegree r b Ω R) := by
    obtain ⟨P,hP,_⟩ := hn
    exact (minDegree_iff ⟨P,hP⟩).mp le_rfl
  rw [← degreeOf_eq]
  apply Finset.sup_le
  intro i _
  by_cases hle : i.val ≤ minDegree r b Ω R
  · split <;> omega
  · rw [if_pos (support hz hmin hn.min_le i (lt_of_not_ge hle))]
    omega

theorem degree_eq (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) (hn : HasSolution r b Ω R N) :
    degree r b zs R N = minDegree r b Ω R :=
  (degreeOf_eq _).trans (lowest_spec hz hn).2

/-- The initial minimum `m₀` is common to all coordinates. -/
def probe (r Q : ℕ) (b : Fin d → K) (zs : List K) (R : K → K)
    (N m₀ : ℕ) (i : Fin d) : ℕ × ℕ :=
  bisect (fun v => decide (degree r b zs (shift r b R i v) N < m₀+r*v)) 0 Q

def select (r Q : ℕ) (b : Fin d → K) (zs : List K) (R : K → K) (N : ℕ) : Fin d → ℕ :=
  let m₀ := degree r b zs R N
  fun i => (probe r Q b zs R N m₀ i).1

theorem select_eq (hz : ∀ z, z ∈ zs ↔ z ∈ Ω) (i : Fin d)
    (hn : ∀ v ≤ Q, HasSolution r b Ω (shift r b R i v) N) :
    select r Q b zs R N i = pick r Q b Ω R i := by
  have h0 := hn 0 (Nat.zero_le _)
  rw [shift_zero] at h0
  unfold select probe pick firstDrop
  apply congrArg Prod.fst
  apply bisect_congr
  intro v hv
  simp only [degree_eq hz (hn v (by omega)),shift_zero,degree_eq hz h0]

/-- One initial solve, one solve per tested midpoint, and one final solve. -/
def solveCount (r Q : ℕ) (b : Fin d → K) (zs : List K) (R : K → K) (N : ℕ) : ℕ :=
  let m₀ := degree r b zs R N
  2 + ∑ i, (probe r Q b zs R N m₀ i).2

omit [CharP K 2] in
theorem solveCount_bound (r Q : ℕ) (b : Fin d → K) (zs : List K) (R : K → K) (N : ℕ) :
    solveCount r Q b zs R N ≤ 2 + d*(Q.log2+1) := by
  let m₀ := degree r b zs R N
  apply Nat.add_le_add le_rfl
  have h := Finset.sum_le_card_nsmul Finset.univ
    (fun i => (probe r Q b zs R N m₀ i).2) (Q.log2+1)
    (fun i _ => bisect_probes _ _ _ Nat.lt_log2_self)
  simpa only [Finset.card_univ,Fintype.card_fin,smul_eq_mul] using h

/-- End-to-end recovery with a single elimination for each probed table. -/
def run (d r Q : ℕ) (zs : List K) (β : K) (R : K → K) : ℕ :=
  let q := r*Q
  let b := Power.orbit q d β
  let v := select r Q b zs R (d*q)
  let t := Carry.t q r Q v
  let a := lowest r b zs (adjust β R t) (d*q)
  (pack q (readCoeffs b a) + (q^d-1-t)) % (q^d-1)

theorem run_correct {μ : Finset K} {η c β : K}
    (p : Size d r Q h) (M : UnitsAt (r*Q) μ)
    (hη : η=0 ∨ η=1) (hc : c^(r*Q)=c) (hβ : β^((r*Q)^d)=β)
    (hi : Function.Injective (Power.orbit (r*Q) d β))
    (hz : ∀ z, z ∈ zs ↔ z ∈ Mask.omega (r*Q) μ η c) :
    Normalize.RecoverSpec (Mask.omega (r*Q) μ η c) β ((r*Q)^d-1)
      (run d r Q zs β) := by
  intro x hx u hu R hR
  let Ω := Mask.omega (r*Q) μ η c
  let b := Power.orbit (r*Q) d β
  let t := Carry.t (r*Q) r Q (pick r Q b Ω R)
  have hΩ : Ω ⊆ μ := (Mask.omega_spec p M hη hc).1
  have hev : ∀ z ∈ Ω, R z = Power.table β u x z := hR
  have hv : select r Q b zs R (d*(r*Q)) = pick r Q b Ω R :=
    funext fun i => select_eq hz i fun v _ =>
      Recovery.probe_feasible p M hΩ hβ hi hev i v
  have hm := lowest_spec hz (Recovery.final_feasible p M hΩ hβ hi hev t)
  dsimp only [run]
  rw [hv]
  exact Recovery.finish_coeffs p M hη hc hβ hi hx hu hev hm.1 hm.2.le _
    (fun j => (polynomial_coeff _ j).symm)

end BinaryHermite.Ordered
