import BinaryCircle.JetRank
import BinaryCircle.JetStar

/-!
# Extracting the plane through a degree-four divisor

Three independent jet rows suffice to compute a plane by cofactors.
The fourth entry of the divisor is used in proving it is the required
plane. The geometric existence statement is kept explicit.
-/

namespace BinaryCircle.Plane

variable {G K : Type*} [Field K] [DecidableEq G] {q : ℕ}

/-- Unordered effective divisor, with all repeated points retained. -/
def four (P Q R S : G) : Multiset G := P ::ₘ Q ::ₘ R ::ₘ {S}

omit [DecidableEq G] in
theorem four_eq (P Q R S : G) : four P Q R S = ({P,Q} + {R,S} : Multiset G) := by
  change P ::ₘ Q ::ₘ R ::ₘ {S} = (P ::ₘ {Q}) + (R ::ₘ {S})
  rw [Multiset.cons_add,Multiset.singleton_add]

namespace Covers

variable (D : Covers G K) (P Q R S : G)

/-- Select the first three conditions, grouping repeated points. -/
def constraints : Row K × Row K × Row K :=
  if P = Q then
    if P = R then (D.row P 0,D.row P 1,D.row P 2)
    else (D.row P 0,D.row P 1,D.row R 0)
  else if P = R then (D.row P 0,D.row P 1,D.row Q 0)
  else if Q = R then (D.row Q 0,D.row Q 1,D.row P 0)
  else (D.row P 0,D.row Q 0,D.row R 0)

theorem constraints_free :
    let r := D.constraints P Q R
    Free r.1 r.2.1 r.2.2 := by
  unfold constraints
  split
  · split
    · exact D.free_triple P
    · exact D.free_double (by assumption)
  split
  · exact D.free_double (by assumption)
  split
  · exact D.free_double (Ne.symm (by assumption))
  exact D.free_distinct (by assumption) (by assumption) (by assumption)

theorem constraints_hit {B : Raw K} (h : D.Vanishes B (four P Q R S)) :
    let r := D.constraints P Q R
    hit B r.1 = 0 ∧ hit B r.2.1 = 0 ∧ hit B r.2.2 = 0 := by
  have h₀ : hit B (D.row P 0) = 0 ∧ hit B (D.row Q 0) = 0 ∧ hit B (D.row R 0) = 0 := by
    refine ⟨h P 0 ?_,h Q 0 ?_,h R 0 ?_⟩ <;>
      simp only [four,Multiset.count_cons,Multiset.count_singleton,
        if_true] <;> omega
  unfold constraints
  split
  · rename_i he
    subst Q
    split
    · rename_i he
      subst R
      refine ⟨h₀.1,h P 1 ?_,h P 2 ?_⟩ <;>
        simp only [four,Multiset.count_cons,Multiset.count_singleton,
          if_true] <;> omega
    exact ⟨h₀.1,h P 1 (by
      simp only [four,Multiset.count_cons,Multiset.count_singleton,if_true]
      omega),h₀.2.2⟩
  split
  · rename_i he
    subst R
    exact ⟨h₀.1,h P 1 (by
      simp only [four,Multiset.count_cons,Multiset.count_singleton,if_true]
      omega),h₀.2.1⟩
  split
  · rename_i he
    subst R
    exact ⟨h₀.2.1,h Q 1 (by
      simp only [four,Multiset.count_cons,Multiset.count_singleton,if_true]
      omega),h₀.1⟩
  exact h₀

/-- The coefficients are computed by four three-by-three minors. -/
def through : Raw K :=
  let r := D.constraints P Q R
  cofactors r.1 r.2.1 r.2.2

theorem through_ne : (D.through P Q R).Nonzero :=
  cofactors_ne (D.constraints_free P Q R)

/-- The computed plane agrees with any nonzero geometric section
having the prescribed zeros, including all multiplicities. -/
theorem through_scale {B : Raw K} (hB : B.Nonzero) (hv : D.Vanishes B (four P Q R S)) :
    ∃ a, a ≠ 0 ∧ D.through P Q R = B.scale a := by
  obtain ⟨h₁,h₂,h₃⟩ := D.constraints_hit P Q R S hv
  exact cofactors_scale (D.constraints_free P Q R) hB h₁ h₂ h₃

theorem through_vanishes
    (hex : ∃ B : Raw K, B.Nonzero ∧ D.Vanishes B (four P Q R S)) :
    D.Vanishes (D.through P Q R) (four P Q R S) := by
  obtain ⟨B,hB,hv⟩ := hex
  obtain ⟨a,_,he⟩ := D.through_scale P Q R S hB hv
  rw [he]
  exact hv.scale a

theorem through_mult [DecidableEq K] {B : Raw K} (hB : B.Nonzero)
    (hv : D.Vanishes B (four P Q R S)) (x : Option K) :
    (D.through P Q R).mult q x = B.mult q x := by
  obtain ⟨a,ha,he⟩ := D.through_scale P Q R S hB hv
  rw [he,Raw.scale_mult _ ha]

variable [CharP K 2]

theorem through_compatible (hp : ∃ m, q = 2^m) (σ : G → G) (hσ : Function.Involutive σ)
    (hcount : ∀ T, (four P Q R S).count (σ T) = (four P Q R S).count T)
    (hL : ∀ T, (D.left.jet (σ T)).UnitMul ((D.right.jet T).conj q).flip)
    (hR : ∀ T, (D.right.jet (σ T)).UnitMul ((D.left.jet T).conj q).flip)
    (hex : ∃ B : Raw K, B.Nonzero ∧ D.Vanishes B (four P Q R S)) :
    (D.through P Q R).Compatible q := by
  have hs := star_vanishes hp σ hσ hcount hL hR (D.through_vanishes P Q R S hex)
  obtain ⟨h₁,h₂,h₃⟩ := D.constraints_hit P Q R S hs
  exact cofactors_compatible (D.constraints_free P Q R) h₁ h₂ h₃

variable [DecidableEq K] [Fintype K]

/-- Normalize the computed plane to a Hermitian form. The proof
arguments carry no coefficients into the computation. -/
def normalized (hp : ∃ m, q = 2^m) (hK : Fintype.card K = q^2)
    (hc : (D.through P Q R).Compatible q) : Form q K :=
  (D.through P Q R).normalize hp hK (D.through_ne P Q R) hc

theorem normalized_mult (hp : ∃ m, q = 2^m) (hK : Fintype.card K = q^2)
    (hc : (D.through P Q R).Compatible q)
    {B : Raw K} (hB : B.Nonzero) (hv : D.Vanishes B (four P Q R S)) (x : Option K) :
    (D.normalized P Q R hp hK hc).mult x = B.mult q x := by
  rw [normalized,Raw.normalize_mult,D.through_mult P Q R S hB hv]

end Covers

end BinaryCircle.Plane
