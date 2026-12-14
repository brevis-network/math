import BinaryHecke.Elliptic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Abel

/-!
# Frobenius on a cyclic quotient and on its two marked fibres

The hypotheses use the point group and Frobenius interface of
"BinaryHecke.Elliptic". We do not assume that the entire group of
rational points is cyclic. The quoted finite-field group structure supplies
two invariant factors and an element of order the larger factor.
-/

namespace BinaryHecke.LangGeometry

open BinaryHecke.Elliptic

variable {q d n : ℕ} {E E' K : Type*} [AddCommGroup E] [AddCommGroup E'] [Field K]

/-- The larger of two invariant factors contains d when the group cardinality
is divisible by d squared. The resulting point is still Frobenius fixed. -/
theorem point_of_order {a b : ℕ} (hd : 0 < d) (hb : 0 < b)
    (hab : a ∣ b) (hm : d^2 ∣ a*b)
    (π : E →+ E) (G : E) (hG : addOrderOf G = b) (hfix : π G = G) :
    ∃ Q : E, addOrderOf Q = d ∧ π Q = Q := by
  have hdb : d ∣ b := by
    apply (Nat.pow_dvd_pow_iff (show (2:ℕ) ≠ 0 by decide)).mp
    apply hm.trans
    rw [sq]
    exact Nat.mul_dvd_mul hab (dvd_refl b)
  refine ⟨(b/d) • G, ?_, by rw [map_nsmul,hfix]⟩
  have hdiv : b/d ∣ addOrderOf G := by rw [hG]; exact Nat.div_dvd_of_dvd hdb
  have hn : b/d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hb hdb) hd).ne'
  rw [addOrderOf_nsmul_of_dvd hn hdiv,hG,Nat.div_div_self hdb hb.ne']

/-- Frobenius on the quadratic twist, in the original geometric coordinates. -/
def twist (π : E →+ E) (Z : E) := -(π Z)

theorem twist_even (π : E →+ E) (b : ℕ) :
    (twist π)^[2*b] = (⇑π)^[2*b] := by
  have h : (twist π)^[2] = (⇑π)^[2] := by
    funext Z
    simp [twist, Function.iterate_succ_apply']
  rw [Function.iterate_mul, Function.iterate_mul, h]

theorem anti_square (π : E →+ E) {Z : E} (h : π Z = -Z) :
    twist π Z = Z ∧ (⇑π)^[2] Z = Z := by
  simp [twist,Function.iterate_succ_apply',h]

private theorem iter_add (π : E →+ E) (b : ℕ) (X Y : E) :
    (⇑π)^[b] (X + Y) = (⇑π)^[b] X + (⇑π)^[b] Y := by
  induction b with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, map_add]

private theorem iter_neg (π : E →+ E) (b : ℕ) (X : E) :
    (⇑π)^[b] (-X) = - (⇑π)^[b] X := by
  induction b with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, map_neg]

private theorem iter_shift (π : E →+ E) {Z R : E} {b : ℕ}
    (hR : π R = R) (hZ : (⇑π)^[b] Z = Z + R) (r : ℕ) :
    (⇑π)^[b*r] Z = Z + r • R := by
  induction r with
  | zero => simp
  | succ i ih =>
    have hh : (⇑π)^[b] (i • R) = i • R :=
      Function.iterate_fixed (by rw [map_nsmul,hR]) b
    rw [Nat.mul_succ,add_comm (b*i) b,
      Function.iterate_add_apply,ih,iter_add,hZ,hh,succ_nsmul]
    abel

section Quotient

variable {D : Data q d E K} (U : Quotient D E')

theorem fibre_translation {Z : E} {b : ℕ}
    (hv : (⇑U.π')^[b] (U.φ Z) = U.φ Z) :
    ∃ i : Fin d, (⇑D.π)^[b] Z = Z + i.val • D.Q := by
  have hcomm : Function.Semiconj U.φ D.π U.π' := fun Y => (U.comm Y).symm
  have he : U.φ ((⇑D.π)^[b] Z - Z) = 0 := by
    rw [map_sub,hcomm.iterate_right b Z,hv,sub_self]
  obtain ⟨j,hj⟩ := (U.kernel _).mp he
  have hd : 0 < d := lt_trans (by decide) D.large
  have hmod : (j % d) • D.Q = j • D.Q := by
    apply nsmul_eq_nsmul_iff_modEq.mpr
    rw [D.order]
    exact Nat.mod_mod _ _
  refine ⟨⟨j % d,Nat.mod_lt j hd⟩,?_⟩
  rw [hmod, ← hj]
  abel

/-- The lift of a point rational over the b-th extension is rational over
the bd-th extension. This does not enumerate the extension field. -/
theorem fibre_extension_bound {Z : E} {b : ℕ}
    (hv : (⇑U.π')^[b] (U.φ Z) = U.φ Z) :
    (⇑D.π)^[b*d] Z = Z := by
  obtain ⟨j,hj⟩ := fibre_translation U hv
  have hQ : D.π (j.val • D.Q) = j.val • D.Q := by rw [map_nsmul,D.fixed]
  have hz : d • D.Q = 0 := by simpa only [D.order] using addOrderOf_nsmul_eq_zero D.Q
  rw [iter_shift _ hQ hj, ← mul_nsmul, mul_comm, mul_nsmul,hz,smul_zero,add_zero]

theorem even_translation {Z : E} {b : ℕ}
    (hv : (twist U.π')^[2*b] (U.φ Z) = U.φ Z) :
    ∃ i : Fin d, (twist D.π)^[2*b] Z - Z = i.val • D.Q := by
  rw [twist_even] at hv
  obtain ⟨i,hi⟩ := fibre_translation U hv
  exact ⟨i,by rw [twist_even,hi,add_sub_cancel_left]⟩

/-- The lift of a rational point of the twist has a distinguished reflection,
with square fixing the lifting point over the quadratic constants. -/
theorem anti_image {Z : E} (h : D.π Z = -Z) :
    twist U.π' (U.φ Z) = U.φ Z ∧ (twist D.π)^[2] Z = Z := by
  constructor
  · rw [twist,U.comm,h,map_neg,neg_neg]
  · exact Function.iterate_fixed (anti_square _ h).1 _

theorem marked_fixed (j : ℕ) :
    twist U.π' (j • U.A) = -(j • U.A) := by
  rw [twist,map_nsmul,U.fixed_A]

theorem marked_ne_neg {i j : ℕ} (h : 0 < i+j) (h' : i+j < d) :
    i • U.A ≠ -(j • U.A) := by
  intro he
  have hz : (i+j) • U.A = 0 := by rw [add_nsmul,he,neg_add_cancel]
  exact h'.not_ge (Nat.le_of_dvd h (U.divides_of_nsmul hz))

theorem marked_period_two {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) (hd : 8 ≤ d) :
    (twist U.π')^[2] (j • U.A) = j • U.A ∧
    twist U.π' (j • U.A) ≠ j • U.A := by
  constructor
  · rw [show 2 = 2*1 by decide,twist_even]
    simp [Function.iterate_succ_apply',U.fixed_A]
  · rw [marked_fixed U]
    exact (marked_ne_neg U (i:=j) (j:=j) (by omega) (by omega)).symm

def pair (j : ℕ) : Set E' := {j • U.A, -(j • U.A)}

/-- The three marked pairs give distinct closed points. -/
theorem pair_separation {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3)
    (hj : 1 ≤ j) (hj' : j ≤ 3) (hd : 8 ≤ d) (h : i ≠ j) :
    Disjoint (pair U i) (pair U j) := by
  have hdiff : i • U.A ≠ j • U.A := by
    intro he
    have hm := (nsmul_eq_nsmul_iff_modEq.mp he).of_dvd U.divides_order
    exact h (hm.eq_of_lt_of_lt (by omega) (by omega))
  have hsign : i • U.A ≠ -(j • U.A) := marked_ne_neg U (by omega) (by omega)
  rw [Set.disjoint_left]
  intro z hx hy
  simp only [pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with hy|hy
  · exact hdiff hy
  · exact hsign hy
  · exact hsign (by simpa using congrArg Neg.neg hy)
  · exact hdiff (neg_injective hy)

/-- At either even step the difference is independent of the representative
of the fibre. In particular the marked pair D_j contributes 2jQ. -/
theorem marked_translation {Z : E} {j : ℕ} (hz : U.φ Z = j • U.A) :
    (twist D.π)^[2] Z - Z = (2*j) • D.Q := by
  have hker : U.φ (Z - j • D.P) = 0 := by
    rw [map_sub,map_nsmul,hz,Quotient.A,sub_self]
  obtain ⟨m,hm⟩ := (U.kernel _).mp hker
  have hform : Z = j • D.P + m • D.Q := by rw [← hm]; abel
  have hstep : D.π Z = Z + j • D.Q := by
    rw [hform,map_add,map_nsmul,map_nsmul,D.lang,D.fixed,nsmul_add]
    abel
  change twist D.π (twist D.π Z) - Z = _
  rw [twist,twist,map_neg,neg_neg,hstep,map_add,hstep,map_nsmul,D.fixed,
    add_assoc,add_sub_cancel_left]
  rw [mul_nsmul, two_nsmul,smul_add]

/-- At a marked point the old trace has the two required exponents. -/
theorem marked_trace {R : Type*} [CommRing R] (γ : E → R) (u v : R)
    (hplus : ∀ j : ℕ, γ (j • D.Q) = u^j)
    (hminus : ∀ j : ℕ, γ (-(j • D.Q)) = v^j)
    {Z : E} {j : ℕ} (hz : U.φ Z = j • U.A) :
    γ ((twist D.π)^[2] Z - Z) + γ (-((twist D.π)^[2] Z - Z)) =
      u^(2*j) + v^(2*j) := by
  rw [marked_translation U hz, hplus,hminus]

/-- Each geometric lift of an ordinary degree-one point of the twist is
fixed over the quadratic constants, even if it is not itself rational. -/
theorem square_on_twist_fibre {Z : E} (hz : twist U.π' (U.φ Z) = U.φ Z) :
    (twist D.π)^[2] Z = Z := by
  have hh : U.φ (twist D.π Z - Z) = 0 := by
    rw [map_sub,twist,map_neg,← U.comm]
    exact sub_eq_zero.mpr hz
  obtain ⟨i,hi⟩ := (U.kernel _).mp hh
  have hstep : twist D.π Z = Z + i • D.Q := by rw [← hi]; abel
  change twist D.π (twist D.π Z) = Z
  rw [hstep,twist,map_add,map_nsmul,D.fixed,neg_add]
  change twist D.π Z + _ = Z
  rw [hstep,add_neg_cancel_right]

end Quotient

section Branches

variable (D : Data q d E K)

/-- The sign and a translate index describe both full fibres. The negative
branch runs in the reverse translation direction. -/
def branch (b : Bool) (j : ℕ) : E :=
  if b then D.P + j • D.Q else -(D.P + j • D.Q)

private theorem plus_shift (i k : ℕ) :
    (⇑D.π)^[k] (D.P + i • D.Q) = D.P + (i+k) • D.Q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,map_add,D.lang,map_nsmul,D.fixed,Nat.add_succ,succ_nsmul]
    abel

theorem branch_iter (b : Bool) (i k : ℕ) :
    (⇑D.π)^[k] (branch D b i) = branch D b (i+k) := by
  cases b
  · simp only [branch,Bool.false_eq_true,if_false,iter_neg,plus_shift]
  · simp only [branch,if_true,plus_shift]

private theorem opposite_branches (i j : ℕ) :
    D.P + i • D.Q ≠ -(D.P + j • D.Q) := by
  intro he
  have h := congrArg D.π he
  rw [map_add,map_neg,map_add,D.lang,map_nsmul,map_nsmul,D.fixed,
    add_right_comm D.P D.Q,add_right_comm D.P D.Q,he,neg_add (D.P + j • D.Q) D.Q] at h
  have hz : 2 • D.Q = 0 := by
    rw [two_nsmul]
    exact add_eq_zero_iff_eq_neg.mpr (add_left_cancel h)
  exact D.order_gt.not_ge (Nat.le_of_dvd (by decide) (addOrderOf_dvd_of_nsmul_eq_zero hz))

theorem branch_eq_iff (b c : Bool) (i j : ℕ) :
    branch D b i = branch D c j ↔ b = c ∧ i ≡ j [MOD d] := by
  have hs : D.P + i • D.Q = D.P + j • D.Q ↔ i ≡ j [MOD d] := by
    rw [add_right_inj,nsmul_eq_nsmul_iff_modEq,D.order]
  cases b <;> cases c
  · simpa [branch] using hs
  · exact ⟨fun he => ((opposite_branches D j i).symm he).elim, fun h => by cases h.1⟩
  · exact ⟨fun he => (opposite_branches D i j he).elim, fun h => by cases h.1⟩
  · simpa [branch] using hs

theorem branch_period (hd : d = 2*n) (b : Bool) (i k : ℕ) :
    (twist D.π)^[2*k] (branch D b i) = branch D b i ↔ n ∣ k := by
  rw [twist_even,branch_iter,branch_eq_iff]
  have hh : i + 2*k ≡ i + 0 [MOD d] ↔ 2*k ≡ 0 [MOD d] :=
    ⟨Nat.ModEq.add_left_cancel' i, Nat.ModEq.add_left i⟩
  simp only [Nat.add_zero,Nat.modEq_zero_iff_dvd] at hh
  rw [and_iff_right rfl,hh,hd,Nat.mul_dvd_mul_iff_left (show 0 < 2 by decide)]

/-- The four choices of sign and parity give mutually disjoint orbits
under the Frobenius of the quadratic field. -/
theorem branch_disjoint (hd : d = 2*n) {b c : Bool} {i j : Fin 2} {r s : ℕ}
    (he : (twist D.π)^[2*r] (branch D b i.val) =
      (twist D.π)^[2*s] (branch D c j.val)) : b = c ∧ i = j := by
  rw [twist_even,twist_even,branch_iter,branch_iter,branch_eq_iff] at he
  have hm := he.2.of_dvd (show 2 ∣ d from ⟨n,hd⟩)
  unfold Nat.ModEq at hm
  exact ⟨he.1, Fin.ext (by omega)⟩

theorem branch_as_orbit (b : Bool) (j : ℕ) :
    branch D b j = (twist D.π)^[2*(j/2)] (branch D b (j%2)) := by
  rw [twist_even,branch_iter,Nat.mod_add_div]

end Branches

section Fibres

variable {D : Data q d E K} (U : Quotient D E')

private theorem fibre_over_A (Z : E) :
    U.φ Z = U.A ↔ ∃ j : ℕ, D.P + j • D.Q = Z := by
  constructor
  · intro he
    have hk : U.φ (Z-D.P) = 0 := by rw [map_sub,he,Quotient.A,sub_self]
    obtain ⟨j,hj⟩ := (U.kernel _).mp hk
    exact ⟨j,by rw [← hj]; abel⟩
  · rintro ⟨j,rfl⟩
    have hk : U.φ (j • D.Q) = 0 := (U.kernel _).mpr ⟨j,rfl⟩
    rw [map_add,hk,add_zero]
    rfl

theorem pair_fibre (Z : E) :
    U.φ Z ∈ pair U 1 ↔
      ∃ (b : Bool) (i : Fin 2) (k : ℕ), (twist D.π)^[2*k] (branch D b i.val) = Z := by
  simp only [pair, one_smul, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hp|hm)
    · obtain ⟨j,hj⟩ := (fibre_over_A U Z).mp hp
      refine ⟨true,⟨j%2,Nat.mod_lt _ (by decide)⟩,j/2,?_⟩
      exact (branch_as_orbit D true j).symm.trans hj
    · have hneg : U.φ (-Z) = U.A := by rw [map_neg,hm,neg_neg]
      obtain ⟨j,hj⟩ := (fibre_over_A U (-Z)).mp hneg
      refine ⟨false,⟨j%2,Nat.mod_lt _ (by decide)⟩,j/2,?_⟩
      apply (branch_as_orbit D false j).symm.trans
      simp [branch,hj]
  · rintro ⟨b,i,k,rfl⟩
    rw [twist_even,branch_iter]
    have hh : U.φ (D.P + (i.val+2*k) • D.Q) = U.A :=
      (fibre_over_A U _).mpr ⟨_,rfl⟩
    cases b
    · right
      change U.φ (-(D.P + (i.val+2*k) • D.Q)) = -U.A
      rw [map_neg,hh]
    · exact .inl hh

end Fibres

end BinaryHecke.LangGeometry
