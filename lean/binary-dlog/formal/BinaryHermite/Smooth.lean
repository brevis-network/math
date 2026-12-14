import BinaryHermite.Square
import BinaryLog.Main

/-!
# Small degrees and smooth input groups

When the retained order is one the algorithm uses the input field alone.
It computes the orders of the two inputs by coprime projections. Their
least common multiple is the joint order, so the two elements themselves
are a faithful list for the prime-power routine. No primitive element of
the input field is supplied.
-/

namespace BinaryHermite

open BinaryLog BinaryLog.PrimePower Finset

variable {K : Type*} [Field K] [DecidableEq K] {n a q d : ℕ}

/-- At most seven candidate exponents for degrees below four. -/
def tiny (x y : K) : Option ℕ :=
  let good := (range 7).filter fun i => x^i=y
  if h : good.Nonempty then some (good.min' h) else none

theorem tiny_correct [Fintype K] (hn : n < 4) (hK : Fintype.card K=2^n)
    (x y : K) (hx : x ≠ 0) : Correct x y (tiny x y) := by
  let good := (range 7).filter fun i => x^i=y
  have hM : 0 < 2^n-1 := by rw [← hK]; exact Nat.sub_pos_of_lt Fintype.one_lt_card
  have hu : 2^n-1 ≤ 7 := by
    have ht := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : n ≤ 3)
    omega
  have hp : x^(2^n-1)=1 := by rw [← hK]; exact FiniteField.pow_card_sub_one_eq_one _ hx
  have hit (r : ℕ) (hr : x^r=y) : r%(2^n-1) ∈ good := by
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.mod_lt r hM).trans_le hu),?_⟩
    rw [pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hp,hr]
  dsimp only [tiny]
  split
  next h =>
    exact ⟨(mem_filter.mp (min'_mem _ h)).2,
      fun r hr => (min'_le _ _ (hit r hr)).trans (Nat.mod_le _ _)⟩
  next h =>
    rintro ⟨r,hr⟩
    exact h ⟨_,hit r hr⟩

namespace Smooth

variable {m p e : ℕ}

/-- Try only the e+1 possible orders in the projected group. -/
def orderPower (p e : ℕ) (x : K) : ℕ :=
  let good := (range (e+1)).filter fun j => x^(p^j)=1
  if h : good.Nonempty then p^(good.min' h) else 1

theorem orderPower_correct (hp : p.Prime) {x : K} (hx : x^(p^e)=1) :
    orderPower p e x = orderOf x := by
  obtain ⟨j,hj,ho⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hx)
  let good := (range (e+1)).filter fun i => x^(p^i)=1
  have hm : j ∈ good := mem_filter.mpr
    ⟨mem_range.mpr (by omega),ho ▸ pow_orderOf_eq_one x⟩
  have h : good.Nonempty := ⟨j,hm⟩
  have hg := orderOf_dvd_of_pow_eq_one (mem_filter.mp (min'_mem _ h)).2
  rw [orderPower,dif_pos h]
  exact Nat.le_antisymm ((Nat.pow_le_pow_right hp.pos (min'_le _ _ hm)).trans_eq ho.symm)
    (Nat.le_of_dvd (Nat.pow_pos hp.pos) hg)

omit [DecidableEq K] in
theorem split_order {u v : ℕ} (hc : u.Coprime v) {x : K} (hx : x^(u*v)=1) :
    orderOf (x^v) * orderOf (x^u) = orderOf x := by
  have hu : orderOf (x^v) ∣ u := orderOf_dvd_of_pow_eq_one (by rw [← pow_mul,mul_comm,hx])
  have hv : orderOf (x^u) ∣ v := orderOf_dvd_of_pow_eq_one (by rw [← pow_mul,hx])
  have hg := Nat.Coprime.of_dvd_right hv (Nat.Coprime.of_dvd_left hu hc)
  refine Nat.dvd_antisymm (hg.mul_dvd_of_dvd_of_dvd (orderOf_pow_dvd _)
    (orderOf_pow_dvd _)) ?_
  let t := orderOf (x^v) * orderOf (x^u)
  have h₁ : orderOf x ∣ u*t :=
    orderOf_dvd_of_pow_eq_one (by rw [pow_mul]; exact
      orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_left _ _))
  have h₂ : orderOf x ∣ v*t :=
    orderOf_dvd_of_pow_eq_one (by rw [pow_mul]; exact
      orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_right _ _))
  have h := Nat.dvd_gcd h₁ h₂
  rwa [Nat.gcd_mul_right,hc.gcd_eq_one,one_mul] at h

/-- Compute an element order from a smooth period. -/
def order : (m : ℕ) → Factors m → K → ℕ
  | _, .nil, _ => 1
  | _, .cons (p:=p) (e:=e) (n:=n) _ _ _ tail, x =>
    orderPower p e (x^n) * order n tail (x^(p^e))

theorem order_correct (f : Factors m) {x : K} (hx : x^m=1) :
    order m f x = orderOf x := by
  induction f generalizing x with
  | nil => rw [order,eq_comm,orderOf_eq_one_iff]; simpa using hx
  | @cons p e n hp he hc t ih =>
    rw [order,orderPower_correct hp (by rw [← pow_mul,mul_comm,hx] : (x^n)^(p^e)=1),
      ih (by rw [← pow_mul,hx]),split_order hc hx]

def pair (x y : K) (i : Bool) := if i then y else x

omit [DecidableEq K] in
theorem faithful (x y : K) : Faithful (pair x y) ((orderOf x).lcm (orderOf y)) := by
  intro r hr
  exact Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one (hr false))
    (orderOf_dvd_of_pow_eq_one (hr true))

end Smooth

namespace Square

open Smooth

/-- The gcd makes the number a divisor of the known smooth order for
all arguments, even if they do not satisfy the period hypothesis. -/
def joint (s : Square n a q d) (x y : K) : ℕ :=
  (smooth n q).gcd ((order _ s.factors x).lcm (order _ s.factors y))

theorem joint_eq (s : Square n a q d) (x y : K)
    (hx : x^(smooth n q)=1) (hy : y^(smooth n q)=1) :
    s.joint x y = (orderOf x).lcm (orderOf y) := by
  rw [joint,order_correct _ hx,order_correct _ hy]
  exact Nat.gcd_eq_right
    (Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_of_pow_eq_one hy))

theorem joint_pos (s : Square n a q d) (x y : K) : 0 < s.joint x y :=
  Nat.gcd_pos_of_pos_left _ s.smooth_pos

def jointFactors (s : Square n a q d) (x y : K) : Factors (s.joint x y) :=
  fromBound (2*q) (s.joint_pos x y) (fun _ hp hd =>
    s.small_prime hp (hd.trans (Nat.gcd_dvd_left _ _)))

/-- The branch for L=1. Only arithmetic in the given field is used. -/
def smoothSolve (s : Square n a q d) (x y : K) : Option ℕ :=
  let t := table (pair x y) (s.joint x y) _ (s.jointFactors x y) [false,true]
  solveLinear (s.joint x y) (t false) (t true)

theorem smoothSolve_period (s : Square n a q d) (x y : K)
    (hx : x^(smooth n q)=1) (hy : y^(smooth n q)=1) :
    Correct x y (s.smoothSolve x y) := by
  have he := s.joint_eq x y hx hy
  have hf : Faithful (pair x y) (s.joint x y) := by rw [he]; exact faithful x y
  have ha (i : Bool) : pair x y i ^ s.joint x y = 1 := by
    rw [he]
    cases i
    · exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
    · exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)
  have hp := s.joint_pos x y
  obtain ⟨γ,hγ,ht⟩ := table_spec _ hp (dvd_refl _) (s.jointFactors x y)
    [false,true] (by intro i; cases i <;> simp) ha hf
  rw [Nat.div_self hp] at ht
  simp only [pow_one] at ht
  exact solve_from_two_logs hp hγ (ht false) (ht true)

theorem smoothSolve_correct [Fintype K] (s : Square n a q d) (hL : remaining n q=1)
    (hK : Fintype.card K=2^n) (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    Correct x y (s.smoothSolve x y) := by
  have he := s.smooth_mul
  rw [hL,mul_one,← hK] at he
  exact s.smoothSolve_period x y
    (by rw [he]; exact FiniteField.pow_card_sub_one_eq_one _ hx)
    (by rw [he]; exact FiniteField.pow_card_sub_one_eq_one _ hy)

end Square
end BinaryHermite
