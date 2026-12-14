import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Nat.ModEq

/-!
# Prime-power logarithms and recombination

The table routines are given the factorization of the *small-prime part*
only. A list of field elements generating a subgroup jointly need not
contain a generator. For each prime power dividing the subgroup order a
separate projected generator can be found by testing that list.
-/

namespace BinaryLog.PrimePower

variable {K I : Type*} [Field K] {p e M S L : ℕ}

/-- A factorization with pairwise coprime prime-power factors. -/
inductive Factors : ℕ → Type
  | nil : Factors 1
  | cons {p e n : ℕ} (hp : p.Prime) (he : 0 < e) (hcop : (p^e).Coprime n)
      (tail : Factors n) : Factors (p^e*n)

theorem Factors.pos {n : ℕ} (f : Factors n) : 0 < n := by
  induction f with
  | nil => exact Nat.one_pos
  | cons hp _ _ _ ih => exact Nat.mul_pos (Nat.pow_pos hp.pos) ih

section OnePrime
variable [DecidableEq K]

/-- Given the low digits, test all `p` possible next digits. -/
def nextDigit (p e : ℕ) (g x : K) (r : ℕ) : ℕ :=
  ((List.range p).find? fun i => decide (g ^ (r+p^e*i) = x)).getD 0

/-- Raising both elements to `p` removes one digit from the order.
At most `p` tests at each of `e` recursion levels are required. -/
def solve (p : ℕ) : ℕ → K → K → ℕ
  | 0, _, _ => 0
  | e+1, g, x =>
    let r := solve p e (g^p) (x^p)
    r + p^e * nextDigit p e g x r

private theorem digit (g x : K) {r : ℕ} (hr : r < p^e)
    (hex : ∃ i < p, g^(r+p^e*i) = x) :
    g^(r+p^e*nextDigit p e g x r) = x ∧ r+p^e*nextDigit p e g x r < p^(e+1) := by
  obtain ⟨i,hi,he⟩ := hex
  let test := fun j => decide (g^(r+p^e*j) = x)
  have hfound : ((List.range p).find? test).isSome = true :=
    List.find?_isSome.mpr ⟨i,List.mem_range.mpr hi,decide_eq_true he⟩
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hfound
  have hlt := List.mem_range.mp (List.mem_of_find?_eq_some hj)
  change g^(r+p^e*((List.range p).find? test).getD 0) = x ∧
    r+p^e*((List.range p).find? test).getD 0 < p^(e+1)
  rw [hj,Option.getD_some]
  have hj₁ := List.find?_some hj
  refine ⟨of_decide_eq_true hj₁,?_⟩
  calc
    _ < p^e + p^e*j := Nat.add_lt_add_right hr _
    _ = p^e*(j+1) := by rw [Nat.mul_succ,Nat.add_comm]
    _ ≤ p^(e+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hlt

theorem solve_correct (hp : p.Prime) {g x : K} (hg : orderOf g = p^e) (hx : x^(p^e) = 1) :
    g^(solve p e g x) = x ∧ solve p e g x < p^e := by
  induction e generalizing g x with
  | zero =>
    simpa [solve] using (show 1 = x by simpa using hx.symm)
  | succ e ih =>
    have hd : p ∣ orderOf g := hg.symm ▸ dvd_pow_self _ (Nat.succ_ne_zero e)
    have hg' : orderOf (g^p) = p^e := by
      rw [orderOf_pow_of_dvd hp.ne_zero hd, hg, pow_succ, Nat.mul_div_cancel _ hp.pos]
    have hx' : (x^p)^(p^e) = 1 := by rw [← pow_mul,← pow_succ',hx]
    obtain ⟨hlo,hr⟩ := ih hg' hx'
    let _ : NeZero (p^(e+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hpr : IsPrimitiveRoot g (p^(e+1)) := IsPrimitiveRoot.iff_orderOf.mpr hg
    obtain ⟨t,ht,hgt⟩ := hpr.eq_pow_of_pow_eq_one hx
    have hf : IsOfFinOrder (g^p) := orderOf_pos_iff.mp (by rw [hg']; exact Nat.pow_pos hp.pos)
    have hmod := hf.pow_eq_pow_iff_modEq.mp
      (hlo.trans (show x^p=(g^p)^t by rw [pow_right_comm, hgt]))
    rw [hg',Nat.ModEq,Nat.mod_eq_of_lt hr] at hmod
    rw [solve]
    apply digit _ _ hr
    refine ⟨t/p^e, (Nat.div_lt_iff_lt_mul (Nat.pow_pos hp.pos)).mpr ?_, ?_⟩
    · rwa [← pow_succ']
    · rw [hmod, Nat.mod_add_div, hgt]

end OnePrime

section Generating

/-- This is the joint order property furnished by the common-power
decoder. -/
def Faithful (A : I → K) (M : ℕ) : Prop :=
  ∀ r : ℕ, (∀ i, A i ^ r = 1) → M ∣ r

/-- Project a faithful list onto any divisor of its common period. -/
theorem faithful_project (A : I → K) (hM : 0 < M) (hS : S ∣ M)
    (hf : Faithful A M) : Faithful (fun i => A i ^ (M/S)) S := by
  intro r hr
  have hd := hf (M/S*r) (fun i => by rw [pow_mul]; exact hr i)
  have h := Nat.mul_dvd_mul_left S hd
  rw [← Nat.mul_assoc, Nat.mul_div_cancel' hS, Nat.mul_comm S] at h
  exact Nat.dvd_of_mul_dvd_mul_left hM h

theorem full_order_test (hp : p.Prime) (he : 0 < e) {x : K} (hx : x^(p^e) = 1) :
    orderOf x = p^e ↔ x^(p^(e-1)) ≠ 1 := by
  constructor
  · intro ho h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [ho] at hd
    exact Nat.not_dvd_of_pos_of_lt (Nat.pow_pos hp.pos)
      (Nat.pow_lt_pow_right hp.one_lt (by omega)) hd
  · intro h
    obtain ⟨r,hr,heq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hx)
    by_cases hh : r = e
    · rwa [hh] at heq
    · exact (h (orderOf_dvd_iff_pow_eq_one.mp (heq ▸ Nat.pow_dvd_pow p (by omega)))).elim

theorem prime_power_generator (A : I → K) (hM : 0 < M) (hd : p^e ∣ M)
    (hp : p.Prime) (he : 0 < e) (hA : ∀ i, A i^M = 1) (hf : Faithful A M) :
    ∃ i, orderOf (A i ^ (M / p^e)) = p^e := by
  by_contra! h
  have hz : p^e ∣ p^(e-1) := by
    apply faithful_project A hM hd hf
    intro i
    have hv : (A i^(M / p^e)) ^ (p^e) = 1 := by
      rw [← pow_mul,Nat.div_mul_cancel hd,hA]
    exact not_ne_iff.mp (mt (full_order_test hp he hv).mpr (h i))
  exact Nat.not_dvd_of_pos_of_lt (Nat.pow_pos hp.pos)
    (Nat.pow_lt_pow_right hp.one_lt (by omega)) hz

variable [DecidableEq K]

/-- Search only the given list, with a single order test per entry. -/
def generator (A : I → K) (M p e : ℕ) (is : List I) : K :=
  let good := fun i => decide ((A i ^ (M / p^e)) ^ (p^(e-1)) ≠ 1)
  ((is.find? good).map (fun i => A i ^ (M / p^e))).getD 1

theorem generator_order (A : I → K) (hM : 0 < M) (hd : p^e ∣ M)
    (hp : p.Prime) (he : 0 < e) (is : List I) (cover : ∀ i, i ∈ is)
    (hA : ∀ i, A i^M = 1) (hf : Faithful A M) :
    orderOf (generator A M p e is) = p^e := by
  have hx (i) : (A i^(M / p^e)) ^ (p^e) = 1 := by
    rw [← pow_mul,Nat.div_mul_cancel hd,hA]
  obtain ⟨j,hj⟩ := prime_power_generator A hM hd hp he hA hf
  let good := fun i => decide ((A i ^ (M / p^e)) ^ (p^(e-1)) ≠ 1)
  have hfound : (is.find? good).isSome = true :=
    List.find?_isSome.mpr ⟨j,cover j,decide_eq_true ((full_order_test hp he (hx j)).mp hj)⟩
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp hfound
  change orderOf (((is.find? good).map (fun i => A i ^ (M / p^e))).getD 1) = p^e
  rw [hi,Option.map_some,Option.getD_some]
  have hi₁ := List.find?_some hi
  exact (full_order_test hp he (hx i)).mpr (of_decide_eq_true hi₁)

end Generating

section Combine

/-- The two projected tables use the same CRT coordinates even when
their generators were chosen independently. -/
def combine (hc : S.Coprime L) (u v : I → ℕ) (i : I) : ℕ :=
  (Nat.chineseRemainder hc (u i) (v i)).val

theorem combine_lt (hc : S.Coprime L) (u v : I → ℕ) (hs : 0 < S) (hl : 0 < L) (i : I) :
    combine hc u v i < S * L :=
  Nat.chineseRemainder_lt_mul hc _ _ hs.ne' hl.ne'

/-- If the first table encodes the L-th powers and the second encodes the
S-th powers, this is the corresponding full generator. -/
def joined (S L : ℕ) (x y : K) : K :=
  x ^ L.gcdA S * y ^ L.gcdB S

private theorem pow_zpow_comm (x : K) (n : ℕ) (i : ℤ) :
    (x ^ i)^n = (x ^ n)^i := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

theorem joined_pow (hc : S.Coprime L) {x y : K} (hx : x^S = 1) (hy : y^L = 1)
    (A : I → K) (hn : ∀ i, A i ≠ 0)
    {u v : I → ℕ} (hu : ∀ i, x^(u i) = (A i)^L) (hv : ∀ i, y^(v i) = (A i)^S)
    (i : I) : (joined S L x y)^(combine hc u v i) = A i := by
  have hmod := (Nat.chineseRemainder hc (u i) (v i)).property
  have hs : x ^ combine hc u v i = x ^ u i := pow_eq_pow_of_modEq hmod.1 hx
  have hl : y ^ combine hc u v i = y ^ v i := pow_eq_pow_of_modEq hmod.2 hy
  rw [joined, mul_pow, pow_zpow_comm, pow_zpow_comm, hs, hl, hu, hv,
    ← zpow_natCast (A i) L, ← zpow_natCast (A i) S, ← zpow_mul, ← zpow_mul,
    ← zpow_add₀ (hn i), ← Nat.gcd_eq_gcd_ab, hc.symm.gcd_eq_one, Int.natCast_one, zpow_one]

theorem joined_period {x y : K} (hx : x^S = 1) (hy : y^L = 1) :
    (joined S L x y)^(S*L) = 1 := by
  rw [joined,mul_pow,pow_zpow_comm,pow_zpow_comm,pow_mul x,pow_mul' y,hx,hy,
    one_pow,one_pow,one_zpow,one_zpow,one_mul]

theorem period_nonzero {x : K} (hM : 0 < M) (hx : x^M = 1) : x ≠ 0 := by
  intro he
  rw [he,zero_pow hM.ne'] at hx
  exact zero_ne_one hx

theorem order_from_table (A : I → K) (hf : Faithful A M)
    {g : K} (hg : g^M = 1) {logs : I → ℕ} (hl : ∀ i, g ^ logs i = A i) :
    orderOf g = M := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hg) (hf _ fun i => ?_)
  rw [← hl, pow_right_comm, pow_orderOf_eq_one, one_pow]

theorem joined_spec (A : I → K) (hc : S.Coprime L)
    (hs : 0 < S) (hl : 0 < L) (hA : ∀ i, A i^(S*L) = 1) (hf : Faithful A (S*L))
    {x y : K} (hx : x^S = 1) (hy : y^L = 1)
    {u v : I → ℕ} (hu : ∀ i, x^u i = (A i)^L) (hv : ∀ i, y^v i = (A i)^S) :
    orderOf (joined S L x y) = S*L ∧ ∀ i, (joined S L x y)^combine hc u v i = A i := by
  have hz := joined_pow hc hx hy A (fun i => period_nonzero (Nat.mul_pos hs hl) (hA i)) hu hv
  exact ⟨order_from_table A hf (joined_period hx hy) hz,hz⟩

end Combine

section Tables

variable [DecidableEq K]

/-- The output is an integer table, one canonical representative per index.
Only prime powers in the explicitly supplied factorization are used. -/
def table (A : I → K) (M : ℕ) : (S : ℕ) → Factors S → List I → I → ℕ
  | _, .nil, _ => fun _ => 0
  | _, .cons (p := p) (e := e) _ _ hc tail, is =>
    let u := fun i => solve p e (generator A M p e is) ((A i)^(M/p^e))
    combine hc u (table A M _ tail is)

theorem table_lt (A : I → K) (M : ℕ) (f : Factors S) (is : List I) (i : I) :
    table A M S f is i < S := by
  cases f with
  | nil => simp [table]
  | cons hp _ hc tail =>
    rw [table]
    exact combine_lt hc _ _ (Nat.pow_pos hp.pos) tail.pos i

private theorem quotient_mul (hd : S*L ∣ M) (hS : 0 < S) (hL : 0 < L) :
    M/(S*L)*L = M/S ∧ M/(S*L)*S = M/L := by
  rw [eq_comm, Nat.div_eq_iff_eq_mul_left hS (dvd_trans (dvd_mul_right S L) hd)]
  constructor
  · rw [Nat.mul_assoc,Nat.mul_comm L,Nat.div_mul_cancel hd]
  · symm
    apply Nat.div_eq_of_eq_mul_right hL
    rw [Nat.mul_left_comm, Nat.mul_comm L, Nat.div_mul_cancel hd]

/-- All returned coordinates refer to a single element of exact order S.
The element is recoverable from the list and the table by Bézout. -/
theorem table_spec (A : I → K) (hM : 0 < M) (hS : S ∣ M)
    (f : Factors S) (is : List I) (cover : ∀ i, i ∈ is)
    (hA : ∀ i, A i^M = 1) (hf : Faithful A M) :
    ∃ ρ : K, orderOf ρ = S ∧ ∀ i, ρ ^ (table A M S f is i) = (A i)^(M/S) := by
  induction f with
  | nil =>
    refine ⟨1,orderOf_one,fun i => ?_⟩
    rw [one_pow,Nat.div_one,hA]
  | @cons p e n hp he hc tail ih =>
    let d := p^e
    have hd : d ∣ M := (dvd_mul_right _ n).trans hS
    have hn : n ∣ M := (dvd_mul_left n d).trans hS
    have hdpos : 0 < d := Nat.pow_pos hp.pos
    obtain ⟨y,hy,hv⟩ := ih hn
    let x := generator A M p e is
    have hx : orderOf x = d := generator_order A hM hd hp he is cover hA hf
    have hx' : x^d=1 := hx ▸ pow_orderOf_eq_one x
    have hy' : y^n=1 := hy ▸ pow_orderOf_eq_one y
    let u := fun i => solve p e x (A i ^ (M/d))
    have hu (i) : x^u i = A i ^ (M/d) :=
      (solve_correct hp hx (by rw [← pow_mul, Nat.div_mul_cancel hd,hA])).1
    let C := fun i => A i ^ (M/(d*n))
    have hC (i) : C i ^ (d*n) = 1 := by
      dsimp [C]
      rw [← pow_mul, Nat.div_mul_cancel hS, hA]
    obtain ⟨hs₁,hs₂⟩ := quotient_mul hS hdpos tail.pos
    have hu' (i) : x^u i = C i ^ n := by
      unfold C
      rw [← pow_mul,hs₁,hu]
    have hv' (i) : y^(table A M n tail is i) = C i ^ d := by
      unfold C
      rw [← pow_mul,hs₂,hv]
    have hz := joined_spec C hc hdpos tail.pos hC (faithful_project A hM hS hf) hx' hy' hu' hv'
    refine ⟨_,hz.1,fun i => ?_⟩
    rw [table]
    exact hz.2 i

end Tables

end BinaryLog.PrimePower
