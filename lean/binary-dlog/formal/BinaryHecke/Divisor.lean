import BinaryHecke.Whittaker

/-!
# Bounded divisors and the spherical Hecke polynomials

The good places of bounded degree form the finite type J. An effective
divisor is its tuple of multiplicities. The local polynomials determine
a single operator for each divisor without a choice of factorization
order. The resulting family satisfies Whittaker.Rule as soon as the
local averaging identity holds.

The number of divisors is at most (|J|+1)^N for degree bound N.
-/

namespace BinaryHecke.Divisor

variable {J : Type*} [Fintype J]

/-- The weighted sum of the multiplicities. -/
def degree (d : J → ℕ) (m : J → ℕ) : ℕ := ∑ i, d i * m i

/-- The set of effective divisors of degree at most N. -/
abbrev Index (d : J → ℕ) (N : ℕ) := {m : J → ℕ // degree d m ≤ N}

variable {d : J → ℕ} {N : ℕ}

def size (m : Index d N) : ℕ := degree d m.val

def empty (d : J → ℕ) (N : ℕ) : Index d N := ⟨fun _ => 0,by simp [degree]⟩

theorem eq_empty_of_size (hd : ∀ i, 0 < d i) (m : Index d N) (h : size m = 0) :
    m = empty d N := by
  apply Subtype.ext
  funext i
  change m.val i = 0
  exact (Nat.mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i))).resolve_left
    (hd i).ne'

theorem exists_place {m : Index d N} (h : 0 < size m) : ∃ j, 0 < m.val j := by
  obtain ⟨j,_,hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => Nat.zero_le (d i * m.val i))).mp h
  exact ⟨j,Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hj; exact lt_irrefl _ hj)⟩

variable [DecidableEq J]

/-- Remove one copy of a place if present. -/
def lower (m : Index d N) (j : J) : Index d N :=
  ⟨fun i => if i = j then m.val i - 1 else m.val i,by
    apply le_trans _ m.property
    apply Finset.sum_le_sum
    intro i _
    apply Nat.mul_le_mul_left
    dsimp only
    split
    · exact Nat.sub_le _ _
    · exact le_rfl⟩

@[simp] theorem lower_self (m : Index d N) (j : J) :
    (lower m j).val j = m.val j - 1 := by simp [lower]

theorem lower_ne (m : Index d N) {i j : J} (h : i ≠ j) :
    (lower m j).val i = m.val i := if_neg h

theorem size_lower (m : Index d N) (j : J) (h : 0 < m.val j) :
    size m = size (lower m j) + d j := by
  have he (i : J) : d i * m.val i =
      d i * (lower m j).val i + if i = j then d j else 0 := by
    by_cases hij : i = j
    · subst i
      rw [lower_self,if_pos rfl,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel h]
    · rw [lower_ne m hij,if_neg hij,add_zero]
  unfold size degree
  simp only [he,Finset.sum_add_distrib,Fintype.sum_ite_eq']

/-- Encode a nonzero divisor by the place removed and the remaining
divisor. The latter has degree at most N when the original bound is N+1. -/
theorem peel (hd : ∀ i, 0 < d i) (N : ℕ) :
    Nonempty (Index d (N+1) ↪ Option (J × Index d N)) := by
  let restore : Option (J × Index d N) → J → ℕ
    | none => fun _ => 0
    | some (j,m) => fun i => if i = j then m.val i + 1 else m.val i
  have hs : ∀ m : Index d (N+1), ∃ z, restore z = m.val := by
    intro m
    by_cases hz : size m = 0
    · rw [eq_empty_of_size hd m hz]
      exact ⟨none,rfl⟩
    obtain ⟨j,hj⟩ := exists_place (Nat.pos_of_ne_zero hz)
    have he := size_lower m j hj
    have hm : size m ≤ N+1 := m.property
    have hdj := hd j
    have hb : size (lower m j) ≤ N := by omega
    refine ⟨some (j,⟨(lower m j).val,hb⟩),?_⟩
    funext i
    change (if i = j then (lower m j).val i + 1 else (lower m j).val i) = m.val i
    by_cases hij : i = j
    · subst i
      rw [if_pos rfl,lower_self,Nat.sub_add_cancel hj]
    · rw [if_neg hij,lower_ne m hij]
  choose f hf using hs
  exact ⟨⟨f,fun x y h => Subtype.ext (by rw [← hf x,h,hf y])⟩⟩

/-- Counting possible divisors is polynomial in the list size for
each fixed bound, in particular for N=11. -/
theorem finite_bound (hd : ∀ i, 0 < d i) (N : ℕ) :
    Finite (Index d N) ∧ Nat.card (Index d N) ≤ (Fintype.card J + 1) ^ N := by
  induction N with
  | zero =>
    have hs (m : Index d 0) : m = empty d 0 :=
      eq_empty_of_size hd m (Nat.eq_zero_of_le_zero m.property)
    let _ : Subsingleton (Index d 0) := ⟨fun x y => (hs x).trans (hs y).symm⟩
    let _ : Nonempty (Index d 0) := ⟨empty d 0⟩
    exact ⟨inferInstance,by rw [pow_zero,Nat.card_unique]⟩
  | succ n ih =>
    obtain ⟨fin,hb⟩ := ih
    let _ : Fintype (Index d n) := Fintype.ofFinite _
    obtain ⟨e⟩ := peel hd n
    refine ⟨Finite.of_injective e e.injective,?_⟩
    apply (Nat.card_le_card_of_injective e e.injective).trans
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_prod,pow_succ',add_mul,one_mul]
    rw [Nat.card_eq_fintype_card] at hb
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.one_le_pow _ _ (by omega))

section Operators

variable {R T S : Type*} [CommRing R] [CommRing T] [Algebra R T]

/-- The unnormalized single-place Hecke polynomial. -/
def factor (x : T) (z : R) : ℕ → T
  | 0 => 1
  | 1 => x
  | n+2 => factor x z (n+1) * x - z • factor x z n

/-- The correction term for adding the place j to m is present
precisely when m already contains j. -/
def correction (χ : J → R) (m : Index d N) (j : J) : R :=
  if m.val j = 0 then 0 else χ j

variable (q : R) (χ : J → R) (v : J → T)

/-- The divisor operator is the product over the good places. -/
def hecke (m : Index d N) : T :=
  ∏ i, factor (v i) (χ i * q ^ d i) (m.val i)

omit [DecidableEq J] in
theorem hecke_empty : hecke q χ v (empty d N) = 1 := by
  simp [hecke,empty,factor]

private def rest (m : Index d N) (j : J) : T :=
  ∏ i ∈ Finset.univ.erase j, factor (v i) (χ i * q ^ d i) (m.val i)

private theorem split_hecke (m : Index d N) (j : J) :
    hecke q χ v m = rest q χ v m j * factor (v j) (χ j * q ^ d j) (m.val j) :=
  (Finset.prod_erase_mul _ (fun i => factor (v i) (χ i * q ^ d i) (m.val i))
    (Finset.mem_univ j)).symm

private theorem rest_lower (m : Index d N) (j : J) :
    rest q χ v (lower m j) j = rest q χ v m j := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [lower_ne m (Finset.mem_erase.mp hi).1]

/-- Multiplication by one prime operator in the bounded divisor list. -/
theorem hecke_step (m : Index d N) (j : J) (hj : 0 < m.val j) :
    hecke q χ v m = hecke q χ v (lower m j) * v j -
      (correction χ (lower m j) j * q ^ d j) • hecke q χ v (lower (lower m j) j) := by
  rw [split_hecke q χ v m j,split_hecke q χ v (lower m j) j,
    split_hecke q χ v (lower (lower m j) j) j,rest_lower,rest_lower,rest_lower]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [correction,lower_self,hn,Nat.succ_sub_one]
  cases n with
  | zero => simp [factor]
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n),factor,mul_sub,← mul_assoc,Algebra.mul_smul_comm,
      Nat.add_sub_cancel]

variable [AddCommGroup S] [Module R S] [Module T S]

/-- The only required identities on the coefficients are the local
averaging formulas. They use no operators of composite degree. -/
def Local (a : Index d N → Module.Dual R S) : Prop :=
  ∀ m j, 0 < m.val j → ∀ f,
    a (lower m j) (v j • f) = q ^ d j * a m f +
      correction χ (lower m j) j * a (lower (lower m j) j) f

/-- The local formulas give the precise recursive input for the
integral operator pairing. -/
theorem rule (hd : ∀ j, 0 < d j) (a : Index d N → Module.Dual R S)
    (ha : Local q χ v a) :
    Whittaker.Rule q size (a (empty d N)) a v (hecke q χ v) := by
  constructor
  · intro m hm
    rw [eq_empty_of_size hd m hm,hecke_empty]
    exact ⟨rfl,rfl⟩
  · intro m hm
    obtain ⟨j,hj⟩ := exists_place hm
    refine ⟨j,lower m j,lower (lower m j) j,d j,correction χ (lower m j) j,
      hd j,size_lower m j hj,?_,hecke_step q χ v m j hj,ha m j hj⟩
    by_cases h : (lower m j).val j = 0
    · exact Or.inl (if_pos h)
    · exact Or.inr (size_lower _ j (Nat.pos_of_ne_zero h))

end Operators

end BinaryHecke.Divisor
