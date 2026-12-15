import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# HKZ length products and lattice enumeration budgets

The linear-algebra interface is an ordered list of positive orthogonal
lengths. The HKZ input assumption is precisely the consecutive-block
volume inequality. This file does not construct an HKZ basis.

At the alternating-dual interface, a state records the lengths after an
HKZ reduction. Passing to the reversed dual of the prefix and reducing
again is required to conserve rank and invert the prefix volume. The
recursion and its bound are proved here. Geometric identification of
the two tables with the output basis is outside this interface.

Triangular coordinates range over every integer on each axis. A center
may depend on the entire already fixed suffix. The one-dimensional
Gaussian estimate is deduced by integration. Finiteness of balls,
summability of the infinite tail and both node bounds are proved below.

The cost recurrences assume the local reduction and bit cost bounds.
Their solutions are scalar inequalities and do not verify the internal
operations of a lattice reduction algorithm.
-/

open Finset

namespace ECIdentity.LatticeBudget

def Positive (L : List ℝ) : Prop := ∀ x ∈ L, 0 < x

/-- The volume hypothesis on a consecutive nonempty block of length j
is h^j ≤ (sqrt j)^j times its product, h being its first entry. -/
structure HKZ (L : List ℝ) : Prop where
  pos : Positive L
  block : ∀ (A B C : List ℝ) (h : ℝ), L = A ++ (h :: B) ++ C →
    h^(B.length+1) ≤ (Real.sqrt (↑(B.length+1) : ℝ))^(B.length+1) * (h * B.prod)

def PrefixVolume (L : List ℝ) : Prop := ∀ k ≤ L.length, 1 ≤ (L.take k).prod

/-- Product of the positive parts of the multiplicative deficits. -/
noncomputable def charge (θ : ℝ) (L : List ℝ) : ℝ :=
  (L.map (fun h => max 1 (θ/h))).prod

noncomputable def volumeFactor (θ : ℝ) (L : List ℝ) : ℝ :=
  (L.map (fun h => 1 + θ/h)).prod

def StartsAt (θ : ℝ) (L : List ℝ) : Prop :=
  ∀ (h : ℝ) (T : List ℝ), L = h :: T → θ ≤ h

variable {L M A B C : List ℝ} {θ H U h : ℝ}

lemma Positive.left (p : Positive (L ++ M)) : Positive L :=
  fun x hx => p x (List.mem_append.mpr (Or.inl hx))

lemma Positive.right (p : Positive (L ++ M)) : Positive M :=
  fun x hx => p x (List.mem_append.mpr (Or.inr hx))

lemma Positive.tail (p : Positive (h :: L)) : Positive L :=
  fun x hx => p x (List.mem_cons_of_mem _ hx)

lemma Positive.head (p : Positive (h :: L)) : 0 < h :=
  p h (List.mem_cons_self ..)

lemma Positive.prod (p : Positive L) : 0 < L.prod := List.prod_pos p

lemma Positive.join (p : Positive L) (q : Positive M) : Positive (L ++ M) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (p x) (q x)

lemma HKZ.suffix (p : HKZ (A ++ L)) : HKZ L := by
  refine ⟨p.pos.right, ?_⟩
  intro X Y Z h he
  apply p.block (A ++ X) Y Z h
  simp only [he, List.append_assoc]

@[simp] lemma charge_nil (θ : ℝ) : charge θ [] = 1 := by simp [charge]

@[simp] lemma factor_nil (θ : ℝ) : volumeFactor θ [] = 1 := by simp [volumeFactor]

lemma charge_join (θ : ℝ) (L M : List ℝ) :
    charge θ (L++M) = charge θ L * charge θ M := by
  simp only [charge, List.map_append, List.prod_append]

lemma factor_join (θ : ℝ) (L M : List ℝ) :
    volumeFactor θ (L++M) = volumeFactor θ L * volumeFactor θ M := by
  simp only [volumeFactor, List.map_append, List.prod_append]

lemma charge_ge_one (θ : ℝ) (L : List ℝ) : 1 ≤ charge θ L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    change 1 ≤ max 1 (θ/a) * charge θ L
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) ih

lemma factor_ge_one (ht : 0 ≤ θ) (p : Positive L) : 1 ≤ volumeFactor θ L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    change 1 ≤ (1 + θ/a) * volumeFactor θ L
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (div_nonneg ht p.head.le))
      (ih p.tail)

lemma take_small (θ : ℝ) (L : List ℝ) :
    ∃ p q, L = p ++ q ∧ (∀ x ∈ p, x ≤ θ) ∧ StartsAt θ q := by
  induction L with
  | nil => exact ⟨[], [], rfl, by simp, by simp [StartsAt]⟩
  | cons a L ih =>
    by_cases ha : a ≤ θ
    · obtain ⟨p,q,rfl,hp,hq⟩ := ih
      exact ⟨a::p, q, rfl, List.forall_mem_cons.mpr ⟨ha,hp⟩, hq⟩
    · exact ⟨[],a::L,rfl, by simp, by
        intro x t ht
        rw [← (List.cons.inj ht).1]
        exact (lt_of_not_ge ha).le⟩

lemma charge_small (hL : Positive L) (hs : ∀ x ∈ L, x ≤ θ) :
    charge θ L = θ^L.length / L.prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : a ≤ θ := hs a (List.mem_cons_self ..)
    have hl : ∀ x ∈ L, x ≤ θ := fun x hx => hs _ (List.mem_cons_of_mem _ hx)
    change max 1 (θ/a) * charge θ L = _
    rw [max_eq_right ((one_le_div hL.head).mpr ha), ih hL.tail hl,
        List.length_cons, List.prod_cons, pow_succ', div_mul_div_comm]

/-- Charge of the block starting at one large entry, followed only by
lengths at most θ. Both the coarse and the sharp bounds use this lemma. -/
theorem block_charge (hp : Positive (h::B)) (hθ : 0 < θ)
    (hb : ∀ x ∈ B, x ≤ θ) (hh : θ ≤ h)
    (hK : h^(B.length+1) ≤ (Real.sqrt (↑(B.length+1):ℝ))^(B.length+1)*(h*B.prod))
    (hH : Real.sqrt (↑(B.length+1):ℝ) ≤ H) :
    charge θ (h::B) ≤ H^(h::B).length := by
  change max 1 (θ/h) * charge θ B ≤ _
  rw [max_eq_left ((div_le_one hp.head).mpr hh), one_mul, charge_small hp.tail hb,
    List.length_cons, div_le_iff₀ hp.tail.prod]
  have h0 := hp.head
  have h1 := hp.tail.prod
  apply (pow_le_pow_left₀ hθ.le hh B.length).trans
  apply le_of_mul_le_mul_left _ h0
  rw [← pow_succ']
  apply hK.trans
  rw [mul_left_comm h (H^(B.length+1))]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hH _) (mul_nonneg h0.le h1.le)

/-- Partition into all blocks, with no prefix-volume hypothesis.
The first orthogonal length must already be at least θ. -/
theorem high_charge (hK : HKZ L) (hθ : 0 < θ) (hh : StartsAt θ L)
    (hH : Real.sqrt L.length ≤ H) : charge θ L ≤ H^L.length := by
  suffices ∀ n (M : List ℝ), M.length ≤ n → HKZ M → StartsAt θ M →
      Real.sqrt M.length ≤ H → charge θ M ≤ H^M.length from
    this _ L le_rfl hK hh hH
  intro n
  induction n with
  | zero =>
    intro M hl _ _ _
    have : M = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this]
  | succ n ih =>
    intro M hl hkm hs hbound
    cases M with
    | nil => simp
    | cons x xs =>
      obtain ⟨p,q,rfl,hp,hq⟩ := take_small θ xs
      have hsx := hs x _ rfl
      change HKZ ((x::p) ++ q) at hkm
      change charge θ ((x::p) ++ q) ≤ H^((x::p) ++ q).length
      change ((x::p) ++ q).length ≤ _ at hl
      change Real.sqrt (↑((x::p) ++ q).length) ≤ H at hbound
      rw [List.length_append, List.length_cons] at hl hbound
      have h1 : Real.sqrt (↑(p.length+1):ℝ) ≤ H :=
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right _ _)).trans hbound
      have h2 : Real.sqrt (↑q.length:ℝ) ≤ H :=
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_left _ _)).trans hbound
      have hleft := block_charge hkm.pos.left hθ hp hsx (hkm.block [] p q x rfl) h1
      have hright := ih q (by omega) hkm.suffix hq h2
      have hpH : 0 ≤ H := (Real.sqrt_nonneg _).trans h1
      rw [charge_join, List.length_append, pow_add]
      exact mul_le_mul hleft hright (zero_le_one.trans (charge_ge_one _ _))
        (pow_nonneg hpH _)

theorem segment_charge (hK : HKZ L) (hp : PrefixVolume L)
    (hθ : 0 < θ) (hH : Real.sqrt L.length ≤ θ) :
    charge θ L ≤ θ^L.length := by
  obtain ⟨p,q,rfl,hs,ht⟩ := take_small θ L
  have hvol := hp p.length (by simp)
  rw [List.take_append_of_le_length le_rfl, List.take_length] at hvol
  have h1 : charge θ p ≤ θ^p.length := by
    rw [charge_small hK.pos.left hs]
    exact div_le_self (pow_nonneg hθ.le _) hvol
  have h2 : Real.sqrt (↑q.length:ℝ) ≤ θ := by
    apply le_trans _ hH
    apply Real.sqrt_le_sqrt
    rw [List.length_append]
    exact_mod_cast (Nat.le_add_left _ _)
  have h3 := high_charge hK.suffix hθ ht h2
  rw [charge_join, List.length_append, pow_add]
  exact mul_le_mul h1 h3 (zero_le_one.trans (charge_ge_one _ _))
    (pow_nonneg hθ.le _)


/-- Reversing a prefix and taking reciprocal lengths models precisely
the Gram--Schmidt lengths of its reversed dual. -/
noncomputable def dual (L : List ℝ) : List ℝ := L.reverse.map (fun x => x⁻¹)

@[simp] lemma dual_length (L : List ℝ) : (dual L).length = L.length := by
  simp [dual]

@[simp] lemma dual_involution (L : List ℝ) : dual (dual L) = L := by
  simp [dual, List.map_reverse]

lemma dual_product (L : List ℝ) : (dual L).prod = L.prod⁻¹ := by
  induction L with
  | nil => simp [dual]
  | cons a T ih =>
    rw [show dual (a::T) = dual T ++ [a⁻¹] by simp [dual]]
    rw [List.prod_append, ih, List.prod_cons]
    simp [mul_comm]

theorem dual_split (L M : List ℝ) : dual (dual M ++ dual L) = L ++ M := by
  rw [show dual (dual M ++ dual L) = dual (dual L) ++ dual (dual M) by
    simp [dual, List.reverse_append]]
  simp

theorem dual_positive (hp : Positive L) : Positive (dual L) := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact inv_pos.mpr (hp a (List.mem_reverse.mp ha))

theorem dual_small (hs : ∀ x ∈ L, x ≤ 1) : charge 1 (dual L) = 1 := by
  induction L with
  | nil => simp [dual]
  | cons x L ih =>
    have hx := hs x (List.mem_cons_self ..)
    have htail := ih (fun x h => hs x (List.mem_cons_of_mem _ h))
    rw [show dual (x::L) = dual L ++ [x⁻¹] by simp [dual]]
    rw [charge_join, htail]
    simp [charge, max_eq_left hx]

theorem coarse_split (hK : HKZ (A ++ B)) (ha : ∀ x ∈ A, x ≤ 1)
    (hb : StartsAt 1 B) (hH : 1 ≤ H) (hs : Real.sqrt (A++B).length ≤ H) :
    Positive (dual A ++ B) ∧ (dual A ++ B).length = (A++B).length ∧
    charge 1 (dual A ++ B) ≤ H^(A++B).length := by
  refine ⟨(dual_positive hK.pos.left).join hK.pos.right, by simp, ?_⟩
  have hlen : B.length ≤ (A++B).length := by simp
  have hlen' := Real.sqrt_le_sqrt (Nat.cast_le.mpr hlen)
  rw [charge_join,dual_small ha,one_mul]
  exact (high_charge hK.suffix zero_lt_one hb (hlen'.trans hs)).trans
    (pow_le_pow_right₀ hH hlen)

theorem coarse_exists (hK : HKZ L) (hn : 1 ≤ L.length) :
    ∃ P T, L = P ++ T ∧ (∀ x ∈ P, x ≤ 1) ∧ StartsAt 1 T ∧
      Positive (dual P ++ T) ∧ (dual P ++ T).length = L.length ∧
      charge 1 (dual P ++ T) ≤ (Real.sqrt L.length)^L.length := by
  obtain ⟨P,T,rfl,hp,ht⟩ := take_small 1 L
  have hpos : 1 ≤ Real.sqrt (P++T).length := by
    have hh := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr hn)
    simpa using hh
  exact ⟨P,T,rfl,hp,ht,coarse_split hK hp ht hpos le_rfl⟩

/-- A list may be built from any finite concatenation of good pieces. -/
inductive Segments : List ℝ → Prop
| nil : Segments []
| segment {T : List ℝ} : HKZ T → PrefixVolume T → Segments T
| join {A B : List ℝ} : Segments A → Segments B → Segments (A ++ B)

theorem Segments.pos (h : Segments L) : Positive L := by
  induction h with
  | nil => simp [Positive]
  | segment h _ => exact h.pos
  | join _ _ ih₁ ih₂ => exact ih₁.join ih₂

theorem Segments.sharp (h : Segments L) (ht : 0 < θ)
    (hs : Real.sqrt L.length ≤ θ) : charge θ L ≤ θ^L.length := by
  induction h with
  | nil => simp
  | segment h hp => exact segment_charge h hp ht hs
  | @join A B _ _ ih₁ ih₂ =>
    have hA : A.length ≤ (A++B).length := by simp
    have hB : B.length ≤ (A++B).length := by simp
    have h₁ := ih₁ ((Real.sqrt_le_sqrt (Nat.cast_le.mpr hA)).trans hs)
    have h₂ := ih₂ ((Real.sqrt_le_sqrt (Nat.cast_le.mpr hB)).trans hs)
    rw [charge_join, List.length_append, pow_add]
    exact mul_le_mul h₁ h₂ (zero_le_one.trans (charge_ge_one _ _)) (pow_nonneg ht.le _)

lemma scaled_factor (p : Positive L) (ht : 0 < θ) {c : ℝ} (hc : 0 ≤ c) :
    volumeFactor (c*θ) L ≤ (1+c)^L.length * charge θ L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hl : 1 + c*θ/a ≤ (1+c) * max 1 (θ/a) := by
      have h₁ := le_max_left (1:ℝ) (θ/a)
      have h₂ := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) (θ/a)) hc
      rw [mul_div_assoc]
      linarith
    change (1+c*θ/a) * volumeFactor (c*θ) L ≤
      (1+c)^(L.length+1) * (max 1 (θ/a) * charge θ L)
    calc
      _ ≤ ((1+c)*max 1 (θ/a)) * ((1+c)^L.length * charge θ L) :=
        mul_le_mul hl (ih p.tail) (zero_le_one.trans
          (factor_ge_one (mul_nonneg hc ht.le) p.tail)) (by positivity)
      _ = _ := by rw [pow_succ]; ring

lemma coarse_factor (p : Positive L) (hθ : 0 ≤ θ) :
    volumeFactor θ L ≤ (1 + θ)^L.length * charge 1 L := by
  simpa using scaled_factor p zero_lt_one hθ

lemma sharp_factor (p : Positive L) (hθ : 0 < θ) :
    volumeFactor θ L ≤ 2^L.length * charge θ L := by
  simpa [one_add_one_eq_two] using scaled_factor p hθ zero_le_one

theorem Segments.factor (h : Segments L) (ht : 0 < θ) (hs : Real.sqrt L.length ≤ θ) :
    volumeFactor θ L ≤ (2 * θ)^L.length := by
  rw [mul_pow]
  exact (sharp_factor h.pos ht).trans
    (mul_le_mul_of_nonneg_left (h.sharp ht hs) (by positivity))


/-! ## First minimum and the alternating-dual recursion -/

structure FirstMinimum (L : List ℝ) (t : ℕ) : Prop where
  len : t ≤ L.length
  min : ∀ i ≤ L.length, (L.take t).prod ≤ (L.take i).prod
  early : ∀ i < t, (L.take t).prod < (L.take i).prod

theorem first_minimum (L : List ℝ) : ∃ t, FirstMinimum L t := by
  classical
  let P := fun t => (L.take t).prod
  let r := range (L.length + 1)
  have hne : r.Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨k,hk,hm⟩ := r.exists_min_image P hne
  have hex : ∃ i, i ∈ r ∧ P i = P k := ⟨k, hk, rfl⟩
  have h := Nat.find_spec hex
  have hl : Nat.find hex ≤ L.length := Nat.le_of_lt_succ (mem_range.mp h.1)
  refine ⟨Nat.find hex, hl, ?_, ?_⟩
  · intro i hi
    exact h.2.le.trans (hm i (mem_range.mpr (by omega)))
  · intro i hi
    have hir : i ∈ r := mem_range.mpr (by omega)
    have hne : P i ≠ P k := fun he => Nat.find_min hex hi ⟨hir,he⟩
    exact h.2.trans_lt (lt_of_le_of_ne (hm i hir) (Ne.symm hne))

theorem FirstMinimum.suffix {t : ℕ} (hm : FirstMinimum L t) (hk : HKZ L) :
    Segments (L.drop t) := by
  have hsplit : HKZ (L.take t ++ L.drop t) := by
    rw [List.take_append_drop]
    exact hk
  refine Segments.segment hsplit.suffix ?_
  intro j hj
  have hlt : t+j ≤ L.length := by
    rw [List.length_drop] at hj
    have := hm.len
    omega
  have hmin := hm.min (t+j) hlt
  rw [List.take_add,List.prod_append] at hmin
  apply le_of_mul_le_mul_left _ hsplit.pos.left.prod
  rwa [mul_one]

lemma FirstMinimum.below {t : ℕ} (hm : FirstMinimum L t) (ht : 0 < t) :
    (L.take t).prod < 1 := by
  simpa using hm.early 0 ht

/-- The state may include the full rational basis and the ambient
metric. Only the output lengths and the rank and product laws for
reduction of a reversed-dual prefix enter this part of the proof. -/
structure Reduction (W : Type*) where
  lengths : W → List ℝ
  hkz : ∀ w, HKZ (lengths w)
  child : W → ℕ → W
  rank : ∀ w t, 0 < t → t ≤ (lengths w).length →
    (lengths (child w t)).length = t
  volume : ∀ w t, 0 < t → t ≤ (lengths w).length →
    (lengths (child w t)).prod = ((lengths w).take t).prod⁻¹

/-- A recursive call exchanges the projected suffix and dual prefix.
A is the returned reversed-dual prefix, B the returned projected suffix.
The last index counts HKZ calls, including the current one. -/
inductive Cuts {W : Type*} (S : Reduction W) :
    W → List ℝ → List ℝ → ℕ → Prop
| stop {w} (h : FirstMinimum (S.lengths w) 0) :
    Cuts S w [] (S.lengths w) 1
| turn {w t A B n} (ht : 0 < t) (hm : FirstMinimum (S.lengths w) t)
    (sub : Cuts S (S.child w t) A B n) :
    Cuts S w B (A ++ (S.lengths w).drop t) (n+1)

variable {W : Type*} {S : Reduction W} {w : W} {t n : ℕ}

noncomputable def potential (L : List ℝ) : ℕ :=
  L.length + if L.prod < 1 then 1 else 0

lemma potential_le (L : List ℝ) : potential L ≤ L.length + 1 := by
  unfold potential
  split <;> omega

lemma Reduction.decreases (ht : 0 < t) (hm : FirstMinimum (S.lengths w) t) :
    potential (S.lengths (S.child w t)) = t ∧ t < potential (S.lengths w) := by
  have hp : 0 < ((S.lengths w).take t).prod := by
    apply List.prod_pos
    intro x hx
    exact (S.hkz w).pos _ (List.mem_of_mem_take hx)
  have hh := hm.below ht
  have hhigh : 1 < (S.lengths (S.child w t)).prod := by
    rw [S.volume w t ht hm.len, one_lt_inv₀ hp]
    exact hh
  constructor
  · simp only [potential, S.rank w t ht hm.len, if_neg (not_lt.mpr hhigh.le), add_zero]
  · obtain hlt | heq := lt_or_eq_of_le hm.len
    · unfold potential
      omega
    · rw [heq, List.take_length] at hh
      rw [potential,if_pos hh]
      omega

theorem cuts_exist (S : Reduction W) (w : W) : ∃ A B n, Cuts S w A B n := by
  induction w using (measure fun x => potential (S.lengths x)).wf.induction with
  | h w ih =>
    obtain ⟨t,hm⟩ := first_minimum (S.lengths w)
    rcases Nat.eq_zero_or_pos t with ht|ht
    · subst t
      exact ⟨_,_,_,Cuts.stop hm⟩
    · obtain ⟨he,hlt⟩ := Reduction.decreases ht hm
      obtain ⟨A,B,n,hpr⟩ := ih (S.child w t) (he.trans_lt hlt)
      exact ⟨_,_,_,Cuts.turn ht hm hpr⟩

theorem Cuts.calls (hc : Cuts S w A B n) : n ≤ max 1 (potential (S.lengths w)) := by
  induction hc with
  | stop => exact le_max_left _ _
  | turn ht hm _ ih =>
    obtain ⟨he,hlt⟩ := Reduction.decreases ht hm
    rw [he] at ih
    omega

theorem Cuts.invariant (hc : Cuts S w A B n) :
    Segments A ∧ Segments B ∧ A.length + B.length = (S.lengths w).length ∧
    (dual A ++ B).prod = (S.lengths w).prod := by
  induction hc with
  | @stop w hm =>
    refine ⟨.nil, ?_, by simp, by simp [dual]⟩
    simpa using hm.suffix (S.hkz w)
  | @turn w k A B n ht hm _ ih =>
    obtain ⟨hA,hB,hlen,hprod⟩ := ih
    rw [S.rank _ _ ht hm.len] at hlen
    refine ⟨hB, hA.join (hm.suffix (S.hkz w)), ?_, ?_⟩
    · rw [List.length_append,List.length_drop]
      have := hm.len
      omega
    · rw [S.volume _ _ ht hm.len,List.prod_append,dual_product] at hprod
      have hp := congrArg (fun x : ℝ => x⁻¹) hprod
      simp only [mul_inv_rev,inv_inv] at hp
      rw [List.prod_append,dual_product,List.prod_append,← mul_assoc,hp,
        ← List.prod_append,List.take_append_drop]

theorem Cuts.sharp (hc : Cuts S w A B n)
    (ht : 0 < θ) (hs : Real.sqrt (S.lengths w).length ≤ θ) :
    let s := (S.lengths w).length
    n ≤ s+1 ∧ (A++B).length = s ∧ Positive (A++B) ∧
      charge θ (A++B) ≤ θ^s ∧ volumeFactor θ (A++B) ≤ (2*θ)^s := by
  obtain ⟨hA,hB,hL,_⟩ := hc.invariant
  have hh := hA.join hB
  have hlen : (A++B).length = (S.lengths w).length := by
    rw [List.length_append,hL]
  have hb : Real.sqrt (A++B).length ≤ θ := by rw [hlen]; exact hs
  refine ⟨hc.calls.trans (max_le (by omega) (potential_le _)), hlen, hh.pos, ?_, ?_⟩
  · simpa only [hlen] using hh.sharp ht hb
  · simpa only [hlen] using hh.factor ht hb


/-- The list the recursion represents has a cut recovering the two
tables, the original rank, and the original product. -/
theorem Cuts.boundary (hc : Cuts S w A B n) :
    let R := dual A ++ B
    R.length = (S.lengths w).length ∧ R.prod = (S.lengths w).prod ∧
    dual (R.take A.length) = A ∧ R.drop A.length = B := by
  obtain ⟨_,_,hlen,hprod⟩ := hc.invariant
  refine ⟨by simpa using hlen,hprod,?_,?_⟩
  · rw [← dual_length A,List.take_left,dual_involution]
  · rw [← dual_length A,List.drop_left]


/-! ## Counting a finite set of choices on one axis -/

open MeasureTheory

/-- All integers other than the nearest one are charged to a unit
interval in the direction of the center. -/
def slot (r i : ℤ) : ℤ := if i < r then i else i - 1

def window (r i : ℤ) : Set ℝ :=
  Set.Ico (slot r i : ℝ) ((slot r i : ℝ) + 1)

lemma windows_disjoint (r : ℤ) (Z : Finset ℤ) :
    ((Z.erase r : Finset ℤ) : Set ℤ).PairwiseDisjoint (window r) := by
  apply Set.pairwiseDisjoint_iff.mpr
  intro i hi j hj hij
  obtain ⟨x,⟨hix,hxi⟩,hjx,hxj⟩ := hij
  have h₁ : slot r i < slot r j + 1 := by exact_mod_cast hix.trans_lt hxj
  have h₂ : slot r j < slot r i + 1 := by exact_mod_cast hjx.trans_lt hxi
  have hi' := (Finset.mem_erase.mp hi).1
  have hj' := (Finset.mem_erase.mp hj).1
  have he : slot r i = slot r j := by omega
  unfold slot at he
  split at he <;> split at he <;> omega

lemma window_closer (c : ℝ) {r i : ℤ} (hr : (r : ℝ) ≤ c + 1/2)
    (hr' : c + 1/2 < (r : ℝ) + 1) (hi : i ≠ r)
    {x : ℝ} (hx : x ∈ window r i) :
    (x-c)^2 ≤ ((i : ℝ)-c)^2 := by
  rw [sq_le_sq]
  rcases lt_or_gt_of_ne hi with hl | hg
  · have hli : (i : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : i+1 ≤ r)
    simp only [window,slot,if_pos hl,Set.mem_Ico] at hx
    rw [abs_of_nonpos (by linarith : (i : ℝ)-c ≤ 0),abs_le]
    constructor <;> linarith [hx.1,hx.2]
  · have hgi : (r : ℝ) + 1 ≤ i := by exact_mod_cast (by omega : r+1 ≤ i)
    simp only [window,slot,if_neg hg.not_gt,Int.cast_sub,Int.cast_one,Set.mem_Ico] at hx
    rw [abs_of_nonneg (by linarith : 0 ≤ (i : ℝ)-c),abs_le]
    constructor <;> linarith [hx.1,hx.2]

theorem gaussian_int (Z : Finset ℤ) (c : ℝ) {b : ℝ} (hb : 0 < b) :
    ∑ i ∈ Z, Real.exp (-b * ((i : ℝ)-c)^2) ≤ 1 + Real.sqrt (Real.pi / b) := by
  let r : ℤ := ⌊c + 1/2⌋
  let f : ℝ → ℝ := fun x => Real.exp (-b * (x-c)^2)
  have hf : Integrable f volume := (integrable_exp_neg_mul_sq hb).comp_sub_right c
  have hsum : ∑ i ∈ Z.erase r, f i ≤ Real.sqrt (Real.pi / b) := by
    calc
      _ ≤ ∑ i ∈ Z.erase r, ∫ x in window r i, f x := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := (Finset.mem_erase.mp hi).1
        have hvol : volume.real (window r i) = 1 := by
          rw [window,Real.volume_real_Ico]
          simp
        calc
          f i = ∫ _ in window r i, f i := by rw [setIntegral_const,hvol,one_smul]
          _ ≤ _ := by
            refine setIntegral_mono_on (integrableOn_const measure_Ico_lt_top.ne)
              hf.integrableOn measurableSet_Ico ?_
            intro x hx
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonpos_left
              (window_closer c (Int.floor_le _) (Int.lt_floor_add_one _) hi' hx)
              (neg_nonpos.mpr hb.le)
      _ = ∫ x in ⋃ i ∈ Z.erase r, window r i, f x :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ico)
          (windows_disjoint r Z) (fun _ _ => hf.integrableOn)).symm
      _ ≤ ∫ x, f x := setIntegral_le_integral hf
        (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
      _ = Real.sqrt (Real.pi / b) :=
        (integral_sub_right_eq_self (fun x : ℝ => Real.exp (-b*x^2)) c).trans
          (integral_gaussian b)
  change ∑ i ∈ Z, f i ≤ _
  by_cases hr : r ∈ Z
  · rw [← Finset.add_sum_erase _ _ hr]
    exact add_le_add (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hb.le) (sq_nonneg _))) hsum
  · rw [Finset.erase_eq_of_notMem hr] at hsum
    linarith

lemma gaussian_axis (Z : Finset ℤ) (c : ℝ) (hh : 0 < h) (ht : 0 < θ) :
    ∑ i ∈ Z, Real.exp (-(Real.pi/θ^2) * (h*((i : ℝ)-c))^2) ≤ 1 + θ/h := by
  have hb : 0 < Real.pi/θ^2 * h^2 := by positivity
  have he : Real.pi / (Real.pi/θ^2 * h^2) = (θ/h)^2 := by
    have hp := Real.pi_pos
    field_simp
  have hsum := gaussian_int Z c hb
  rw [he,Real.sqrt_sq (by positivity)] at hsum
  simpa only [mul_pow,neg_mul,mul_assoc] using hsum

lemma integer_axis (Z : Finset ℤ) (c e : ℝ) (he : 0 ≤ e) (hU : 0 ≤ U)
    (hh : 0 < h) (hcap : ∀ i ∈ Z, e + (h*((i : ℝ)-c))^2 ≤ U^2) :
    (Z.card : ℝ) ≤ 1 + 2*U/h := by
  rcases Z.eq_empty_or_nonempty with hZ | hZ
  · subst Z
    simp only [card_empty,Nat.cast_zero]
    positivity
  have hr : ∀ i ∈ Z, -U ≤ h*((i : ℝ)-c) ∧ h*((i : ℝ)-c) ≤ U := by
    intro i hi
    rw [← abs_le]
    conv_rhs => rw [← abs_of_nonneg hU]
    rw [← sq_le_sq]
    linarith [hcap i hi]
  let l := Z.min' hZ
  let u := Z.max' hZ
  have hl := (hr l (Z.min'_mem hZ)).1
  have hu := (hr u (Z.max'_mem hZ)).2
  have hlu : l ≤ u := Z.le_max' _ (Z.min'_mem hZ)
  have hsub : Z ⊆ Icc l u :=
    fun i hi => mem_Icc.mpr ⟨Z.min'_le _ hi,Z.le_max' _ hi⟩
  have hc : (Z.card : ℤ) ≤ u+1-l := by
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Icc] at hcard
    omega
  have hc' : (Z.card : ℝ) ≤ (u : ℝ)+1-(l : ℝ) := by exact_mod_cast hc
  apply hc'.trans
  rw [← sub_le_iff_le_add',le_div_iff₀ hh]
  linarith


/-! ## Successive coordinates with centers depending on the chosen suffix -/

/-- Squared norm in triangular coordinates. Each extension chooses
an integer along the new orthogonal direction. Its center is an
arbitrary function of all the previously fixed integers. -/
inductive Triangular : List ℝ → {I : Type} → (I → ℝ) → Prop
| root : Triangular [] (fun _ : Unit => 0)
| step {I : Type} {E : I → ℝ} {L : List ℝ} (h : ℝ) (c : I → ℝ)
    (tail : Triangular L E) :
    Triangular (h::L) (fun p : I × ℤ => E p.1 + (h*((p.2 : ℝ)-c p.1))^2)

variable {I : Type} {E : I → ℝ}

lemma Triangular.nonneg (he : Triangular L E) (i : I) : 0 ≤ E i := by
  induction he with
  | root => exact le_rfl
  | step _ _ _ ih => exact add_nonneg (ih _) (sq_nonneg _)

lemma inject_fiber [DecidableEq I] (T : Finset (I × ℤ)) (a : I) :
    Set.InjOn Prod.snd (↑(T.filter (fun p => p.1 = a)) : Set (I × ℤ)) := by
  intro p hp q hq he
  exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he

/-- A one-axis bound lifts to any finite sample of the triangular
system. No assumption of independence between coordinates is used. -/
theorem Triangular.weight (he : Triangular L E) (p : Positive L)
    (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) (hf0 : f 0 = 1) (ht : 0 ≤ θ)
    (step : ∀ (Z : Finset ℤ) (c e h : ℝ), 0 ≤ e → 0 < h →
      ∑ i ∈ Z, f (e+(h*((i : ℝ)-c))^2) ≤ (1+θ/h)*f e)
    (T : Finset I) : ∑ i ∈ T, f (E i) ≤ volumeFactor θ L := by
  classical
  induction he with
  | root =>
    calc
      _ ≤ ∑ _i : Unit, f 0 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ T) (fun _ _ _ => hf 0)
      _ = _ := by simp [hf0]
  | @step I E L h c he ih =>
    let F := fun p : I × ℤ => f (E p.1 + (h*((p.2 : ℝ)-c p.1))^2)
    let P := T.image Prod.fst
    have him : ∀ i ∈ T, Prod.fst i ∈ P := fun i hi => Finset.mem_image_of_mem _ hi
    have hstep : ∀ a ∈ P, ∑ i ∈ T with i.1 = a, F i ≤ (1+θ/h) * f (E a) := by
      intro a _
      let Q := T.filter (fun i => i.1 = a)
      let G := fun i : ℤ => f (E a + (h*((i : ℝ)-c a))^2)
      calc
        _ = ∑ i ∈ Q, G i.2 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have ha : i.1 = a := (Finset.mem_filter.mp hi).2
          simp only [F, G, ha]
        _ = ∑ i ∈ Q.image Prod.snd, G i := (Finset.sum_image (inject_fiber T a)).symm
        _ ≤ _ := step _ (c a) (E a) h (he.nonneg a) p.head
    change ∑ i ∈ T, F i ≤ (1+θ/h) * volumeFactor θ L
    rw [← Finset.sum_fiberwise_of_maps_to him]
    apply (Finset.sum_le_sum hstep).trans
    rw [← Finset.mul_sum]
    have hh := p.head
    exact mul_le_mul_of_nonneg_left (ih p.tail P) (by positivity)

noncomputable def density (θ e : ℝ) : ℝ := Real.exp (-(Real.pi/θ^2)*e)

lemma density_axis (ht : 0 < θ) (Z : Finset ℤ) (c e h : ℝ) (_he : 0 ≤ e)
    (hh : 0 < h) :
    ∑ i ∈ Z, density θ (e+(h*((i : ℝ)-c))^2) ≤ (1+θ/h)*density θ e := by
  have hsum := mul_le_mul_of_nonneg_right (gaussian_axis Z c hh ht) (Real.exp_pos
    (-(Real.pi/θ^2)*e)).le
  rw [Finset.sum_mul] at hsum
  apply le_trans _ hsum
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold density
  rw [mul_add,Real.exp_add,mul_comm]

noncomputable def inside (U e : ℝ) : ℝ := if e ≤ U^2 then 1 else 0

lemma inside_axis (hU : 0 ≤ U) (Z : Finset ℤ) (c e h : ℝ)
    (he : 0 ≤ e) (hh : 0 < h) :
    ∑ i ∈ Z, inside U (e+(h*((i : ℝ)-c))^2) ≤ (1+2*U/h)*inside U e := by
  by_cases heU : e ≤ U^2
  · unfold inside
    rw [if_pos heU,mul_one,← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact integer_axis _ c e he hU hh (fun _ hi => (Finset.mem_filter.mp hi).2)
  · rw [show inside U e = 0 from if_neg heU, mul_zero]
    apply le_of_eq
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    exact fun hi => heU ((le_add_of_nonneg_right (sq_nonneg _)).trans hi)

lemma Triangular.card (he : Triangular L E) (p : Positive L) (hU : 0 ≤ U)
    (T : Finset I) (ht : ∀ i ∈ T, E i ≤ U^2) :
    (T.card : ℝ) ≤ volumeFactor (2*U) L := by
  have h := he.weight p (inside U) (fun x => by unfold inside; split <;> norm_num)
    (if_pos (sq_nonneg U)) (by positivity) (inside_axis hU) T
  have hsum : ∑ i ∈ T, inside U (E i) = ∑ _i ∈ T, (1 : ℝ) :=
    Finset.sum_congr rfl fun i hi => if_pos (ht i hi)
  rw [hsum] at h
  simpa using h

lemma Triangular.gaussian (he : Triangular L E) (p : Positive L) (ht : 0 < θ)
    (T : Finset I) : ∑ i ∈ T, density θ (E i) ≤ volumeFactor θ L :=
  he.weight p _ (fun _ => (Real.exp_pos _).le) (by simp) ht.le
    (density_axis ht) T


/-- The analytic estimate over all integer choices, including absolute
summability. In particular this permits restriction to an infinite tail. -/
theorem Triangular.mass (he : Triangular L E) (p : Positive L) (ht : 0 < θ) :
    Summable (fun i => density θ (E i)) ∧
      ∑' i, density θ (E i) ≤ volumeFactor θ L := by
  have h0 : 0 ≤ fun i => density θ (E i) := fun _ => (Real.exp_pos _).le
  exact ⟨summable_of_sum_le h0 (he.gaussian p ht),Real.tsum_le_of_sum_le h0
    (he.gaussian p ht)⟩

noncomputable def outside (U e : ℝ) : ℝ :=
  if U^2 < e then Real.exp (-Real.pi * e) else 0

lemma outside_le (U e : ℝ) :
    outside U e ≤ Real.exp (-Real.pi * U^2 / 2) * density (Real.sqrt 2) e := by
  unfold outside density
  split
  next h =>
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left h.le Real.pi_pos.le]
  next => positivity

theorem Triangular.tail (he : Triangular L E) (p : Positive L) (U : ℝ) :
    Summable (fun i => outside U (E i)) ∧
      ∑' i, outside U (E i) ≤ Real.exp (-Real.pi * U^2 / 2) *
        volumeFactor (Real.sqrt 2) L := by
  have h0 : 0 ≤ fun i => outside U (E i) := by
    intro i
    change 0 ≤ outside U (E i)
    unfold outside
    split <;> positivity
  have h : ∀ T : Finset I, ∑ i ∈ T, outside U (E i) ≤
      Real.exp (-Real.pi * U^2 / 2) * volumeFactor (Real.sqrt 2) L := by
    intro T
    apply (Finset.sum_le_sum (fun i _ => outside_le U (E i))).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (he.gaussian p (by positivity) T) (Real.exp_pos _).le
  exact ⟨summable_of_sum_le h0 h,Real.tsum_le_of_sum_le h0 h⟩

lemma density_majorant {e s : ℝ} (ht : 0 < θ) (he : e ≤ s * θ^2) :
    1 ≤ Real.exp (Real.pi * s) * density θ e := by
  unfold density
  rw [← Real.exp_add,Real.one_le_exp_iff,neg_mul,← sub_eq_add_neg,sub_nonneg]
  calc
    _ ≤ Real.pi/θ^2 * (s*θ^2) := by gcongr
    _ = _ := by field_simp

theorem Triangular.finite (he : Triangular L E) (p : Positive L) (hU : 0 ≤ U) :
    {i | E i ≤ U^2}.Finite := by
  by_contra hi
  obtain ⟨m,hm⟩ := exists_nat_gt (volumeFactor (2*U) L)
  obtain ⟨T,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hi m
  have h := he.card p hU T (fun i hi => hs hi)
  rw [hc] at h
  exact hm.not_ge h

theorem Triangular.coarse (he : Triangular L E) (p : Positive L) (hU : 0 ≤ U) :
    ({i | E i ≤ U^2}.ncard : ℝ) ≤ volumeFactor (2*U) L := by
  have hf := he.finite p hU
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact he.card p hU _ (fun _ hi => hf.mem_toFinset.mp hi)

theorem Triangular.sharp (he : Triangular L E) (p : Positive L) (hU : 0 ≤ U)
    (ht : 0 < θ) {s : ℝ} (hr : U^2 ≤ s * θ^2) :
    ({i | E i ≤ U^2}.ncard : ℝ) ≤ Real.exp (Real.pi * s) * volumeFactor θ L := by
  have hf := he.finite p hU
  rw [Set.ncard_eq_toFinset_card _ hf]
  let T := hf.toFinset
  calc
    _ = ∑ _i ∈ T, (1:ℝ) := by simp [T]
    _ ≤ ∑ i ∈ T, Real.exp (Real.pi*s) * density θ (E i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h : E i ≤ U^2 := hf.mem_toFinset.mp hi
      exact density_majorant ht (h.trans hr)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (he.gaussian p ht T) (Real.exp_pos _).le


/-! ## Internal nodes and the two enumeration bounds -/

/-- At level j the first j integers are still free. We even allow
different triangular centers at each level. Thus no consistency
assumption between independently counted levels is required. -/
def Levels (L : List ℝ) (U : ℝ) (T : ℕ → ℕ) : Prop :=
  ∀ j ≤ L.length, ∃ (I : Type) (E : I → ℝ), Triangular (L.drop j) E ∧
    T j = {i | E i ≤ U^2}.ncard

def nodes (s : ℕ) (T : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range (s+1), T j

variable {T : ℕ → ℕ}

lemma Positive.drop (p : Positive L) (j : ℕ) : Positive (L.drop j) := by
  have h : Positive (L.take j ++ L.drop j) := by rwa [List.take_append_drop]
  exact h.right

lemma factor_drop (p : Positive L) (ht : 0 ≤ θ) (j : ℕ) :
    volumeFactor θ (L.drop j) ≤ volumeFactor θ L := by
  have h : Positive (L.take j ++ L.drop j) := by rwa [List.take_append_drop]
  calc
    _ = 1 * volumeFactor θ (L.drop j) := (one_mul _).symm
    _ ≤ volumeFactor θ (L.take j) * volumeFactor θ (L.drop j) :=
      mul_le_mul_of_nonneg_right (factor_ge_one ht h.left)
        (zero_le_one.trans (factor_ge_one ht h.right))
    _ = _ := by rw [← factor_join,List.take_append_drop]

lemma nodes_le {s : ℕ} {b : ℝ} (h : ∀ j ≤ s, (T j : ℝ) ≤ b) :
    (nodes s T : ℝ) ≤ (s+1 : ℝ) * b := by
  unfold nodes
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _j ∈ Finset.range (s+1), b :=
      Finset.sum_le_sum fun j hj => h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = _ := by simp

lemma Levels.coarse (hl : Levels L U T) (p : Positive L) (hU : 0 ≤ U) :
    (nodes L.length T : ℝ) ≤ (L.length + 1 : ℝ) * volumeFactor (2*U) L := by
  apply nodes_le
  intro j hj
  obtain ⟨I,E,he,ht⟩ := hl j hj
  rw [ht]
  exact (he.coarse (p.drop j) hU).trans (factor_drop p (by positivity) j)

lemma Levels.sharp (hl : Levels L U T) (p : Positive L) (hU : 0 ≤ U)
    (ht : 0 < θ) (hr : U^2 ≤ L.length * θ^2) :
    (nodes L.length T : ℝ) ≤ (L.length + 1 : ℝ) *
      (Real.exp (Real.pi * L.length) * volumeFactor θ L) := by
  apply nodes_le
  intro j hj
  obtain ⟨I,E,he,ht'⟩ := hl j hj
  rw [ht']
  exact (he.sharp (p.drop j) hU ht hr).trans
    (mul_le_mul_of_nonneg_left (factor_drop p ht.le j) (Real.exp_pos _).le)

theorem coarse_nodes (hl : Levels L U T) (p : Positive L) (hU : 0 ≤ U)
    (hq : charge 1 L ≤ (Real.sqrt L.length)^L.length) :
    let s := L.length
    (nodes s T : ℝ) ≤ (s+1 : ℝ)*(1+2*U)^s*(Real.sqrt s)^s := by
  dsimp only
  rw [mul_assoc]
  exact (hl.coarse p hU).trans (mul_le_mul_of_nonneg_left
    ((coarse_factor p (by positivity)).trans
      (mul_le_mul_of_nonneg_left hq (by positivity))) (by positivity))

theorem coarse_tail (he : Triangular L E) (p : Positive L) (U : ℝ)
    (hq : charge 1 L ≤ (Real.sqrt L.length)^L.length) :
    let s := L.length
    Summable (fun i => outside U (E i)) ∧
    ∑' i, outside U (E i) ≤
      Real.exp (-Real.pi * U^2 / 2) * (1+Real.sqrt 2)^s * (Real.sqrt s)^s := by
  obtain ⟨hs,ht⟩ := he.tail p U
  refine ⟨hs,ht.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((coarse_factor p (by positivity)).trans
      (mul_le_mul_of_nonneg_left hq (by positivity))) (Real.exp_pos _).le

/-- The coarse choice admits the strict threshold from the paper,
including the empty-prefix and full-prefix cases. -/
theorem threshold (L : List ℝ) :
    ∃ A B, L = A ++ B ∧ (∀ x ∈ A, x < 1) ∧ StartsAt 1 B := by
  induction L with
  | nil => exact ⟨[],[],rfl,by simp,by simp [StartsAt]⟩
  | cons h L ih =>
    rcases lt_or_ge h 1 with hh|hh
    · obtain ⟨A,B,rfl,ha,hb⟩ := ih
      refine ⟨h::A,B,rfl,?_,hb⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hh
      · exact ha x hx
    · exact ⟨[],h::L,rfl,by simp,by simpa [StartsAt]⟩

theorem coarse_budget (hk : HKZ L) (hn : 1 ≤ L.length) :
    let s := L.length
    ∃ A B, L = A ++ B ∧ (∀ x ∈ A, x < 1) ∧ StartsAt 1 B ∧
      (∀ (U : ℝ) (T : ℕ → ℕ), 0 ≤ U → Levels (dual A ++ B) U T →
        (nodes s T : ℝ) ≤ (s+1 : ℝ)*(1+2*U)^s*(Real.sqrt s)^s) ∧
      (∀ {I : Type} {E : I → ℝ}, Triangular (dual A ++ B) E → ∀ U : ℝ,
        Summable (fun i => outside U (E i)) ∧
        ∑' i, outside U (E i) ≤ Real.exp (-Real.pi * U^2 / 2) *
          (1+Real.sqrt 2)^s * (Real.sqrt s)^s) := by
  obtain ⟨A,B,rfl,ha,hb⟩ := threshold L
  have hpos : 1 ≤ Real.sqrt (A++B).length := by
    have hh := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr hn)
    simpa using hh
  obtain ⟨p,hlen,hq⟩ := coarse_split hk (fun x hx => (ha x hx).le) hb hpos le_rfl
  rw [← hlen] at hq
  refine ⟨A,B,rfl,ha,hb,?_,?_⟩
  · intro U T hU hl
    simpa only [hlen] using coarse_nodes hl p hU hq
  · intro I E he U
    simpa only [hlen] using coarse_tail he p U hq

theorem Cuts.nodes (hc : Cuts S w A B n) (hl : Levels (A++B) U T) (hU : 0 ≤ U)
    (ht : 0 < θ) (hs : Real.sqrt (S.lengths w).length ≤ θ)
    (hr : U^2 ≤ (S.lengths w).length * θ^2) :
    let s := (S.lengths w).length
    (LatticeBudget.nodes s T : ℝ) ≤ (s+1 : ℝ) * Real.exp (Real.pi * s) * (2*θ)^s := by
  obtain ⟨_,hlen,p,_,hf⟩ := hc.sharp ht hs
  have h := hl.sharp p hU ht (by rw [hlen]; exact hr)
  rw [hlen] at h
  dsimp only
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le) (by positivity))


/-! ## The auxiliary search in HKZ reduction -/

/-- On a successful test the suffix is HKZ and starts at h/√2
or above. We keep its lengths in the original units. -/
theorem hkz_search (hh : 0 < h) (hk : HKZ L) (hs : StartsAt (h/Real.sqrt 2) L)
    (hl : Levels (h::L) h T) :
    let s := (h::L).length
    (nodes s T : ℝ) ≤ 3*(s+1 : ℝ)*(1+2*Real.sqrt 2)^L.length*
      (Real.sqrt s)^L.length := by
  have p : Positive (h::L) := List.forall_mem_cons.mpr ⟨hh,hk.pos⟩
  have ht : 0 < h / Real.sqrt 2 := by positivity
  have hsq : Real.sqrt L.length ≤ Real.sqrt (h::L).length :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (by simp))
  have hq := high_charge hk ht hs hsq
  have hsc := scaled_factor hk.pos ht (show 0 ≤ 2 * Real.sqrt 2 by positivity)
  have hm : 2 * Real.sqrt 2 * (h / Real.sqrt 2) = 2*h := by
    have h2 : 0 < Real.sqrt 2 := by positivity
    field_simp
  rw [hm] at hsc
  have hb := hsc.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  have he : volumeFactor (2*h) (h::L) = 3 * volumeFactor (2*h) L := by
    change (1 + 2*h/h)*volumeFactor (2*h) L = _
    have : 2*h/h = 2 := by field_simp
    rw [this]
    norm_num
  apply (hl.coarse p hh.le).trans
  rw [he]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (by norm_num : (0:ℝ) ≤ 3)) (by positivity)).trans
  exact le_of_eq (by ring)


/-- The ratios are current first lengths divided by the first minimum.
The two input inequalities are the squared two-dimensional block bound
and the squared contraction on each failed test. -/
theorem failed_tests (r : ℕ → ℝ) (s n : ℕ)
    (hmin : ∀ j ≤ n, 1 ≤ r j) (hstart : r 0 ≤ 2^s)
    (hblock : ∀ j < n, r (j+1)^2 ≤ 2*r j)
    (hshrink : ∀ j < n, r (j+1)^2 ≤ (3/4)*r j^2) :
    n ≤ Nat.log 2 (s+1) + 10 := by
  have hp : ∀ j ≤ n, (r j / 2)^(2^j) ≤ r 0 / 2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have he : (r (j+1)/2)^2 ≤ r j/2 := by linarith [hblock j hj]
      rw [pow_succ' (2:ℕ) j,pow_mul]
      exact (pow_le_pow_left₀ (sq_nonneg _) he _).trans (ih (by omega))
  let k := Nat.log 2 (s+1) + 1
  have hlog : s ≤ 2^k := le_trans (Nat.le_succ s)
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (s+1)).le
  by_contra! hbad
  have hkn : k+10 ≤ n := by dsimp [k]; omega
  have hk : k ≤ n := by omega
  have hr : r k / 2 ≤ 2 := by
    have hr0 : 0 ≤ r k / 2 := by linarith [hmin _ hk]
    rw [← pow_le_pow_iff_left₀ hr0 (by norm_num : (0:ℝ) ≤ 2)
      (by positivity : 2^k ≠ (0:ℕ))]
    apply (hp k hk).trans
    have hb : r 0 / 2 ≤ 2^s := by linarith [hmin 0 (Nat.zero_le n)]
    exact hb.trans (pow_le_pow_right₀ (by norm_num) hlog)
  have hdec : ∀ j, k+j ≤ n → r (k+j)^2 ≤ (3/4)^j * 16 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.add_zero,pow_zero,one_mul]
      nlinarith [hmin k hk]
    | succ j ih =>
      intro hj
      apply (hshrink (k+j) hj).trans
      rw [pow_succ' (3/4 : ℝ) j,mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
  have hu := hdec 10 hkn
  norm_num at hu
  nlinarith [hmin _ hkn]

lemma logarithm_le (s : ℕ) : Real.log (s+2) ≤ 2*Real.sqrt (s+1) := by
  have hs : (0 : ℝ) < s + 1 := by positivity
  let x := Real.sqrt (s+1)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x^2 = s+1 := Real.sq_sqrt hs.le
  have hb : (s : ℝ)+2 ≤ (x+1)^2 := by nlinarith
  have h := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at h
  norm_num at h
  apply h.trans
  change 2 * Real.log (x+1) ≤ 2 * x
  linarith [Real.log_le_sub_one_of_pos (show 0 < x+1 by positivity)]

/-- Closure of the cost recurrence after removing a common input-size
factor. The coefficient of the recursive term may grow like the same
function as the base of the exponential term. -/
theorem recurrence {cost g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ s, 0 ≤ g s) (hm : Monotone g) (h0 : cost 0 ≤ 1)
    (hi : ∀ s, cost (s+1) ≤ 2*c*g (s+1)*cost s + c^(s+1)*g (s+1)^(s+1))
    (s : ℕ) : cost s ≤ (3*c)^s * g s^s := by
  induction s with
  | zero => simpa
  | succ s ih =>
    have hb : c^s ≤ (3*c)^s := pow_le_pow_left₀ hc.le (by linarith) _
    have hpos := hg (s+1)
    have ht : cost s ≤ (3*c)^s * g (s+1)^s :=
      ih.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hg _) (hm (Nat.le_succ _)) s) (by positivity))
    apply (hi s).trans
    calc
      _ ≤ 2*c*g (s+1)*((3*c)^s * g (s+1)^s) +
           (3*c)^s*c*g (s+1)^(s+1) := by
        rw [pow_succ c]
        gcongr
      _ = _ := by rw [pow_succ (3*c),pow_succ (g (s+1))]; ring

theorem coarse_recurrence {cost : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hn : ∀ s, 0 ≤ cost s) (h0 : cost 0 ≤ 1)
    (hi : ∀ s, cost (s+1) ≤ c*(s+1 : ℝ)*cost s + c^(s+1)*(s+1 : ℝ)^(s+1))
    (s : ℕ) : cost s ≤ (3*c)^s * (s:ℝ)^s := by
  apply recurrence (g := fun j => (j : ℝ)) hc (fun _ => by positivity)
    (fun _ _ h => Nat.cast_le.mpr h) h0 _ s
  intro j
  simp only [Nat.cast_add,Nat.cast_one]
  apply (hi j).trans
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (hn _)) _

theorem sharp_recurrence {cost : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hn : ∀ s, 0 ≤ cost s) (h0 : cost 0 ≤ 1)
    (hi : ∀ s, cost (s+1) ≤ c*Real.log (s+2)*cost s +
      c^(s+1)*(Real.sqrt (s+1))^(s+1))
    (s : ℕ) : cost s ≤ (3*c)^s * (Real.sqrt s)^s := by
  apply recurrence (g := fun j => Real.sqrt j) hc (fun _ => Real.sqrt_nonneg _)
    (fun _ _ h => Real.sqrt_le_sqrt (Nat.cast_le.mpr h)) h0 _ s
  intro j
  simp only [Nat.cast_add,Nat.cast_one]
  apply (hi j).trans
  have h := mul_le_mul_of_nonneg_left (logarithm_le j) hc.le
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) (hn _)) _


/-! ## Explicit dependence in the refined radius and rank -/

noncomputable def width (s : ℕ) (U : ℝ) :=
  max (Real.sqrt s) (U/Real.sqrt s)

lemma width_positive {s : ℕ} (hs : 0 < s) (U : ℝ) : 0 < width s U :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

lemma width_enough {s : ℕ} (hs : 0 < s) (hU : 0 ≤ U) :
    U^2 ≤ s * (width s U)^2 := by
  have hp : 0 < Real.sqrt s := by positivity
  have he : U ≤ width s U * Real.sqrt s := (div_le_iff₀ hp).mp (le_max_right _ _)
  have hb := pow_le_pow_left₀ hU he 2
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm] at hb
  exact hb

theorem Cuts.refined (hc : Cuts S w A B n) (hl : Levels (A++B) U T)
    (hU : 0 ≤ U) (hs : 0 < (S.lengths w).length) :
    let s := (S.lengths w).length
    (LatticeBudget.nodes s T : ℝ) ≤
      (s+1 : ℝ) * Real.exp (Real.pi * s) * (2*width s U)^s :=
  hc.nodes hl hU (width_positive hs U) (le_max_left _ _) (width_enough hs hU)

lemma rank_factor (d : ℕ) : (2*(d:ℝ)+1) ≤ 3^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [show (0:ℝ) ≤ d by positivity]

lemma width_sq {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    (2*width (2*d) (128*Real.sqrt u))^2 ≤ 32768 * (d+u/d) := by
  have hd' : (0:ℝ) < d := by positivity
  have hv : 0 ≤ u/d := by positivity
  have hp : (0:ℝ) < 2*d := by positivity
  have hsq := Real.sq_sqrt hp.le
  have hx : (128*Real.sqrt u / Real.sqrt (2*d))^2 = 8192*(u/d) := by
    rw [div_pow,mul_pow,Real.sq_sqrt hu,hsq]
    field_simp
    ring
  unfold width
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  rcases le_total (Real.sqrt (2*d)) (128*Real.sqrt u/Real.sqrt (2*d)) with h|h
  · rw [max_eq_right h,hx]
    linarith
  · rw [max_eq_left h,hsq]
    linarith

theorem quant_nodes {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    ((2*d:ℕ)+1:ℝ) * Real.exp (Real.pi * (2*d:ℕ)) *
      (2*width (2*d) (128*Real.sqrt u))^(2*d) ≤
      (3 * Real.exp (2*Real.pi) * 32768)^d * (d+u/d)^d := by
  have hf : ((2*d:ℕ)+1:ℝ) ≤ 3^d := by simpa using rank_factor d
  have he : Real.exp (Real.pi * (2*d:ℕ)) = Real.exp (2*Real.pi)^d := by
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hp := pow_le_pow_left₀ (sq_nonneg _) (width_sq hd hu) d
  rw [he,pow_mul]
  calc
    _ ≤ 3^d * Real.exp (2*Real.pi)^d * (32768*(d+u/d))^d :=
      mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity)) hp (by positivity)
        (by positivity)
    _ = _ := by rw [mul_pow,mul_pow,mul_pow]; ring

theorem Cuts.quantified {d : ℕ} (hc : Cuts S w A B n)
    (hd : 0 < d) (hs : (S.lengths w).length = 2*d)
    {u : ℝ} (hu : 0 ≤ u) (hl : Levels (A++B) (128*Real.sqrt u) T) :
    (LatticeBudget.nodes (2*d) T : ℝ) ≤
      (3 * Real.exp (2*Real.pi) * 32768)^d * (d+u/d)^d := by
  have h := hc.refined hl (by positivity) (by rw [hs]; positivity)
  dsimp only at h
  rw [hs] at h
  exact h.trans (quant_nodes hd hu)

theorem direct_bound {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    (1+2*(128*Real.sqrt u))^d ≤ 129^d * (d+u/d)^d := by
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0:ℝ) < d := by positivity
  have h2 : 2*Real.sqrt u ≤ d+u/d := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hpos]
    nlinarith [sq_nonneg ((d:ℝ)-Real.sqrt u), Real.sq_sqrt hu]
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith [show 0 ≤ u/d by positivity]

theorem direct_card (he : Triangular L E) (hd : 0 < L.length)
    (hh : ∀ h ∈ L, 1 ≤ h) {u : ℝ} (hu : 0 ≤ u) :
    let d := L.length
    ({i | E i ≤ (128*Real.sqrt u)^2}.ncard : ℝ) ≤ 129^d * (d+u/d)^d := by
  have p : Positive L := fun x hx => zero_lt_one.trans_le (hh x hx)
  have hq : charge 1 L = 1 := by
    have hsmall : ∀ x ∈ dual L, x ≤ 1 := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact inv_le_one_of_one_le₀ (hh _ (List.mem_reverse.mp ha))
    simpa using dual_small hsmall
  apply (he.coarse p (by positivity : 0 ≤ 128*Real.sqrt u)).trans
  apply (coarse_factor p (by positivity)).trans
  rw [hq,mul_one]
  exact direct_bound hd hu


/-! ## The projected suffix and reversed-dual prefix in the moving-center bound -/

/-- Returning across one turn inverts the child's output on the first
t positions. The new cut index is t minus the old cut index. -/
theorem Cuts.reversal (ht : 0 < t) (hm : FirstMinimum (S.lengths w) t)
    (hc : Cuts S (S.child w t) A B n) :
    let R := dual (dual A ++ B) ++ (S.lengths w).drop t
    let k := t-A.length
    k = B.length ∧ dual (R.take k) = B ∧ R.drop k = A ++ (S.lengths w).drop t := by
  have hlen := hc.invariant.2.2.1
  rw [S.rank _ _ ht hm.len] at hlen
  have he : dual (dual A ++ B) = dual B ++ A := by
    simpa using dual_split (dual B) A
  have hk : t - A.length = B.length := by omega
  obtain ⟨_,_,hfst,hsnd⟩ := (Cuts.turn ht hm hc).boundary
  dsimp only
  rw [he,hk,List.append_assoc]
  exact ⟨rfl,hfst,hsnd⟩

lemma charge_mono (p : Positive L) (ht : θ ≤ H) : charge θ L ≤ charge H L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    change max 1 (θ/a) * charge θ L ≤ max 1 (H/a) * charge H L
    exact mul_le_mul (max_le_max le_rfl (div_le_div_of_nonneg_right ht p.head.le))
      (ih p.tail) (zero_le_one.trans (charge_ge_one _ _))
      (zero_le_one.trans (le_max_left _ _))

lemma Segments.coarse (h : Segments L) (hn : 1 ≤ L.length) :
    charge 1 L ≤ (Real.sqrt L.length)^L.length := by
  have ht : 1 ≤ Real.sqrt L.length := by
    simpa using (Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr hn))
  exact (charge_mono h.pos ht).trans (h.sharp (zero_lt_one.trans_le ht) le_rfl)

variable {V : Type*} [SeminormedAddGroup V]

lemma omitted_point {x y : V} {u : ℝ} (hu : 0 ≤ u)
    (hd : ‖y-x‖^2 ≤ 2048*u) (hout : (128*Real.sqrt u)^2 < ‖y‖^2) :
    (64*Real.sqrt u)^2 < ‖x‖^2 := by
  have hsq := Real.sq_sqrt hu
  have hb : ‖y-x‖ ≤ 64*Real.sqrt u := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith
  by_contra! hx
  have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hx
  exact hout.not_ge (pow_le_pow_left₀ (norm_nonneg _)
    (by linarith [norm_le_norm_sub_add y x]) _)

noncomputable def omitted (u : ℝ) (x y : V) : ℝ :=
  if (128*Real.sqrt u)^2 < ‖y‖^2 then Real.exp (-Real.pi * ‖x‖^2) else 0

/-- The finite search uses the reference center y. The Gaussian is
evaluated at the displaced point x. -/
theorem Cuts.shifted_tail (hc : Cuts S w A B n) (hs : 1 ≤ (S.lengths w).length)
    (x y : I → V) (he : Triangular (A++B) (fun i => ‖x i‖^2))
    {u : ℝ} (hu : 0 ≤ u) (hd : ∀ i, ‖y i-x i‖^2 ≤ 2048*u) :
    let s := (S.lengths w).length
    Summable (fun i => omitted u (x i) (y i)) ∧
    ∑' i, omitted u (x i) (y i) ≤
      Real.exp (-Real.pi * (64*Real.sqrt u)^2 / 2) *
        (1+Real.sqrt 2)^s * (Real.sqrt s)^s := by
  obtain ⟨ha,hb,hl,_⟩ := hc.invariant
  have hseg := ha.join hb
  have hlen : (A++B).length = (S.lengths w).length := by rw [List.length_append,hl]
  obtain ⟨hsum,hbound⟩ := coarse_tail he hseg.pos (64*Real.sqrt u)
    (hseg.coarse (by rw [hlen]; exact hs))
  rw [hlen] at hbound
  have hm : ∀ i, omitted u (x i) (y i) ≤ outside (64*Real.sqrt u) (‖x i‖^2) := by
    intro i
    unfold omitted outside
    split
    next ho => rw [if_pos (omitted_point hu (hd i) ho)]
    next => split <;> positivity
  have hnon : ∀ i, 0 ≤ omitted u (x i) (y i) := by
    intro i
    unfold omitted
    split <;> positivity
  have htail := Summable.of_nonneg_of_le hnon hm hsum
  exact ⟨htail,(htail.tsum_le_tsum hm hsum).trans hbound⟩


/-! ## Tail precision after a power-of-two amplification -/

lemma overhead {s k : ℕ} (hs : 1 ≤ s) (hk : (s:ℝ) ≤ 2^k) :
    (1+Real.sqrt 2)^s * (Real.sqrt s)^s ≤ (2:ℝ)^((k+2)*s) := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have he : Real.sqrt s ≤ s := Real.sqrt_le_iff.mpr
    ⟨by positivity,by nlinarith⟩
  have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  rw [← mul_pow,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [pow_add,mul_comm ((2:ℝ)^k)]
  exact mul_le_mul (by linarith) (he.trans hk) (Real.sqrt_nonneg _) (by norm_num)

lemma decay {m : ℕ} {r : ℝ} (hm : 0 < m) (hr : (m:ℝ) ≤ r^2) :
    Real.exp (-Real.pi * r^2 / 2) < ((2:ℝ)^m)⁻¹ := by
  have hm' : (0:ℝ) < m := by positivity
  have hπ : (m:ℝ) * 3 < m * Real.pi :=
    mul_lt_mul_of_pos_left Real.pi_gt_three hm'
  have h : (m:ℝ) < Real.pi * r^2 / 2 := by
    linarith [mul_le_mul_of_nonneg_left hr Real.pi_pos.le]
  have hexp : (2:ℝ)^m < Real.exp (Real.pi*r^2/2) := by
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    apply (pow_le_pow_left₀ (by norm_num) h2 m).trans_lt
    rw [← Real.exp_nat_mul, mul_one, Real.exp_lt_exp]
    exact h
  rw [neg_mul,neg_div,Real.exp_neg]
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr hexp

theorem tail_precision {s k b g : ℕ} {a r x : ℝ} (hs : 1 ≤ s) (hk : (s:ℝ) ≤ 2^k)
    (ha : 0 ≤ a) (hb : a ≤ 2^b) (hg : 0 < g)
    (hr : ((g+b+(k+2)*s : ℕ):ℝ) ≤ r^2)
    (hx : x ≤ Real.exp (-Real.pi * r^2 / 2) * (1+Real.sqrt 2)^s * (Real.sqrt s)^s) :
    a*x < ((2:ℝ)^g)⁻¹ := by
  have hdec := decay (by omega) hr
  have ho := overhead hs hk
  rw [mul_assoc] at hx
  calc
    _ ≤ a * (Real.exp (-Real.pi*r^2/2) * ((1+Real.sqrt 2)^s*(Real.sqrt s)^s)) :=
      mul_le_mul_of_nonneg_left hx ha
    _ ≤ 2^b * (Real.exp (-Real.pi*r^2/2) * 2^((k+2)*s)) :=
      mul_le_mul hb (mul_le_mul_of_nonneg_left ho (Real.exp_pos _).le)
        (by positivity) (by positivity)
    _ < 2^b * (((2:ℝ)^(g+b+(k+2)*s))⁻¹ * 2^((k+2)*s)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hdec (by positivity)) (by positivity)
    _ = _ := by rw [pow_add,pow_add]; field_simp

/-- A directly checkable sufficient condition on the rank is
s ≤ 2^k and (k+2)s ≤ u. The amplification a may be as large as 2^u. -/
theorem Cuts.shifted_precision (hc : Cuts S w A B n) (hs : 1 ≤ (S.lengths w).length)
    (x y : I → V) (he : Triangular (A++B) (fun i => ‖x i‖^2))
    {u k : ℕ} (hu : 0 < u) (hd : ∀ i, ‖y i-x i‖^2 ≤ 2048*u)
    (hk : ((S.lengths w).length:ℝ) ≤ 2^k) (hku : (k+2)*(S.lengths w).length ≤ u)
    {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2^u) :
    a * ∑' i, omitted u (x i) (y i) < ((2:ℝ)^(10*u))⁻¹ := by
  obtain ⟨_,ht⟩ := hc.shifted_tail hs x y he (by positivity) hd
  apply tail_precision hs hk ha hb (by positivity) _ ht
  have hr : (64*Real.sqrt u)^2 = ((4096*u:ℕ):ℝ) := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    ring
  rw [hr,Nat.cast_le]
  omega

/-- The original radius with k bounding log₂(8s) and b bounding
the logarithm of the total amplification. -/
theorem coarse_precision {s k b g : ℕ} {a r x : ℝ} (hs : 1 ≤ s) (hk : 8*s ≤ 2^k)
    (ha : 0 ≤ a) (hb : a ≤ 2^b)
    (hr : 4 * ((g+b+s*k+10:ℕ):ℝ) ≤ r^2)
    (hx : x ≤ Real.exp (-Real.pi * r^2 / 2) * (1+Real.sqrt 2)^s * (Real.sqrt s)^s) :
    a*x < ((2:ℝ)^(g+3))⁻¹ := by
  have hk' : (s:ℝ) ≤ 2^k := by exact_mod_cast (by omega : s ≤ 2^k)
  have hp : 1 ≤ k := by
    by_contra! hh
    have he : k = 0 := by omega
    rw [he,pow_zero] at hk
    omega
  apply tail_precision hs hk' ha hb (by omega) _ hx
  apply le_trans _ hr
  have hks : s ≤ s*k := by simpa using Nat.mul_le_mul_left s hp
  have ht : g+3+b+(k+2)*s ≤ 4*(g+b+s*k+10) := by
    rw [Nat.add_mul,Nat.mul_comm k s]
    omega
  exact_mod_cast ht

/-- In the refined specialization take k = w+1 and s = 2d. -/
theorem precision_overhead (d m β w : ℕ) (hw : d ≤ 2^w) :
    ((2*d:ℕ):ℝ) ≤ 2^(w+1) ∧ (w+1+2)*(2*d) ≤
      65536*(m+(d+1)*(β+w+1)) := by
  constructor
  · rw [pow_succ']
    exact_mod_cast (Nat.mul_le_mul_left 2 hw)
  · nlinarith [Nat.zero_le (d*β),Nat.zero_le (d*w)]


/-! ## Kernel audit -/

#print axioms Positive.left
#print axioms Positive.right
#print axioms Positive.tail
#print axioms Positive.head
#print axioms Positive.prod
#print axioms Positive.join
#print axioms HKZ.suffix
#print axioms charge_nil
#print axioms factor_nil
#print axioms charge_join
#print axioms factor_join
#print axioms charge_ge_one
#print axioms factor_ge_one
#print axioms take_small
#print axioms charge_small
#print axioms block_charge
#print axioms high_charge
#print axioms segment_charge
#print axioms dual_length
#print axioms dual_involution
#print axioms dual_product
#print axioms dual_split
#print axioms dual_positive
#print axioms dual_small
#print axioms coarse_split
#print axioms coarse_exists
#print axioms Segments.pos
#print axioms Segments.sharp
#print axioms scaled_factor
#print axioms coarse_factor
#print axioms sharp_factor
#print axioms Segments.factor
#print axioms first_minimum
#print axioms FirstMinimum.suffix
#print axioms FirstMinimum.below
#print axioms potential_le
#print axioms Reduction.decreases
#print axioms cuts_exist
#print axioms Cuts.calls
#print axioms Cuts.invariant
#print axioms Cuts.sharp
#print axioms Cuts.boundary
#print axioms windows_disjoint
#print axioms window_closer
#print axioms gaussian_int
#print axioms gaussian_axis
#print axioms integer_axis
#print axioms Triangular.nonneg
#print axioms inject_fiber
#print axioms Triangular.weight
#print axioms density_axis
#print axioms inside_axis
#print axioms Triangular.card
#print axioms Triangular.gaussian
#print axioms Triangular.mass
#print axioms outside_le
#print axioms Triangular.tail
#print axioms density_majorant
#print axioms Triangular.finite
#print axioms Triangular.coarse
#print axioms Triangular.sharp
#print axioms Positive.drop
#print axioms factor_drop
#print axioms nodes_le
#print axioms Levels.coarse
#print axioms Levels.sharp
#print axioms coarse_nodes
#print axioms coarse_tail
#print axioms threshold
#print axioms coarse_budget
#print axioms Cuts.nodes
#print axioms hkz_search
#print axioms failed_tests
#print axioms logarithm_le
#print axioms recurrence
#print axioms coarse_recurrence
#print axioms sharp_recurrence
#print axioms width_positive
#print axioms width_enough
#print axioms Cuts.refined
#print axioms rank_factor
#print axioms width_sq
#print axioms quant_nodes
#print axioms Cuts.quantified
#print axioms direct_bound
#print axioms direct_card
#print axioms Cuts.reversal
#print axioms charge_mono
#print axioms Segments.coarse
#print axioms omitted_point
#print axioms Cuts.shifted_tail
#print axioms overhead
#print axioms decay
#print axioms tail_precision
#print axioms Cuts.shifted_precision
#print axioms coarse_precision
#print axioms precision_overhead

end ECIdentity.LatticeBudget
