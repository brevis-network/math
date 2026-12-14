import BinaryLog.Main
import BinaryLog.Canonical
import BinaryLog.Bezout

/-!
# Completing a table of relative logarithms in the large-prime component

The input consists of the projected large-prime logarithms, up to a single
choice of generator. This choice is recovered by Bézout on the supplied
coordinates. The small-prime projections are then computed by digit searches
and recombined by CRT. The final solver takes arbitrary bases.

The arithmetic reduction below makes no assumption about how the large-prime
coordinates were produced. Its hypothesis is the explicit power equation for
a single, possibly unknown, generator.
-/

namespace BinaryHecke.Normalize

open BinaryLog
open BinaryLog.Pipeline

variable {I K : Type*} [Field K] {L S M B : ℕ}

/-- Only the large-prime table is supplied. This definition constructs
the other coordinates from the small prime powers and combines them. -/
def complete [DecidableEq K] (A : I → K) (hc : S.Coprime L)
    (large : I → ℕ) (fac : PrimePower.Factors S) (is : List I) : I → ℕ :=
  PrimePower.combine hc (PrimePower.table A (S*L) S fac is) large

/-- A generator computable from the same data as `complete`. -/
def fullBase [DecidableEq K] (A : I → K) (hc : S.Coprime L)
    (large : I → ℕ) (fac : PrimePower.Factors S) (is : List I) : K :=
  recoverBase (S*L) A is (complete A hc large fac is)

/-- Canonical representatives and a certificate of their exponents. -/
theorem complete_spec [DecidableEq K] (A : I → K)
    (hM : 0 < S*L) (hc : S.Coprime L) (large : I → ℕ)
    (hlarge : ∃ g : K, orderOf g = L ∧ ∀ i, g ^ large i = A i ^ S)
    (fac : PrimePower.Factors S) (is : List I) (cover : ∀ i, i ∈ is)
    (hA : ∀ i, A i ^ (S*L) = 1) (hf : PrimePower.Faithful A (S*L)) :
    let γ := fullBase A hc large fac is
    let t := complete A hc large fac is
    orderOf γ = S*L ∧ ∀ i, γ ^ t i = A i ∧ t i < S*L := by
  have hs := Nat.pos_of_mul_pos_right hM
  have hl := Nat.pos_of_mul_pos_left hM
  obtain ⟨g,hg,hu⟩ := PrimePower.table_spec A hM (dvd_mul_right S L) fac is cover hA hf
  rw [Nat.mul_div_cancel_left L hs] at hu
  obtain ⟨g',hg',hv⟩ := hlarge
  obtain ⟨horder,hlogs⟩ := PrimePower.joined_spec A hc hs hl hA hf
    (hg ▸ pow_orderOf_eq_one g) (hg' ▸ pow_orderOf_eq_one g') hu hv
  have hbase : fullBase A hc large fac is = PrimePower.joined S L g g' :=
    recoverBase_correct hM (horder ▸ pow_orderOf_eq_one _) hlogs is cover hf
  rw [hbase]
  exact ⟨horder,fun i => ⟨hlogs i,PrimePower.combine_lt hc _ _ hs hl i⟩⟩

/-- The Bézout calculation also recovers the large component by itself.
In particular, a period instead of an exact-order witness suffices. -/
theorem large_spec (A : I → K) (hM : 0 < S*L)
    (large : I → ℕ) {g : K} (hg : g ^ L = 1)
    (ht : ∀ i, g ^ large i = A i ^ S)
    (is : List I) (cover : ∀ i, i ∈ is) (hf : PrimePower.Faithful A (S*L)) :
    recoverBase L (fun i => A i ^ S) is large = g ∧ orderOf g = L := by
  have hl := Nat.pos_of_mul_pos_left hM
  have hf' := PrimePower.faithful_project A hM (dvd_mul_left L S) hf
  rw [Nat.mul_div_cancel _ hl] at hf'
  exact ⟨recoverBase_correct hl hg ht is cover hf',PrimePower.order_from_table _ hf' hg ht⟩

section Pipeline

variable {F : Type*} [Field F] [Field I] [Fintype F] [Fintype I] [DecidableEq I]
variable {k d s : ℕ} {D : Data k d F I K}

/-- The normalized bases in the input group. -/
def bases (D : Data k d F I K) (s B : ℕ) : I → K :=
  fun i => normBase s D.e D.α i ^ B

variable [CharP K 2] [PerfectRing K 2]

/-- The quadratic decoder supplies joint order without selecting any
generator of the ambient field. -/
theorem bases_spec (hD : Sound s D) (hB : 0 < B) (hBN : B*M = s^d-1) :
    0 < M ∧ (∀ i, bases D s B i ^ M = 1) ∧ PrimePower.Faithful (bases D s B) M := by
  let _ : NeZero (s^d-1) := ⟨hD.group_pos.ne'⟩
  refine ⟨Nat.pos_of_mul_pos_left (hBN.symm ▸ hD.group_pos),fun i => ?_,
    Canonical.faithful_norms _ hD.exponent hD.injective hBN hB⟩
  rw [bases,← pow_mul,hBN,hD.exponent]

/-- A full-order projection exists for every prime power in S. -/
theorem small_generator (hD : Sound s D) (hM : S*L = M)
    (hB : 0 < B) (hBN : B*M = s^d-1)
    {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hd : p^e ∣ S) :
    ∃ i, orderOf (bases D s B i ^ (M / p^e)) = p^e := by
  obtain ⟨hm,hA,hf⟩ := bases_spec hD hB hBN
  exact PrimePower.prime_power_generator _ hm
    (hd.trans (hM ▸ dvd_mul_right S L)) hp he hA hf

variable [DecidableEq K] [DecidableEq (I → K)]

/-- Compute a full log table and use the arbitrary-base decoder. -/
noncomputable def solve (D : Data k d F I K) (s M B : ℕ) (hc : S.Coprime L)
    (large : I → ℕ) (fac : PrimePower.Factors S) (is : List I) (x y : K) : Option ℕ :=
  solveWithAdvice (normBase s D.e D.α) (answers D s) M B
    (complete (bases D s B) hc large fac is) x y

/-- A single existential power equation is the only large-component
hypothesis. The generator certifying that equation is absent from the solver. -/
theorem solve_correct (hD : Sound s D) (hM : S*L = M) (hc : S.Coprime L)
    (hB : 0 < B) (hBN : B*M = s^d-1) (large : I → ℕ)
    (hlarge : ∃ g : K, orderOf g = L ∧ ∀ i, g ^ large i = (normBase s D.e D.α i ^ B) ^ S)
    (fac : PrimePower.Factors S) (is : List I) (cover : ∀ i, i ∈ is)
    (x y : K) (hx : x^M = 1) (hy : y^M = 1) :
    Correct x y (solve D s M B hc large fac is x y) := by
  subst M
  obtain ⟨hm,hA,hf⟩ := bases_spec hD hB hBN
  obtain ⟨ho,ht⟩ := complete_spec (bases D s B) hm hc large hlarge fac is cover hA hf
  let _ : NeZero (s^d-1) := ⟨hD.group_pos.ne'⟩
  let _ : NeZero (S*L) := ⟨hm.ne'⟩
  exact solveWithAdvice_correct _ hD.groupOdd hD.exponent (answers D s) (short D s)
    hD.covers hBN hB _ (ho ▸ pow_orderOf_eq_one _) _ (fun i => (ht i).1) x y hx hy

/-- Input elements can be presented in any embedded field of order M+1. -/
theorem solve_embedded (hD : Sound s D) (hM : S*L = M) (hc : S.Coprime L)
    (hB : 0 < B) (hBN : B*M = s^d-1) (large : I → ℕ)
    (hlarge : ∃ g : K, orderOf g = L ∧ ∀ i, g ^ large i = (normBase s D.e D.α i ^ B) ^ S)
    (fac : PrimePower.Factors S) (is : List I) (cover : ∀ i, i ∈ is)
    {E : Type*} [Field E] [Fintype E] (hE : Fintype.card E - 1 = M)
    (f : E →+* K) (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    Correct x y (solve D s M B hc large fac is (f x) (f y)) := by
  have he (z : E) (hz : z ≠ 0) : f z ^ M = 1 := by
    rw [← hE,← map_pow,FiniteField.pow_card_sub_one_eq_one _ hz,map_one]
  exact (correct_map f x y _).mp
    (solve_correct hD hM hc hB hBN large hlarge fac is cover _ _ (he x hx) (he y hy))

end Pipeline

end BinaryHecke.Normalize
