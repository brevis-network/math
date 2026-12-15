import ECIdentity.Uniform
import ECIdentity.Edge

/-!
# Joining a radix prefix to the accuracy theorem

The actual digit schedule determines each list of ordinary and regular
factors, as well as the external exponents. The main result uses the
geometric identification of the target net after changing columns.
In auxiliary characteristics it needs the individual Tate expressions
in Synthesis.Model, and numerical replies at the stated accuracy.
It does not supply a complexity proof for those computations.
-/

noncomputable section

namespace ECIdentity.Radix

open Finset Digits Synthesis Reassembly MixedRecovery

attribute [local instance] Pullback.colOrder

variable {B d : ℕ}

/-- The finite data after column separation and digit convolution. -/
structure Stage (w : Word B d) where
  hd : 0 < d
  odd : Odd B
  h : Col d → ℕ
  v : Pullback.Forms B d
  hv : Edge.RepresentsAll hd h w v

variable {w : Word B d}

def height (B d : ℕ) := 100*(d+1)^3*B^2

theorem nat_bound {v : Col d → ℤ} (h : ∑ i, |v i| ≤ Pullback.Hbound B d) :
    (∑ i, (v i).natAbs) ≤ height B d := by
  apply Int.ofNat_le.mp
  rw [Nat.cast_sum]
  simpa only [Int.natCast_natAbs, height, Pullback.Hbound] using h

namespace Stage

variable (A : Stage w)

def forms (j : Edge.Step w) (u : Word B d) (l : Fin d) :
    Product (Col d) B d (Edge.ordinaryCount w j.val) (Edge.quotientCount w j.val) where
  box := box u l
  first := first A.hd
  H := height B d
  b := Edge.multiplier w j.val
  v z i := Edge.ordinaryForm w j.val A.v i z
  w z i := Edge.quotientForm w j.val A.v i z
  hv z _ i := nat_bound (Edge.ordinary_bound A.hv j.val i z)
  hw z _ i := nat_bound (Edge.quotient_bound A.hv j.isLt i z)
  odd i := (Edge.multiplier_bounds A.odd j.isLt i).2.2

def weights (j : Edge.Step w) : Ext B d (Edge.labelCount d) :=
  fun z i => Edge.externalForm w j.val A.v 0 i z

def limits (i : Fin (Edge.labelCount d)) : ℕ :=
  (Pullback.budget B A.hd (Edge.label d i)).toNat

theorem bound (j : Edge.Step w) (z : Word B d) (i : Fin (Edge.labelCount d)) :
    |A.weights j z i| ≤ (A.limits i : ℤ) :=
  (Edge.external_bound A.hv j.isLt i z).trans (Int.self_le_toNat _)

theorem limit_sum :
    (∑ i, A.limits i) ≤ 20*d*B^2*(height B d)^2 := by
  have he : ∀ i, 0 ≤ Pullback.budget B A.hd (Edge.label d i) := by
    intro i
    unfold Pullback.budget Pullback.totalLimit
    exact mul_nonneg (Int.natCast_nonneg _)
      (Pullback.limit_nonneg (fun _ => Int.natCast_nonneg _) (Int.natCast_nonneg _) _)
  apply Int.ofNat_le.mp
  rw [Nat.cast_sum]
  simp_rw [limits, Int.toNat_of_nonneg (he _)]
  rw [Equiv.sum_comp (Edge.label d) (Pullback.budget B A.hd)]
  simpa only [Pullback.Hbound, height, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
    Pullback.budget_sum A.hd A.odd.pos

theorem layout (j : Edge.Step w) (u : Word B d) (l : Fin d) :
    Layout (A.forms j u l) (A.weights j) A.limits u l :=
  ⟨rfl,Edge.ordinary_affine A.hv _,Edge.quotient_affine A.hv j.isLt,
    Edge.external_poly A.hv j.isLt 0,fun z _ i _ => A.bound j z i,
    (Edge.counts j.isLt).1,(Edge.counts j.isLt).2.1,
    fun i => (Edge.multiplier_bounds A.odd j.isLt i).2.1⟩

theorem uniform (j : Edge.Step w) (u : Word B d) (l : Fin d) :
    Uniform.Global (A.forms j u l) (A.weights j) A.limits :=
  ⟨A.odd.pos,fun z i => nat_bound (Edge.ordinary_bound A.hv j.val i z),
    fun z i => nat_bound (Edge.quotient_bound A.hv j.isLt i z), A.bound j⟩

variable {F : Type*} [Field F] {y : JetHeight.Var (Col d) → F}
variable (T : Fibre y) (g : Edge.Label d → Fˣ)

def values (T : Fibre y) (g : Edge.Label d → Fˣ) : Edge.Values F d where
  W z := T.φ (JetSpecialize.signedValue z)
  C n z := T.φ (JetQuotient.quotient (first A.hd) n z)
  c := g

def bases (g : Edge.Label d → Fˣ) (i : Fin (Edge.labelCount d)) : F := (g (Edge.label d i)).val

theorem bases_ne (i : Fin (Edge.labelCount d)) : bases g i ≠ 0 :=
  (g (Edge.label d i)).ne_zero

theorem term (j : Edge.Step w) (u : Word B d) (l : Fin d) (z : Word B d) :
    T.φ ((A.forms j u l).value z) * ∏ i, bases g i ^ (A.weights j z i) =
      Edge.listed (A.values T g) w j.val A.v 0 z := by
  rw [Mixed.value, map_mul, map_prod, map_prod, Edge.listed]
  refine congrArg₂ (· * ·) rfl ?_
  refine prod_congr rfl fun i _ => ?_
  simp [bases, weights, values, Boxes.zp]

theorem at_box (j : Edge.Step w) (u : Word B d) (l : Fin d) :
    (∑ z ∈ (A.forms j u l).box, T.φ ((A.forms j u l).value z) *
      ∏ i, bases g i ^ (A.weights j z i)) =
      ∑ z ∈ box u l, Edge.listed (A.values T g) w j.val A.v 0 z :=
  sum_congr rfl fun z _ => A.term T g j u l z

/-- Given the geometric data and sufficiently accurate numerical replies,
the table computation recovers the indicated fragment. The bounds on
the cardinality of the prime set and the primes themselves are included. -/
def CertifiedFragment (E : Encoding F) (c₀ : Col d → ℤ) (C : ℕ)
    (j : Edge.Step w) (u : Word B d) (l : Fin d) (answer : F) : Prop :=
  let M := A.forms j u l
  let K := M.truncation E univ A.limits
  let N := Uniform.budget K M A.limits
  let r := M.bits univ A.limits C + 4
  ∀ (bad : Finset ℕ) (extra : ℕ),
    let H₀ := max (Uniform.threshold K M A.limits) extra
    ∃ (S : Finset ℕ) (hS : ∀ i ∈ S, i.Prime), S.card = r ∧
      (∀ i ∈ S, H₀ < i ∧ i ∉ bad ∧ i ≤ PrimeSupply.limit (H₀+1+bad.card+r)) ∧
      RecoveryOf E T M A.limits u l (bases g) c₀ N S hS answer

theorem fragment (E : Encoding F) (c₀ : Col d → ℤ) {C : ℕ}
    (hC : 1 + E.m*E.p ≤ C) (hc : ∀ i, (c₀ i).natAbs + E.m*E.p ≤ C)
    (j : Edge.Step w) (u : Word B d) (l : Fin d) :
    A.CertifiedFragment T g E c₀ C j u l
      (∑ z ∈ box u l, Edge.listed (A.values T g) w j.val A.v 0 z) := by
  rw [← A.at_box T g j u l]
  intro bad extra
  exact Uniform.exact_auxiliary E T (A.layout j u l) (A.uniform j u l)
    (bases g) c₀ hC hc (bases_ne g) bad extra

/-- A prefix is a sum of at most 2d² separately recovered fragments. -/
def CertifiedPrefix (E : Encoding F) (c₀ : Col d → ℤ) (C : ℕ)
    (u : Word B d) (answer : F) : Prop :=
  Fintype.card (Fin d × Edge.Step w) ≤ 2*d^2 ∧
  ∃ R : Fin d → Edge.Step w → F,
    (∀ l j, A.CertifiedFragment T g E c₀ C j u l (R l j)) ∧
    answer = ∑ l, ∑ j, R l j

theorem prefix_value (E : Encoding F) (c₀ : Col d → ℤ) {C : ℕ}
    (hC : 1 + E.m*E.p ≤ C) (hc : ∀ i, (c₀ i).natAbs + E.m*E.p ≤ C)
    (u : Word B d) :
    A.CertifiedPrefix T g E c₀ C u (Edge.prefixList (A.values T g) w A.v 0 u) := by
  refine ⟨?_,fun l j => ∑ z ∈ box u l, Edge.listed (A.values T g) w j.val A.v 0 z,
    fun l j => A.fragment T g E c₀ hC hc j u l, rfl⟩
  simp only [Fintype.card_prod, Edge.Step, Fintype.card_fin]
  exact (Nat.mul_le_mul_left d (schedule_length w)).trans_eq (by ring)

end Stage

section Prefix

variable {F R κ G : Type*} [Field F] [CommRing R]
variable [Fintype κ] [LinearOrder κ] [AddCommGroup G]
variable {W : (κ → ℤ) → R} {Q : ℕ → (κ → ℤ) → R}

theorem projected_quotient {y : JetHeight.Var (Col d) → F} (T : Fibre y)
    (i : Col d) (n : ℕ) (v : Col d → ℤ) :
    T.φ (JetQuotient.quotient i n v) =
      Pullback.regular (T.φ ∘ JetSpecialize.signedValue)
        (Pullback.basis i) (T.φ (JetQuotient.xCoord i))
        (fun b => (((JetQuotient.curve (Col d)).map T.φ).preΨ' b).coeff) n v := by
  rw [JetQuotient.quotient, Division.map_regular]
  rfl

omit [Fintype κ] [LinearOrder κ] in
/-- Identifying the ordinary values with the signed determinants suffices.
No identification of a ratio at a zero has to be supplied. -/
theorem identify {w : Word B d} (A : Stage w)
    {y : JetHeight.Var (Col d) → F} (T : Fibre y)
    {t : Col d → κ → ℤ} {f : (κ → ℤ) → F} (g : Pullback.Bases f t)
    (x₀ : F) (c : ℕ → ℕ → F)
    (hW : Pullback.induced g = T.φ ∘ JetSpecialize.signedValue)
    (hx : x₀ = T.φ (JetQuotient.xCoord (first A.hd)))
    (hc : c = fun b => (((JetQuotient.curve (Col d)).map T.φ).preΨ' b).coeff) :
    Edge.targetValues g A.hd x₀ c = A.values T g.value := by
  unfold Edge.targetValues Stage.values
  rw [hW, hx, hc]
  have h := funext fun n => funext fun v => (projected_quotient T (first A.hd) n v).symm
  rw [h]
  rfl

/-- The original weighted prefix in the generic-to-specialized setting.
The column shifts and the affine forms are selected independently of the
prefix endpoint. The geometric change of columns is still an explicit
hypothesis on the target fibre. -/
theorem all_prefixes [IsDomain R] {e₁ : κ → ℤ}
    (e₂ : κ → ℤ) (π : (κ → ℤ) →+ G) (hd : 0 < d) (hB : Odd B)
    (w : Word B d) (hp : 12*d+6 < addOrderOf (π e₁))
    (hw : Telescope.NetLaw W e₁) (hW : ∀ a, a ≠ 0 → W a ≠ 0)
    (hQ : ∀ n a, W (n • a) = W a * Q n a) (hzero : ∀ n, Q n 0 = (n:R))
    (x₀ : R) (c : ℕ → ℕ → R)
    (hc : ∀ n, Odd n → ∀ a, Q n a = Pullback.regular W e₁ x₀ c n a)
    (σ : R →+* F) (hsupp : ∀ a, π a ≠ 0 → IsUnit (σ (W a))) :
    ∃ A : Stage w, A.hd = hd ∧ A.h (first hd) = 0 ∧ (∀ i, A.h i ≤ 6*d+2) ∧
      Separated univ (Pullback.shifted B hd (π e₁) (π e₂) A.h) ∧
      ∃ g : Pullback.Bases (σ ∘ W) (Pullback.shifted B hd e₁ e₂ A.h),
      ∀ {y : JetHeight.Var (Col d) → F} (T : Fibre y),
      Pullback.induced g = T.φ ∘ JetSpecialize.signedValue →
      σ x₀ = T.φ (JetQuotient.xCoord (first hd)) →
      (fun b j => σ (c b j)) = (fun b => (((JetQuotient.curve (Col d)).map T.φ).preΨ' b).coeff) →
      ∀ (E : Encoding F) (c₀ : Col d → ℤ) (C : ℕ), 1 + E.m*E.p ≤ C →
      (∀ i, (c₀ i).natAbs + E.m*E.p ≤ C) →
      ∀ m (hm : m < B^d), A.CertifiedPrefix T g.value E c₀ C (digits B d m hm)
        (Pullback.sourcePrefix σ W Q e₁ e₂ w m) := by
  obtain ⟨h,hr,hh,hs,g,v,_,_,hv,he,_,_⟩ :=
    Edge.prefix_interface.{_,_,_,_,0} e₂ π hd hB w hp hw hW hQ hzero x₀ c hc σ hsupp
  let A : Stage w := ⟨hd,hB,h,v,hv⟩
  refine ⟨A,rfl,hr,hh,hs,g,?_⟩
  intro y T hu hx heq E c₀ C hC ht m hm
  rw [he m hm, identify A T g (σ x₀) (fun b j => σ (c b j)) hu hx heq]
  exact A.prefix_value T g.value E c₀ hC ht _

end Prefix

end ECIdentity.Radix

#print axioms ECIdentity.Radix.nat_bound
#print axioms ECIdentity.Radix.Stage.bound
#print axioms ECIdentity.Radix.Stage.limit_sum
#print axioms ECIdentity.Radix.Stage.layout
#print axioms ECIdentity.Radix.Stage.uniform
#print axioms ECIdentity.Radix.Stage.bases_ne
#print axioms ECIdentity.Radix.Stage.term
#print axioms ECIdentity.Radix.Stage.at_box
#print axioms ECIdentity.Radix.Stage.fragment
#print axioms ECIdentity.Radix.Stage.prefix_value
#print axioms ECIdentity.Radix.projected_quotient
#print axioms ECIdentity.Radix.identify
#print axioms ECIdentity.Radix.all_prefixes

