import ECIdentity.Radix
import ECIdentity.Search

/-!
# Conditional mathematical reduction for the odd component

Two specialized nets, possibly of different ranks, are used for order
and membership. Their interval weights need not agree. The statements
combine the abstract search with the explicit arithmetic theorem for
every prefix it uses. The target point formulas, the generic geometric
net data, the properties of the auxiliary Tate branches and the numerical
error bounds remain inputs. The transcript counts queries to the prefix
procedure. It does not verify the running time of these queries.
-/

noncomputable section

namespace ECIdentity.MainReduction

open Finset Digits Radix MixedRecovery Reassembly

attribute [local instance] Pullback.colOrder

variable {B d : ℕ}

/-- Separate generic and specialization data. The unit inverse is
required only for the same nonzero double used in the Ward recursion. -/
structure Setup (w : Word B d) (κ R L F G : Type*) [CommRing R] [CommRing L]
    [Field F] [AddCommGroup G] where
  E : WeierstrassCurve R
  W : (κ → ℤ) → R
  e : κ → ℤ
  x : R
  ι : R →+* L
  generic : Division.Generic E W e x ι
  inv : R
  unit : W (e+e) * inv = 1
  σ : R →+* F
  π : (κ → ℤ) →+ G
  locus : ∀ v, σ (W v) = 0 ↔ π v = 0
  odd : Odd (number w)
  survives : (number w : F) ≠ 0
  kills : ∀ v, number w • π v = 0

variable {w : Word B d} {κ R L F G : Type*} [CommRing R] [CommRing L]
    [Field F] [AddCommGroup G]

namespace Setup

variable (A : Setup w κ R L F G)

theorem final_endpoint (w : Word B d) : endpoint w (schedule w).length = number w :=
  cut_end w

theorem increasing (w : Word B d) (j : ℕ) (hj : j < (schedule w).length) :
    endpoint w j ≤ endpoint w (j+1) := by
  rw [endpoint_succ hj]
  exact Nat.le_add_right _ _

variable [IsDomain R]

def witness : Witness.Data (κ → ℤ) R F G :=
  A.generic.witness A.unit A.σ A.π (endpoint w) (schedule w).length
    (cut_zero _ _) (increasing w) (by rw [final_endpoint]; exact A.odd)
    (by rw [final_endpoint]; exact A.survives) A.locus
    (by rw [final_endpoint]; exact A.kills)

def amplitude (u : κ → ℤ) (i : ℕ) := Witness.mass A.witness (i • A.e - u)

theorem detects (u : κ → ℤ) : Support.Detects (A.π A.e) (A.π u) (A.amplitude u) :=
  Witness.on_orbit A.witness u

theorem order_detects : Support.Detects (A.π A.e) 0 (A.amplitude 0) := by
  simpa only [map_zero] using A.detects 0

/-- The exact same weight occurs in the search and in the integer-box
formula. This equality includes the index zero of the order query. -/
theorem cumulative (u : κ → ℤ) (m : ℕ) :
    (∑ i ∈ range m, A.amplitude u i) =
      Pullback.sourcePrefix A.σ A.W (Division.extended A.E A.W A.e A.x A.inv) A.e u w m := by
  refine sum_congr rfl fun i _ => ?_
  exact endpoint_identity A.generic.law A.generic.nonzero
    (C := Division.extended A.E A.W A.e A.x A.inv)
    (fun n => (A.generic.extended_spec A.unit n).1)
    (fun n => (A.generic.extended_spec A.unit n).2) A.σ w (i • A.e - u)

omit [IsDomain R] in
theorem support_units (a : κ → ℤ) (h : A.π a ≠ 0) : IsUnit (A.σ (A.W a)) :=
  isUnit_iff_ne_zero.mpr ((A.locus a).not.mpr h)

end Setup

/-- A single system of frames and external bases works for all prefix
lengths in this radix. Each fragment of every prefix carries the actual
prime, phase, and accuracy conditions in Radix.Stage.CertifiedFragment. -/
def Covers (w : Word B d) (f : ℕ → F) : Prop :=
  ∃ (A : Radix.Stage w) (y : JetHeight.Var (Col d) → F) (T : Fibre y)
    (g : Edge.Label d → Fˣ),
    ∀ (E : Encoding F) (c₀ : Col d → ℤ) (C : ℕ), 1 + E.m*E.p ≤ C →
    (∀ i, (c₀ i).natAbs + E.m*E.p ≤ C) →
    ∀ m (hm : m < B^d),
      A.CertifiedPrefix T g E c₀ C (digits B d m hm) (∑ i ∈ range m, f i)

namespace Setup

variable (A : Setup w κ R L F G)

/-- Geometric input of the change of columns. One only has to identify
the ordinary net, its base point and a legal tuple on the same curve.
The regular quotient and the arithmetic recovery are conclusions. -/
def Columns (u : κ → ℤ) (hd : 0 < d) : Prop :=
  ∀ h : Col d → ℕ, h (first hd) = 0 → (∀ i, h i ≤ 6*d+2) →
    Separated univ (Pullback.shifted B hd (A.π A.e) (A.π u) h) →
    ∀ g : Pullback.Bases (A.σ ∘ A.W) (Pullback.shifted B hd A.e u h),
    ∃ (X Y : Col d → F)
      (hpt : ∀ i, (A.E.map A.σ).toAffine.Equation (X i) (Y i))
      (hD : IsUnit (JetHeight.D (A.E.map A.σ) X)),
      X (first hd) = A.σ A.x ∧
        Pullback.induced g = JetSpecialize.atOpenPoints (A.E.map A.σ) X Y hpt hD ∘
          JetSpecialize.signedValue

variable [IsDomain R] [Fintype κ] [LinearOrder κ]

theorem covers (u : κ → ℤ) (hd : 0 < d) (hB : Odd B)
    (hP : 12*d+6 < addOrderOf (A.π A.e)) (hgeom : A.Columns u hd) :
    Covers w (A.amplitude u) := by
  let c : ℕ → ℕ → R := fun b => (A.E.preΨ' b).coeff
  have hdiv : ∀ n, Odd n → ∀ a, Division.extended A.E A.W A.e A.x A.inv n a =
      Pullback.regular A.W A.e A.x c n a := by
    intro n hn a
    rw [Division.extended_odd _ _ _ _ _ hn]
    rfl
  obtain ⟨P,_,hfirst,hsize,hsep,g,hg⟩ := Radix.all_prefixes u A.π hd hB w hP
    A.generic.law A.generic.nonzero
    (fun n => (A.generic.extended_spec A.unit n).1)
    (fun n => (A.generic.extended_spec A.unit n).2) A.x c hdiv A.σ A.support_units
  obtain ⟨X,Y,hpt,hD,hx,hnet⟩ := hgeom P.h hfirst hsize hsep g
  let T := Fibre.atPoints _ X Y hpt hD
  have hX : A.σ A.x = T.φ (JetQuotient.xCoord (first hd)) := by
    rw [JetQuotient.xCoord, T.acts]
    exact hx.symm.trans (JetHeight.eval_x _ X Y _).symm
  have hE : (JetQuotient.curve (Col d)).map T.φ = A.E.map A.σ := by
    rw [JetQuotient.curve, WeierstrassCurve.map_map, T.restrict]
    exact JetHeight.eval_curve _ X Y
  have hc : (fun b j => A.σ (c b j)) =
      (fun b => (((JetQuotient.curve (Col d)).map T.φ).preΨ' b).coeff) := by
    rw [hE]
    funext b j
    rw [WeierstrassCurve.map_preΨ', Polynomial.coeff_map]
  refine ⟨P,_,T,g.value,?_⟩
  intro E c₀ C hC ht m hm
  rw [A.cumulative]
  exact hg T hnet hX hc E c₀ C hC ht m hm

end Setup

/-- The two positive endpoints and the subtraction precede the zero test.
The same reply at 1 can be used throughout the order stage. -/
theorem positive_query (f : ℕ → F) (m : ℕ) :
    Search.Positive f m ↔
      (∑ i ∈ range (m+1), f i) - (∑ i ∈ range 1, f i) ≠ 0 := by
  rw [sum_range_one, Search.positive_as_difference]

/-- The trajectory has the certified least solution or no solution.
All raw endpoints are admissible radix prefixes. -/
structure Outcome (w : Word B d) (P Q : G) (f₀ f : ℕ → F)
    (t : Search.Transcript) : Prop where
  answer : Search.Certified P Q (number w) t
  start : 1 < B^d
  positive : ∀ m ∈ t.growth ++ t.refinement, m+1 < B^d ∧
    (Search.Positive f₀ m ↔
        (∑ i ∈ range (m+1), f₀ i) - (∑ i ∈ range 1, f₀ i) ≠ 0)
  initial : ∀ m ∈ t.target, m < B^d ∧ (Search.Initial f m ↔ (∑ i ∈ range m, f i) ≠ 0)
  calls : 1 + t.growth.length + t.refinement.length + t.target.length ≤
    3*Nat.clog 2 (number w) + 3

theorem outcome {P Q : G} {f₀ f : ℕ → F} {t : Search.Transcript}
    (h : Search.Certified P Q (number w) t) (hcap : number w + 1 < B^d)
    (hM : 0 < number w) (hkill : number w • P = 0) :
    Outcome w P Q f₀ f t := by
  refine ⟨h,by omega,?_,?_,?_⟩
  · intro m hm
    have hb : m ≤ number w :=
      (List.mem_append.mp hm).elim (h.growthBound m) (h.refinementBound m)
    exact ⟨by omega, positive_query _ _⟩
  · intro m hm
    have hle := h.targetBound m hm
    have hr := addOrderOf_le_of_nsmul_eq_zero hM hkill
    rw [h.period] at hle
    exact ⟨by omega,Iff.rfl⟩
  · have := h.queries.trans h.overall
    omega

/-- Main interface for the general odd cofactor, with separate rank-one
and rank-two inputs. Beyond the explicit hypotheses the output refers to
Synthesis.Model (individual geometric identities at each branch), and
to the absolute complex errors in Synthesis.Table.accurate. Those are
not claims about the running time of the analytic algorithms. -/
theorem odd_component
    {κ₀ R₀ L₀ : Type*} [Fintype κ₀] [LinearOrder κ₀]
    [Fintype κ] [LinearOrder κ] [CommRing R₀] [IsDomain R₀]
    [CommRing L₀] [IsDomain R]
    (A₀ : Setup w κ₀ R₀ L₀ F G) (A : Setup w κ R L F G) (u : κ → ℤ)
    (same : A₀.π A₀.e = A.π A.e)
    (hd : 0 < d) (hB : Odd B) (hcap : number w + 1 < B^d)
    (hP : 12*d+6 < addOrderOf (A₀.π A₀.e))
    (h₀ : A₀.Columns 0 hd) (hg : A.Columns u hd) :
    let f₀ := A₀.amplitude 0
    let f := A.amplitude u
    Covers w f₀ ∧ Covers w f ∧
      (∃! t, Search.Trace f₀ f (number w) t) ∧
      ∀ t, Search.Trace f₀ f (number w) t →
        Outcome w (A₀.π A₀.e) (A.π u) f₀ f t := by
  intro f₀ f
  have hdet := A.detects u
  rw [← same] at hdet
  obtain ⟨trace,correct⟩ :=
    Search.weighted_trajectory A₀.order_detects hdet A₀.odd.pos (A₀.kills A₀.e)
  refine ⟨A₀.covers 0 hd hB hP h₀,A.covers u hd hB ?_ hg,trace,?_⟩
  · rwa [← same]
  · exact fun t ht => outcome (correct t ht) hcap A₀.odd.pos (A₀.kills A₀.e)

end ECIdentity.MainReduction

#print axioms ECIdentity.MainReduction.Setup.final_endpoint
#print axioms ECIdentity.MainReduction.Setup.increasing
#print axioms ECIdentity.MainReduction.Setup.detects
#print axioms ECIdentity.MainReduction.Setup.order_detects
#print axioms ECIdentity.MainReduction.Setup.cumulative
#print axioms ECIdentity.MainReduction.Setup.support_units
#print axioms ECIdentity.MainReduction.Setup.covers
#print axioms ECIdentity.MainReduction.positive_query
#print axioms ECIdentity.MainReduction.outcome
#print axioms ECIdentity.MainReduction.odd_component

