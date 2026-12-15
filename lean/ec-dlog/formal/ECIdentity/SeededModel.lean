import ECIdentity.TateParameter
import ECIdentity.NodalPrimes
import ECIdentity.TateModel
import ECIdentity.MainReduction

/-!
# Assembling the auxiliary model using bounded prime seeds

The finite data at the nodal fibre determine the horizontal Tate
parameters and both vertical roots. The chart is constructed from those
data over the chosen auxiliary prime. Only the individual geometric net
identities in TateModel.Geometry are left to identify the formal values
with the open specializations.
-/

noncomputable section

namespace ECIdentity.SeededModel

open Finset NodalPrimes Reassembly MixedRecovery Synthesis
open JetHeight (Var)
open SplitFibre (abscissa centers familyTate tateT)
open TateChange (parameters scale_unit)
open TateParameter (normalizeX)
open NodalDet (branchParameter)
open PowerSeries (constantCoeff)

variable {ι F : Type*} [Fintype ι] [Field F] {ℓ : ℕ}
variable (Y : Encoding F) (s : Seeds ι) (x : Var ι → F)

abbrev family := Y.family (centers s.seed) x

section Parameters
variable [Fact ℓ.Prime] (hℓ : floorBound ι < ℓ)

include hℓ in
/-- The initial parameter also determines the branch of the ordinate,
even though its lift is obtained just from the abscissa. -/
theorem unique_lift (i : ι) (e : Bool) :
    ∃! U : (PowerSeries (ZMod ℓ))ˣ,
      constantCoeff U.val = branchParameter (s.seed i : ZMod ℓ) e ∧
      TateAddition.IsSeriesX (tateT Y s.seed x ℓ) U
        (normalizeX (familyTate Y s.seed x ℓ) (abscissa ℓ (family Y s x) i)) := by
  obtain ⟨hn,h₁,h₂,hx⟩ := s.signs hℓ i e
  let z := branchParameter (s.seed i : ZMod ℓ) e
  let c := Units.mk0 z hn
  have he : (1-c.val)^2 * constantCoeff (abscissa ℓ (family Y s x) i) = c.val := by
    rw [family, SplitFibre.abscissa_start]
    change (1-z)^2*(s.centers i : ZMod ℓ) = z
    rw [← hx, NodalDet.nodalX]
    exact mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h₁.symm))
  exact TateParameter.exists_unique_family (familyTate Y s.seed x ℓ)
    (abscissa ℓ (family Y s x) i) c he (isUnit_iff_ne_zero.mpr h₂)

def arg (i : ι) (e : Bool) : (PowerSeries (ZMod ℓ))ˣ :=
  Classical.choose (unique_lift Y s x hℓ i e).exists

theorem arg_base (i : ι) (e : Bool) :
    constantCoeff (arg Y s x hℓ i e).val = branchParameter (s.seed i : ZMod ℓ) e :=
  (Classical.choose_spec (unique_lift Y s x hℓ i e).exists).1

theorem arg_X (i : ι) (e : Bool) :
    TateAddition.IsSeriesX (tateT Y s.seed x ℓ) (arg Y s x hℓ i e)
      (normalizeX (familyTate Y s.seed x ℓ) (abscissa ℓ (family Y s x) i)) :=
  (Classical.choose_spec (unique_lift Y s x hℓ i e).exists).2

def coords : TateModel.Coordinates (abscissa ℓ (family Y s x)) where
  t := tateT Y s.seed x ℓ
  ht := SplitFibre.tateT_zero Y s.seed x ℓ
  linear := by rw [SplitFibre.tateT_linear]; exact neg_ne_zero.mpr one_ne_zero
  γ := (scale_unit (familyTate Y s.seed x ℓ)).unit
  offset := parameters (familyTate Y s.seed x ℓ) .r
  X i := normalizeX (familyTate Y s.seed x ℓ) (abscissa ℓ (family Y s x) i)
  x_eq _ := TateParameter.normalizeX_eq _ _
  U := arg Y s x hℓ
  uniform := arg_X Y s x hℓ

theorem inverse_branch (i : ι) : arg Y s x hℓ i false = (arg Y s x hℓ i true)⁻¹ := by
  let u := arg Y s x hℓ i true
  have hu : constantCoeff u.val = branchParameter (s.seed i : ZMod ℓ) true :=
    arg_base Y s x hℓ i true
  have hv : constantCoeff u⁻¹.val = branchParameter (s.seed i : ZMod ℓ) false := by
    apply (u.isUnit.map constantCoeff).mul_left_cancel
    rw [← map_mul, Units.mul_inv, map_one, hu]
    obtain ⟨h₀,h₁,_⟩ := s.seed_regular hℓ i
    simp only [branchParameter, if_true, Bool.false_eq_true, if_false]
    have h₁' := sub_ne_zero.mpr h₁
    field_simp
  exact (unique_lift Y s x hℓ i false).unique
    ⟨arg_base _ _ _ _ _ _,arg_X _ _ _ _ _ _⟩
    ⟨hv,TateParameter.inverse_parameter (arg_X Y s x hℓ i true)⟩

end Parameters


section Coordinates
variable [LinearOrder ι] [Fact ℓ.Prime] (hℓ : floorBound ι < ℓ)

abbrev split : SplitFibre.Split ℓ (family Y s x) :=
  SplitFibre.primeSplit Y x ℓ Fact.out s hℓ

/-- The two lifts picked using their actual simple roots have the
same initial branch as the Tate units. -/
theorem initial_match (i : ι) (e : Bool) :
    NodalDet.nodalY (constantCoeff ((coords Y s x hℓ).U i e).val) =
      constantCoeff ((split Y s x hℓ).y i e) := by
  obtain ⟨h₀,h₁,_⟩ := s.seed_regular hℓ i
  rw [split,SplitFibre.primeSplit_start]
  change NodalDet.nodalY (constantCoeff (arg Y s x hℓ i e).val) = _
  rw [arg_base]
  exact (NodalDet.branch_coordinates _ h₀ h₁ e).2.2

end Coordinates

variable [LinearOrder ι] {a B d h k : ℕ}

/-- A finite list of geometric identities at the chosen prime. The
coordinate system, the branches and all scale units are specified. -/
def GeometricAt (M : Product ι B d h k) (ℓ : ℕ) (hp : ℓ.Prime) (hℓ : floorBound ι < ℓ) :
    Prop :=
  letI : Fact ℓ.Prime := ⟨hp⟩
  TateModel.Geometry M (split Y s x hℓ) (coords Y s x hℓ)

def build (M : Product ι B d h k) (J : Fin a → ℕ) (b : Fin a → F)
    (ℓ : ℕ) (hp : ℓ.Prime) (hℓ : floorBound ι < ℓ) (G : GeometricAt Y s x M ℓ hp hℓ) :
    Model M (M.truncation Y univ J) ℓ (family Y s x) (fun j => Y.lift 1 (b j)) :=
  letI : Fact ℓ.Prime := ⟨hp⟩
  TateModel.at_precision M (split Y s x hℓ) (coords Y s x hℓ) Y b J G


open Joint (flatBox Mode)

def GridReplies (B d h k ℓ K : ℕ) (A : Approx d h k) : Prop :=
  let r := Fourier.precision ℓ (2*K+B+2) (8*d-1)
  (∀ u, ExactNode.Grid (r + 2 * Nat.clog 2 ℓ + 4 + 1) (A.root u)) ∧
    ∀ m p, ExactNode.Grid (r + 1) (A.phase m p)

omit [LinearOrder ι] in
/-- The accuracy condition has dyadic solutions. This asserts no cost
bound on obtaining the approximations. -/
theorem available_replies {M : Product ι B d h k} {K N : ℕ} {u : Digits.Word B d} {l : Fin d}
    {G : Table ℓ d h k} {hp : ℓ.Prime} (hg : G.valid hp M K N u l) :
    ∃ A : Approx d h k, G.accurate M K u l A ∧ GridReplies B d h k ℓ K A := by
  letI : Fact ℓ.Prime := ⟨hp⟩
  let box := fun e : Mode k => flatBox K h M.b e u l
  obtain ⟨W,_,hW,_,hW',_⟩ := ExactNode.dyadic_witnesses ℓ (2*K+B+2) (8*d-1)
    (∅ : Finset (Joint.Axis d h k → ℤ))
  choose V A hv ha hv' ha' using fun e =>
    ExactNode.dyadic_witnesses ℓ (2*K+B+2) (8*d-1) (box e)
  exact ⟨⟨W,A⟩,⟨hW,fun e z _ => (ha e).specialize (hg.degree e z)⟩,hW',ha'⟩

variable {M : Product ι B d h k} {J : Fin a → ℕ} {b : Fin a → F}
variable {u : Digits.Word B d} {l : Fin d} {S : Finset ℕ}
variable {A : Fibre x} {answer : F}

/-- A concrete finite computation, with an explicit admissible set of
dyadic replies. The output identity holds for every accurate collection
of replies, whether dyadic or not. -/
def Reads (A : Fibre x) (M : Product ι B d h k) (J : Fin a → ℕ)
    (u : Digits.Word B d) (l : Fin d) (b : Fin a → F)
    (S : Finset ℕ) (hS : ∀ i ∈ S, i.Prime) (hf : ∀ i ∈ S, floorBound ι < i)
    (answer : F) : Prop :=
  let K := M.truncation Y univ J
  let N := Uniform.budget K M J
  ∀ geom : ∀ i hi, GeometricAt Y s x M i (hS i hi) (hf i hi),
    let P := fun i hi => build Y s x M J b i (hS i hi) (hf i hi) (geom i hi)
    ∃ G : ∀ i : ℕ, i ∈ S → Batch ι i d h k,
      (∀ i hi ε, (G i hi ε).valid (hS i hi) M K N u l) ∧
      (∀ i hi ε, ∃ R, (G i hi ε).accurate M K u l R ∧ GridReplies B d h k i K R) ∧
      ∀ R : ∀ i : ℕ, i ∈ S → Replies ι d h k,
        (∀ i hi ε, (G i hi ε).accurate M K u l (R i hi ε)) →
        let data := Mixed.allData
          (fun i hi => (P i hi).combine (hS i hi) (G i hi) (R i hi))
        readValue K S (fun i => join K (data i)) Y.α /
            (A.φ (JetQuotient.delta ι)^M.exponent * ∏ j, b j ^ J j) =
          answer

theorem certified (hS : ∀ i ∈ S, i.Prime) (hf : ∀ i ∈ S, floorBound ι < i)
    (r : RecoveryOf Y A M J u l b (centers s.seed)
      (Uniform.budget (M.truncation Y univ J) M J) S hS answer) :
    Reads Y s x A M J u l b S hS hf answer := by
  intro geom P
  obtain ⟨G,hG,hR⟩ := r P
  exact ⟨G,hG,fun i hi ε => available_replies (hG i hi ε),hR⟩

section Prefix

open Digits Radix
attribute [local instance] Pullback.colOrder

variable {w : Word B d} {f : ℕ → F} {y : JetHeight.Var (Col d) → F}

def sizeBound (Y : Encoding F) (d : ℕ) := 1 + top (Col d)^2 + Y.m*Y.p

/-- The prime set is selected before the local geometric identities.
An arbitrary additional lower bound is allowed for interpolation. -/
def fragment (Y : Encoding F) (s : Seeds (Col d)) (A : Stage w)
    (T : Fibre y) (g : Edge.Label d → Fˣ)
    (j : Edge.Step w) (u : Word B d) (l : Fin d) (answer : F) : Prop :=
  let M := A.forms j u l
  let K := M.truncation Y univ A.limits
  let r := M.bits univ A.limits (sizeBound Y d) + 4
  ∀ extra : ℕ,
    let H₀ := max (Uniform.threshold K M A.limits) (max (floorBound (Col d)) extra)
    ∃ (S : Finset ℕ) (hS : ∀ i ∈ S, i.Prime) (hf : ∀ i ∈ S, floorBound (Col d) < i),
      S.card = r ∧
      (∀ i ∈ S, H₀ < i ∧ i ≠ Y.p ∧ i ≤ PrimeSupply.limit (H₀+1+1+r)) ∧
      Reads Y s y T M A.limits u l (Stage.bases g) S hS hf answer

theorem of_fragment (Y : Encoding F) (s : Seeds (Col d))
    {A : Stage w} {T : Fibre y} {g : Edge.Label d → Fˣ}
    {j : Edge.Step w} {u : Word B d} {l : Fin d}
    (ha : A.CertifiedFragment T g Y (centers s.seed) (sizeBound Y d) j u l answer) :
    fragment Y s A T g j u l answer := by
  intro extra H₀
  obtain ⟨S,hS,hcard,hl,hR⟩ := ha {Y.p} (max (floorBound (Col d)) extra)
  have hf : ∀ i ∈ S, floorBound (Col d) < i := fun i hi =>
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (hl i hi).1
  exact ⟨S,hS,hf,hcard,fun i hi => by simpa only [mem_singleton, card_singleton] using hl i hi,
    certified Y s y hS hf hR⟩

def finite_prefixes (Y : Encoding F) (w : Word B d) (f : ℕ → F) : Prop :=
  ∃ (s : Seeds (Col d)) (A : Stage w) (y : JetHeight.Var (Col d) → F)
    (T : Fibre y) (g : Edge.Label d → Fˣ),
    ∀ m (hm : m < B^d),
      Fintype.card (Fin d × Edge.Step w) ≤ 2*d^2 ∧
      ∃ R : Fin d → Edge.Step w → F,
        (∀ l j, fragment Y s A T g j (digits B d m hm) l (R l j)) ∧
        (∑ i ∈ range m, f i) = ∑ l, ∑ j, R l j

/-- Apply to either of the two Covers in MainReduction.odd_component.
A single bounded assignment of seeds suffices for every prefix.
For each prime only GeometricAt and the stated approximation accuracies
remain in Reads. -/
theorem from_covers (Y : Encoding F) (hc : MainReduction.Covers w f) :
    finite_prefixes Y w f := by
  obtain ⟨s⟩ := NodalPrimes.available (Col d)
  obtain ⟨A,y,T,g,hg⟩ := hc
  refine ⟨s,A,y,T,g,?_⟩
  intro m hm
  obtain ⟨hsize,R,hR,he⟩ := hg Y (centers s.seed) (sizeBound Y d)
    (by unfold sizeBound; omega) (s.bounded_centers Y) m hm
  exact ⟨hsize,R,fun l j => of_fragment Y s (hR l j),he⟩

end Prefix

end ECIdentity.SeededModel

#print axioms ECIdentity.SeededModel.unique_lift
#print axioms ECIdentity.SeededModel.arg_base
#print axioms ECIdentity.SeededModel.arg_X
#print axioms ECIdentity.SeededModel.inverse_branch
#print axioms ECIdentity.SeededModel.initial_match
#print axioms ECIdentity.SeededModel.available_replies
#print axioms ECIdentity.SeededModel.certified
#print axioms ECIdentity.SeededModel.of_fragment
#print axioms ECIdentity.SeededModel.from_covers

