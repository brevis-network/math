import ECIdentity.BaseReduction

/-!
# Prefix recovery with geometric inputs only in characteristic zero

The output statements do not quantify over local models or geometric
identities in residue characteristic. A single rational comparison
and one odd multiplication law suffice for the chosen tuple, regardless
of the prefix, auxiliary primes, or truncation lengths.

The tables and the dyadic replies in this file are finite mathematical
data. Their existence does not constitute an algorithmic cost bound.
-/

noncomputable section

namespace ECIdentity.RationalPrefix

open Finset Synthesis Reassembly NodalPrimes MixedRecovery Digits
open BaseReduction (Ordinary Multiplication geometric)
open SeededModel (GridReplies sizeBound)

variable {F ι : Type*} [Field F] [Fintype ι] [LinearOrder ι] {B d h k a : ℕ}
variable (Y : Encoding F) (s : Seeds ι) (x : JetHeight.Var ι → F)

/-- Direct evaluation at an auxiliary prime needs no geometric proof
as input. Its ordinate branches are the canonical simple-root lifts. -/
def localResult (M : Product ι B d h k) (K ℓ : ℕ)
    (hp : ℓ.Prime) (hf : floorBound ι < ℓ)
    (G : Batch ι ℓ d h k) (A : Replies ι d h k) :
    Mixed.Local M K ℓ (SeededModel.family Y s x) :=
  ⟨(SplitFibre.primeSplit Y x ℓ hp s hf).frame M K,
    fun ε => (G ε).evaluate hp K (A ε)⟩

def Decodes (T : Fibre x) (M : Product ι B d h k) (J : Fin a → ℕ)
    (u : Word B d) (l : Fin d) (b : Fin a → F)
    (I : Finset ℕ) (hp : ∀ i ∈ I, i.Prime) (hf : ∀ i ∈ I, floorBound ι < i)
    (answer : F) : Prop :=
  let K := M.truncation Y univ J
  let N := Uniform.budget K M J
  ∃ G : ∀ i : ℕ, i ∈ I → Batch ι i d h k,
    (∀ i hi ε, (G i hi ε).valid (hp i hi) M K N u l) ∧
    (∀ i hi, (∑ ε : ι → Bool,
        ((univ : Finset (Joint.Mode k)) ×ˢ (G i hi ε).nodes ×ˢ range (i-1)).card) =
      2^Fintype.card ι * 4^k * (K*N+1) * (i-1)) ∧
    (∃ R : ∀ i : ℕ, i ∈ I → Replies ι d h k, ∀ i hi ε,
        (G i hi ε).accurate M K u l (R i hi ε) ∧ GridReplies B d h k i K (R i hi ε)) ∧
    ∀ R : ∀ i : ℕ, i ∈ I → Replies ι d h k,
      (∀ i hi ε, (G i hi ε).accurate M K u l (R i hi ε)) →
      let data := Mixed.allData (fun i hi =>
        localResult Y s x M K i (hp i hi) (hf i hi) (G i hi) (R i hi))
      readValue K I (fun i => join K (data i)) Y.α /
          (T.φ (JetQuotient.delta ι)^M.exponent * ∏ j, b j ^ J j) =
        answer

theorem decode {T : Fibre x} {M : Product ι B d h k} {J : Fin a → ℕ}
    {u : Word B d} {l : Fin d} {b : Fin a → F}
    {I : Finset ℕ} {hp : ∀ i ∈ I, i.Prime} {hf : ∀ i ∈ I, floorBound ι < i}
    {answer : F}
    (ho : Ordinary Y s x) (hm : Multiplication Y s x M.first)
    (hr : SeededModel.Reads Y s x T M J u l b I hp hf answer) :
    Decodes Y s x T M J u l b I hp hf answer := by
  obtain ⟨G,hG,hR,he⟩ := hr (fun i hi => geometric Y s x M ho hm (hp i hi) (hf i hi))
  choose R hR' using hR
  exact ⟨G,hG,fun i hi => Uniform.phase_count (hp i hi) (hG i hi),⟨R,hR'⟩,he⟩

open Radix
attribute [local instance] Pullback.colOrder

variable {w : Word B d} {y : JetHeight.Var (Col d) → F}
variable {g : Edge.Label d → Fˣ} {T : Fibre y} {A : Stage w} {f : ℕ → F}

/-- There is no implication from a local model in this statement. -/
def Piece (s : Seeds (Col d)) (A : Stage w) (T : Fibre y) (g : Edge.Label d → Fˣ)
    (j : Edge.Step w) (u : Word B d) (l : Fin d) (answer : F) : Prop :=
  let M := A.forms j u l
  let K := M.truncation Y univ A.limits
  let r := M.bits univ A.limits (sizeBound Y d) + 4
  ∀ extra : ℕ,
    let H₀ := max (Uniform.threshold K M A.limits) (max (floorBound (Col d)) extra)
    ∃ (I : Finset ℕ) (hp : ∀ i ∈ I, i.Prime) (hf : ∀ i ∈ I, floorBound (Col d) < i),
      I.card = r ∧
      (∀ i ∈ I, H₀ < i ∧ i ≠ Y.p ∧ i ≤ PrimeSupply.limit (H₀+1+1+r)) ∧
      Decodes Y s y T M A.limits u l (Stage.bases g) I hp hf answer

theorem piece (s : Seeds (Col d)) {j : Edge.Step w} {u : Word B d} {l : Fin d} {answer : F}
    (ho : Ordinary Y s y) (hm : Multiplication Y s y (first A.hd))
    (hr : SeededModel.fragment Y s A T g j u l answer) :
    Piece Y s A T g j u l answer := by
  intro extra
  obtain ⟨I,hp,hf,hc,hb,he⟩ := hr extra
  exact ⟨I,hp,hf,hc,hb,decode Y s y ho hm he⟩

def Prefixes (w : Word B d) (f : ℕ → F) : Prop :=
  ∃ (s : Seeds (Col d)) (A : Stage w) (y : JetHeight.Var (Col d) → F)
    (T : Fibre y) (g : Edge.Label d → Fˣ),
    ∀ m (hm : m < B^d),
      Fintype.card (Fin d × Edge.Step w) ≤ 2*d^2 ∧
      ∃ V : Fin d → Edge.Step w → F,
        (∀ l j, Piece Y s A T g j (digits B d m hm) l (V l j)) ∧
        (∑ i ∈ range m, f i) = ∑ l, ∑ j, V l j

/-- It suffices to settle the two characteristic-zero statements once,
on the tuple selected for all future prefix calls. -/
theorem selected (hc : MainReduction.Covers w f) :
    ∃ (s : Seeds (Col d)) (i : Col d) (y : JetHeight.Var (Col d) → F),
      Ordinary Y s y → Multiplication Y s y i → Prefixes Y w f := by
  obtain ⟨ss,P,z,Z,b,hz⟩ := SeededModel.from_covers Y hc
  refine ⟨ss,first P.hd,z,?_⟩
  intro ho hm
  refine ⟨ss,P,z,Z,b,?_⟩
  intro m h
  obtain ⟨hs,V,hv,he⟩ := hz m h
  exact ⟨hs,V,fun l j => piece Y ss ho hm (hv l j),he⟩

/-- A uniform input independent of all auxiliary primes and all
numerical replies. It is stated solely over the rational series ring. -/
def RationalData (d : ℕ) : Prop :=
  ∀ (s : Seeds (Col d)) (y : JetHeight.Var (Col d) → F),
    Ordinary Y s y ∧ ∀ i, Multiplication Y s y i

theorem prefixes (hY : RationalData Y d) (hc : MainReduction.Covers w f) :
    Prefixes Y w f := by
  obtain ⟨ss,i,z,h⟩ := selected Y hc
  exact h (hY ss z).1 ((hY ss z).2 i)

open MainReduction

variable {κ R L G : Type*} [Fintype κ] [LinearOrder κ]
    [CommRing R] [CommRing L] [IsDomain R] [AddCommGroup G]

/-- Joint interface for both stages in the nontrivial odd component.
The conclusions concerning accuracy hold for any replies with the
stated absolute errors. The geometric inputs, not the computed
prefix values or the auxiliary models, occur as assumptions. -/
theorem odd_component
    {κ₀ R₀ L₀ : Type*} [Fintype κ₀] [LinearOrder κ₀]
    [CommRing R₀] [IsDomain R₀] [CommRing L₀]
    (A₀ : Setup w κ₀ R₀ L₀ F G) (A : Setup w κ R L F G) (u : κ → ℤ)
    (same : A₀.π A₀.e = A.π A.e)
    (hd : 0 < d) (hB : Odd B) (hcap : number w + 1 < B^d)
    (hP : 12*d+6 < addOrderOf (A₀.π A₀.e))
    (h₀ : A₀.Columns 0 hd) (hg : A.Columns u hd)
    (hY : RationalData Y d) :
    let f₀ := A₀.amplitude 0
    let f := A.amplitude u
    Prefixes Y w f₀ ∧ Prefixes Y w f ∧
      (∃! t, Search.Trace f₀ f (number w) t) ∧
      ∀ t, Search.Trace f₀ f (number w) t →
        Outcome w (A₀.π A₀.e) (A.π u) f₀ f t := by
  obtain ⟨h₁,h₂,ht,ho⟩ := MainReduction.odd_component A₀ A u same hd hB hcap hP h₀ hg
  exact ⟨prefixes Y hY h₁,prefixes Y hY h₂,ht,ho⟩

end ECIdentity.RationalPrefix

#print axioms ECIdentity.RationalPrefix.decode
#print axioms ECIdentity.RationalPrefix.piece
#print axioms ECIdentity.RationalPrefix.selected
#print axioms ECIdentity.RationalPrefix.prefixes
#print axioms ECIdentity.RationalPrefix.odd_component

