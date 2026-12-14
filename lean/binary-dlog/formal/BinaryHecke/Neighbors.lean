import BinaryHecke.Boundary
import BinaryHecke.SupportIntegral
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Constructing support realizations from integral neighbor lists

The ambient space has arbitrary normalized row indices `Ω`. Only a finite
subset `F` supplies unknowns. Each integral operator is specified by a list
of weighted neighbors at each row. Mapping the weights to the coefficient
ring and looking up the columns gives the precise reduced matrix, including
all multiplicities, zero columns and the row for the prescribed sign.
-/

namespace BinaryHecke.Neighbors

open Module Matrix Support Sparse

variable {R A Ω F I : Type*} [CommRing R] [CommRing A]

/-- Evaluate a list of neighbors as a linear functional on all values. -/
def row : List (Ω × R) → (Ω → R) →ₗ[R] R
  | [] => 0
  | (t,a) :: l => a • LinearMap.proj t + row l

/-- The integral modification sum at every normalized row. -/
def operator (edges : Ω → List (Ω × R)) : End R (Ω → R) :=
  LinearMap.pi (fun t => row (edges t))

theorem operator_apply (edges : Ω → List (Ω × R)) (f : Ω → R) (t : Ω) :
    operator edges f t = ((edges t).map fun e => e.2 * f e.1).sum := by
  change row (edges t) f = _
  induction edges t with
  | nil => simp [row]
  | cons e l ih =>
    rcases e with ⟨x,a⟩
    simp [row,ih]

/-- Column lookup is represented independently of the enumeration order. -/
def Lookup (ι : F ↪ Ω) (tag : Ω → Option F) : Prop :=
  ∀ t c, tag t = some c ↔ ι c = t

/-- Reindex the neighbors, keeping one term for each direction. -/
def rows (tag : Ω → Option F) (ρ : R →+* A) (edges : Ω → List (Ω × R))
    (t : Ω) : List (Option F × A) :=
  (edges t).map (Prod.map tag ρ)

theorem rows_map {B : Type*} [CommRing B] (tag : Ω → Option F)
    (ρ : R →+* A) (π : A →+* B) (edges : Ω → List (Ω × R)) (t : Ω) :
    (rows tag ρ edges t).map (Prod.map id π) = rows tag (π.comp ρ) edges t := by
  simp [rows, List.map_map, Function.comp_def]

variable [DecidableEq Ω] [DecidableEq F] (ι : F ↪ Ω)
  (tag : Ω → Option F) (sg : Ω → List (Ω × R)) (op : I → Ω → List (Ω × R))

/-- A system of reduced rows on the original ambient index type. -/
def system (ρ : R →+* A) (coeff : F → A) (eig : I → A) :
    Sparse.System A F Ω Ω I :=
  Sparse.System.ofNeighbors ι (rows tag ρ sg) (fun i => rows tag ρ (op i)) coeff eig

theorem system_map {B : Type*} [CommRing B] (ρ : R →+* A) (π : A →+* B)
    (coeff : F → A) (eig : I → A) :
    (system ι tag sg op ρ coeff eig).map π =
      system ι tag sg op (π.comp ρ) (π ∘ coeff) (π ∘ eig) := by
  simp only [system, Sparse.System.ofNeighbors_map, rows_map]

variable [Fintype F]

omit [DecidableEq F] in
theorem lookup_apply (ht : Lookup ι tag) (x : F → A) (t : Ω) :
    (tag t).elim 0 x = (extendZero A ι *ᵥ x) t := by
  cases he : tag t with
  | none =>
    have hout : t ∉ Set.range ι := by
      rintro ⟨c,hc⟩
      have h := (ht t c).mpr hc
      simp [he] at h
    change 0 = extendZero A ι t ⬝ᵥ x
    rw [extendZero_outside ι t hout, zero_dotProduct]
  | some c =>
    rw [← (ht t c).mp he, extendZero_inside]
    rfl

/-- Compression and scalar reduction give exactly the same operator
values as first applying the integral operator to any lift. -/
theorem reduced_operator (ht : Lookup ι tag) (ρ : R →+* A)
    (edges : Ω → List (Ω × R)) {x : F → A} {f : Ω → R}
    (hf : ρ ∘ f = extendZero A ι *ᵥ x) :
    ρ ∘ operator edges f = weightedMatrix (rows tag ρ edges) *ᵥ x := by
  funext t
  rw [Function.comp_apply, operator_apply, map_list_sum, weightedMatrix_mulVec]
  simp only [rows, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨s,a⟩ _
  change ρ (a * f s) = ρ a * (tag s).elim 0 x
  rw [map_mul, lookup_apply ι tag ht]
  exact congrArg (ρ a * ·) (congrFun hf s)

omit [DecidableEq F] in
theorem support_extension (f : Ω → A) (hf : ∀ t ∉ Set.range ι, f t = 0) :
    f = extendZero A ι *ᵥ (f ∘ ι) := by
  funext t
  by_cases ht : t ∈ Set.range ι
  · obtain ⟨c,rfl⟩ := ht
    rw [extendZero_inside]
    rfl
  · rw [hf t ht]
    change 0 = extendZero A ι t ⬝ᵥ _
    rw [extendZero_outside ι t ht, zero_dotProduct]

/-- Deterministic column lookup given the list of all support positions. -/
def column (columns : List F) (t : Ω) : Option F :=
  columns.find? (fun c => decide (ι c = t))

omit [Fintype F] [DecidableEq F] in
theorem column_correct (columns : List F) (hall : ∀ c, c ∈ columns) :
    Lookup ι (column ι columns) := by
  intro t c
  unfold column
  constructor
  · intro h
    have h' := List.find?_some h
    exact of_decide_eq_true h'
  · intro hc
    cases he : columns.find? (fun a => decide (ι a = t)) with
    | none => exact False.elim ((List.find?_eq_none.mp he c (hall c)) (decide_eq_true hc))
    | some a =>
      have he' := List.find?_some he
      have ha : ι a = t := of_decide_eq_true he'
      rw [ι.injective (ha.trans hc.symm)]

omit [Fintype F] in
/-- For the two explicit row cutoffs the verification only uses the
degree inequalities for the original neighbors, before column lookup. -/
theorem covers {X : Type*} (H : Boundary.Height Ω) (ht : Lookup ι tag)
    (d : I → ℕ) (hd : ∀ i, d i ≤ 11) (hsupp : ∀ c, H.r (ι c) ≤ 1)
    (hs : ∀ x, ∀ e ∈ sg x, x = e.1 ∨ H.neighbor 2 x e.1)
    (ho : ∀ i x, ∀ e ∈ op i x, H.neighbor (d i) x e.1)
    (test : X → Ω) (hcover : ∀ x, H.tested x → x ∈ Set.range test)
    (ρ : R →+* A) (coeff : F → A) (eig : I → A) :
    (system ι tag sg op ρ coeff eig).Covers test test := by
  apply H.covers ι _ _ _ _ d hd hsupp _ _ test hcover
  · intro x c a he
    obtain ⟨e,he,hh⟩ := List.mem_map.mp he
    have ht' : ι c = e.1 := (ht e.1 c).mp (congrArg Prod.fst hh)
    rw [ht']
    exact hs x e he
  · intro i x c a he
    obtain ⟨e,he,hh⟩ := List.mem_map.mp he
    have ht' : ι c = e.1 := (ht e.1 c).mp (congrArg Prod.fst hh)
    rw [ht']
    exact ho i x e he

variable {S C : Type*} [AddCommGroup S] [Module A S] [Module R S]
  [AddCommGroup C] [Module R C] [Algebra R A]
  {K : (Ω → R) →ₗ[R] C} {τ : End R (Ω → R)}

/-- Evaluate the reduced cusp module on the chosen columns. -/
def inclusion (ev : S →ₗ[A] Ω → A) : S →ₗ[A] F → A :=
  (LinearMap.funLeft A A ι).comp ev

/-- Apply one coefficient reduction to every value. -/
def reduce (R A Ω : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    (Ω → R) →ₗ[R] Ω → A := (Algebra.linearMap R A).compLeft Ω

/-- The full row system meets the support compatibility conditions as
soon as the operator lists are correct and the integral cusp vectors
are supported on the given columns. -/
def restriction (ht : Lookup ι tag) (coeff : F → A) (eig : I → A)
    (p : cusp K τ →ₗ[R] S) (ev : S →ₗ[A] Ω → A)
    (hred : Function.Surjective (algebraMap R A))
    (hev : ∀ f, ev (p f) = algebraMap R A ∘ f.val)
    (hsupp : ∀ f : cusp K τ, ∀ t ∉ Set.range ι, f.val t = 0)
    (hsg : ∀ f, operator sg f = τ f + f) :
    Restriction (system ι tag sg op (algebraMap R A) coeff eig).frame
      (inclusion ι ev) K τ (fun i => operator (op i)) (Ω → A) where
  obs := LinearMap.id
  injective := Function.injective_id
  red := reduce R A Ω
  onCusp := p
  compatible := by
    intro f
    change algebraMap R A ∘ f.val = extendZero A ι *ᵥ (ev (p f) ∘ ι)
    rw [hev]
    apply support_extension
    intro t h
    rw [Function.comp_apply, hsupp f t h, map_zero]
  lift := by
    intro x
    choose f hf using fun t => hred ((extendZero A ι *ᵥ x) t)
    exact ⟨f, funext hf⟩
  signed := by
    intro f x hf hs
    have h : reduce R A Ω (operator sg f) = 0 :=
      (reduced_operator ι tag ht (algebraMap R A) sg (x := x) (f := f) hf).trans hs
    rw [hsg, map_add] at h
    exact eq_neg_iff_add_eq_zero.mpr h
  actions := by
    intro i f x hf
    exact reduced_operator ι tag ht (algebraMap R A) (op i) (x := x) (f := f) hf

/-- A quotient of the coefficient ring gives a surjective base change
map on every module. No flatness is needed. -/
theorem baseChange_surjective {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (hred : Function.Surjective (algebraMap R A)) {p : M →ₗ[R] N}
    (hp : IsBaseChange A p) : Function.Surjective p := by
  intro y
  refine hp.inductionOn y (fun t => ∃ x, p x = t) ⟨0, map_zero p⟩
    (fun x => ⟨x,rfl⟩) ?_ ?_
  · rintro a y ⟨x,rfl⟩
    obtain ⟨r,rfl⟩ := hred a
    exact ⟨r • x, by rw [map_smul, IsScalarTower.algebraMap_smul]⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨x',rfl⟩
    exact ⟨x+x', map_add p x x'⟩

omit [DecidableEq Ω] in
theorem reduce_kernel (r : R)
    (hker : ∀ z, algebraMap R A z = 0 ↔ r ∣ z)
    (f : Ω → R) (h : reduce R A Ω f = 0) : ∃ x, r • x = f := by
  have he (t : Ω) : r ∣ f t := (hker _).mp (congrFun h t)
  choose x hx using he
  exact ⟨x, funext (fun t => (hx t).symm)⟩

variable [IsScalarTower R A S] {T : Type*} [CommRing T] [Algebra R T] [Module T S]

/-- A complete realization for the sparse system. A single scalar kernel
identity controls reduction on the entire ambient function space. The
hypothesis `hact` expresses preservation of the integral lattice and
compatibility of its action with the indicated reduction. -/
def realization (ht : Lookup ι tag) (coeff : F → A) (eig : I → A)
    (p : cusp K τ →ₗ[R] S) (ev : S →ₗ[A] Ω → A)
    (hred : Function.Surjective (algebraMap R A)) (hp : IsBaseChange A p)
    (hev : ∀ f, ev (p f) = algebraMap R A ∘ f.val)
    (hsupp : ∀ f : cusp K τ, ∀ t ∉ Set.range ι, f.val t = 0)
    (hsg : ∀ f, operator sg f = τ f + f)
    (w : S →ₗ[A] A) (χ : T →ₐ[R] A) (v : I → T)
    (r : R) (hr : Function.Injective fun x : R => r * x)
    (hC : Function.Injective fun c : C => r • c)
    (hker : ∀ z, algebraMap R A z = 0 ↔ r ∣ z)
    (hw : ∀ f, coeff ⬝ᵥ (ev (p f) ∘ ι) = w (p f))
    (heig : ∀ i, eig i = χ (v i))
    (hact : ∀ i f, ∃ g : cusp K τ, g.val = operator (op i) f.val ∧ p g = v i • p f)
    (h₂ : IsUnit (2:A)) (i j : I) (hu : IsUnit (eig i - eig j))
    (hτ : Function.Involutive τ)
    (hi : ∀ f, τ (operator (op i) f) = operator (op i) (τ f))
    (hj : ∀ f, τ (operator (op j) f) = operator (op j) (τ f))
    (hk : ∀ f, K (operator (op i) f) = K (operator (op j) f)) :
    Support.Realization (system ι tag sg op (algebraMap R A) coeff eig).frame w χ v := by
  let H := restriction ι tag sg op ht coeff eig p ev hred hev hsupp hsg
  have hX : Function.Injective fun x : Ω → R => r • x := by
    intro x y h
    exact funext fun t => hr (congrFun h t)
  have hann (s : S) : r • s = 0 := by
    rw [← IsScalarTower.algebraMap_smul A, (hker r).mpr dvd_rfl, zero_smul]
  refine H.realization w χ v r hX hC (reduce_kernel r hker)
    (baseChange_surjective hred hp) hann (extendZero_injective ι) ?_ hw heig
    ?_ h₂ i j hu hτ hi hj hk
  · intro f
    have he : reduce R A Ω (operator sg f.val) = 0 := by
      rw [hsg, (mem_cusp.mp f.property).2, neg_add_cancel, map_zero]
    exact (reduced_operator ι tag ht (algebraMap R A) sg
      (x := inclusion ι ev (p f)) (f := f.val) (H.compatible f)).symm.trans he
  · intro l f
    obtain ⟨g,hg,hg'⟩ := hact l f
    change H.red (operator (op l) f.val) =
      H.obs (extendZero A ι *ᵥ inclusion ι ev (v l • p f))
    rw [← hg, ← hg']
    exact H.compatible g


omit [Fintype F] [DecidableEq Ω] [DecidableEq F] in
/-- On an unstable class one of the constant terms is a one-element
average. Such a class cannot carry a nonzero cusp value. -/
theorem support_of_singletons
    (hs : ∀ t ∉ Set.range ι, ∃ L : C →ₗ[R] R, ∀ f, L (K f) = f t)
    (f : cusp K τ) (t : Ω) (ht : t ∉ Set.range ι) : f.val t = 0 := by
  obtain ⟨L,hL⟩ := hs t ht
  rw [← hL f.val, (mem_cusp.mp f.property).1, map_zero]

omit [DecidableEq F] [DecidableEq Ω] in
/-- Bounded support gives a finite free lattice over a principal ideal
domain, even though the ambient set of normalized rows may be infinite. -/
theorem cusp_finite_free [IsDomain R] [IsPrincipalIdealRing R]
    (hsupp : ∀ f : cusp K τ, ∀ t ∉ Set.range ι, f.val t = 0) :
    Module.Finite R (cusp K τ) ∧ Module.Free R (cusp K τ) := by
  let j := (LinearMap.funLeft R R ι).comp (cusp K τ).subtype
  have hj : Function.Injective j := by
    intro f g he
    apply Subtype.ext
    funext t
    by_cases ht : t ∈ Set.range ι
    · obtain ⟨c,rfl⟩ := ht
      exact congrFun he c
    · rw [hsupp _ t ht, hsupp _ t ht]
  let : Module.Finite R (cusp K τ) := Module.Finite.of_injective j hj
  exact ⟨inferInstance, inferInstance⟩

/-- The reduced evaluation map is determined by scalar extension of
ordinary pointwise reduction on integral cusp functions. -/
noncomputable def evaluation {p : cusp K τ →ₗ[R] S} (hp : IsBaseChange A p) :
    S →ₗ[A] Ω → A :=
  hp.lift ((reduce R A Ω).comp (cusp K τ).subtype)

omit [DecidableEq Ω] in
theorem evaluation_apply {p : cusp K τ →ₗ[R] S} (hp : IsBaseChange A p)
    (f : cusp K τ) : evaluation hp (p f) = algebraMap R A ∘ f.val :=
  hp.lift_eq _ _

omit [DecidableEq Ω] in
/-- The reduced evaluation map is injective for a principal modulus.
This proves the injection into functions used for Fourier separation. -/
theorem evaluation_injective {p : cusp K τ →ₗ[R] S} (hp : IsBaseChange A p)
    (hred : Function.Surjective (algebraMap R A))
    (r : R) (hr : Function.Injective fun x : R => r * x)
    (hC : Function.Injective fun c : C => r • c)
    (hker : ∀ z, algebraMap R A z = 0 ↔ r ∣ z) :
    Function.Injective (evaluation hp) := by
  suffices h : ∀ s, evaluation hp s = 0 → s = 0 by
    intro s t hs
    exact sub_eq_zero.mp (h (s-t) (by rw [map_sub, hs, sub_self]))
  intro s hs
  obtain ⟨f,rfl⟩ := baseChange_surjective hred hp s
  rw [evaluation_apply] at hs
  obtain ⟨x,hx⟩ := reduce_kernel r hker f.val hs
  have hX : Function.Injective fun z : Ω → R => r • z := by
    intro z z' he
    exact funext fun t => hr (congrFun he t)
  have hx' : r • x ∈ cusp K τ := hx.symm ▸ f.property
  let g : cusp K τ := ⟨x, saturated hX hC hx'⟩
  have he : r • g = f := Subtype.ext hx
  rw [← he, map_smul, ← IsScalarTower.algebraMap_smul A, (hker r).mpr dvd_rfl, zero_smul]

end BinaryHecke.Neighbors
