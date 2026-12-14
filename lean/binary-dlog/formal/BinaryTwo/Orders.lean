import BinaryTwo.Synthetic
import BinaryTwo.Interpolation
import Mathlib.LinearAlgebra.Prod

/-!
# Reading minimum root orders from an affine solution family

If every listed solution has a root of order at least `k+1`, the
corresponding power of the linear factor divides the chosen component
of every linear combination. A feasible solution of order exactly `k`
therefore forces some listed solution to attain the minimum. This argument
works for either component and for any field.
-/

namespace BinaryTwo.Orders

open Polynomial

variable {K : Type*} [Field K] {d s k : ℕ}
  {Ω : Finset K} {R : K → K}

section Span

variable {M J : Type*} [AddCommGroup M] [Module K M]

/-- Divisibility of any linear projection is preserved by linear span. -/
theorem dvd_span (π : M →ₗ[K] K[X]) (A : K[X]) {T : Set M}
    (hdiv : ∀ x ∈ T, A ∣ π x) {y : M} (hy : y ∈ Submodule.span K T) :
    A ∣ π y := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact hdiv x hx
  | zero => rw [map_zero]; exact dvd_zero _
  | add x y _ _ hx hy => rw [map_add]; exact dvd_add hx hy
  | smul a x _ hx => rw [map_smul,smul_eq_C_mul]; exact dvd_mul_of_dvd_right hx _

/-- A finite minimum with value zero for an empty list. The proof below
rules out the empty case whenever a nonzero witness exists. -/
def readMin (l : List J) (ord : J → ℕ) : ℕ := ((l.map ord).min?).getD 0

/-- A witness in the span rules out a strictly larger finite minimum.
No independence of the supplied list is required. -/
theorem readMin_eq (l : List J) (repr : J → M) (π : M →ₗ[K] K[X])
    (ord : J → ℕ) (ξ : K)
    (ho : ∀ p ∈ l, ord p = (π (repr p)).rootMultiplicity ξ)
    (hmin : ∀ p ∈ l, k ≤ ord p)
    {y : M} (hy : y ∈ Submodule.span K {z | ∃ p ∈ l, repr p = z})
    (hn : π y ≠ 0) (he : (π y).rootMultiplicity ξ = k) :
    readMin l ord = k := by
  have hm : k ∈ l.map ord := by
    by_contra hk
    have hd : (X - C ξ)^(k+1) ∣ π y := by
      apply dvd_span π _ _ hy
      rintro _ ⟨p,hp,rfl⟩
      have hne : ord p ≠ k := fun e => hk (List.mem_map.mpr ⟨p,hp,e⟩)
      have hgt := lt_of_le_of_ne (hmin p hp) (Ne.symm hne)
      rw [ho p hp] at hgt
      exact (pow_dvd_pow _ hgt).trans (pow_rootMultiplicity_dvd _ ξ)
    have hlt := (le_rootMultiplicity_iff hn).mpr hd
    omega
  have hv : (l.map ord).min? = some k := by
    apply List.min?_eq_some_iff.mpr
    refine ⟨hm,?_⟩
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact hmin p hp
  rw [readMin,hv]
  rfl

end Span

/-- The mathematical version, for a list of polynomial pairs. -/
noncomputable def polynomialMin (l : List (K[X] × K[X]))
    (π : K[X] × K[X] →ₗ[K] K[X]) (ξ : K) : ℕ :=
  readMin l (fun p => (π p).rootMultiplicity ξ)

theorem polynomialMin_eq (l : List (K[X] × K[X]))
    (π : K[X] × K[X] →ₗ[K] K[X]) (ξ : K)
    (hl : ∀ p ∈ l, Fits d s Ω R p.1 p.2)
    (hs : ∀ D A, Fits d s Ω R D A → (D,A) ∈ Submodule.span K {z | z ∈ l})
    (hmin : ∀ D A, Fits d s Ω R D A → k ≤ (π (D,A)).rootMultiplicity ξ)
    (htrue : ∃ D A, Fits d s Ω R D A ∧ π (D,A) ≠ 0 ∧
      (π (D,A)).rootMultiplicity ξ = k) : polynomialMin l π ξ = k := by
  obtain ⟨D,A,hf,hn,he⟩ := htrue
  apply readMin_eq l id π _ ξ (fun _ _ => rfl) (fun p hp => hmin _ _ (hl p hp)) _ hn he
  have hsub : {z | z ∈ l} ⊆ {z | ∃ p ∈ l, id p = z} :=
    fun x hx => ⟨x,hx,rfl⟩
  exact Submodule.span_mono hsub (hs D A hf)

variable [DecidableEq K]

/-- Executable first-component minimum. -/
def readD (l : List (Pair d s K)) (ξ : K) : ℕ :=
  readMin l (fun p => Synthetic.read p.1 ξ)

/-- Executable second-component minimum. -/
def readA (l : List (Pair d s K)) (ξ : K) : ℕ :=
  readMin l (fun p => Synthetic.read p.2 ξ)

variable (l : List (Pair d s K))
  (hl : ∀ p ∈ l, Fits d s Ω R (toPoly p).1 (toPoly p).2)
  (hs : ∀ D A, Fits d s Ω R D A →
    (D,A) ∈ Submodule.span K {z | ∃ p ∈ l, toPoly p = z})

include hl hs in
theorem readD_eq (ξ : K)
    (hmin : ∀ D A, Fits d s Ω R D A → k ≤ D.rootMultiplicity ξ)
    (htrue : ∃ D A, Fits d s Ω R D A ∧ D.rootMultiplicity ξ = k) :
    readD l ξ = k := by
  obtain ⟨D,A,hf,he⟩ := htrue
  have ho (p) (hp : p ∈ l) :
      Synthetic.read p.1 ξ = (toPoly p).1.rootMultiplicity ξ :=
    Synthetic.read_eq _ _ (hl p hp).left_ne
  exact readMin_eq l toPoly (LinearMap.fst K K[X] K[X]) _ ξ ho
    (fun p hp => (hmin _ _ (hl p hp)).trans_eq (ho p hp).symm)
    (hs D A hf) hf.left_ne he

include hl hs in
theorem readA_eq (ξ : K) (hne : ∀ D A, Fits d s Ω R D A → A ≠ 0)
    (hmin : ∀ D A, Fits d s Ω R D A → k ≤ A.rootMultiplicity ξ)
    (htrue : ∃ D A, Fits d s Ω R D A ∧ A.rootMultiplicity ξ = k) :
    readA l ξ = k := by
  obtain ⟨D,A,hf,he⟩ := htrue
  have ho (p) (hp : p ∈ l) :
      Synthetic.read p.2 ξ = (toPoly p).2.rootMultiplicity ξ :=
    Synthetic.read_eq _ _ (hne _ _ (hl p hp))
  exact readMin_eq l toPoly (LinearMap.snd K K[X] K[X]) _ ξ ho
    (fun p hp => (hmin _ _ (hl p hp)).trans_eq (ho p hp).symm)
    (hs D A hf) (hne D A hf) he

/-- Force the two coefficient arrays of every solution exactly once.
The same stored lists can be reused at every requested root. -/
def save (l : List (Pair d s K)) : List (List K × List K) :=
  l.map (fun p => (List.ofFn p.1, List.ofFn p.2))

/-- The two vector-valued reads, after a single pass to store the
coefficient lists. The supplied parameters are the linear coefficients
of the unmodified factors. -/
def readSpan (l : List (Pair d s K)) (b : Fin d → K) :
    (Fin d → ℕ) × (Fin d → ℕ) :=
  let cache := save l
  (fun i => readMin cache (fun p => Synthetic.count (-(b i ^ s)⁻¹) (d*s) p.1),
   fun i => readMin cache (fun p => Synthetic.count (-(b i)⁻¹) (d*s) p.2))

@[simp] theorem readSpan_fst (b : Fin d → K) (i : Fin d) :
    (readSpan l b).1 i = readD l (-(b i ^ s)⁻¹) := by
  simp only [readSpan,save,readD,readMin,List.map_map]
  rfl

@[simp] theorem readSpan_snd (b : Fin d → K) (i : Fin d) :
    (readSpan l b).2 i = readA l (-(b i)⁻¹) := by
  simp only [readSpan,save,readA,readMin,List.map_map]
  rfl

omit [Field K] [DecidableEq K] in
theorem save_length : (save l).length = l.length := List.length_map _

omit [Field K] [DecidableEq K] in
theorem save_shape (p : List K × List K) (hp : p ∈ save l) :
    p.1.length = d*s+1 ∧ p.2.length = d*s+1 := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨List.length_ofFn,List.length_ofFn⟩

end BinaryTwo.Orders
