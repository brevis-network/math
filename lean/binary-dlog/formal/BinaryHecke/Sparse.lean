import BinaryHecke.CRT
import BinaryHecke.SupportBasic

/-!
# Finite matrices for the normalized and tangent systems

The unknown vector uses only the support columns `F`. The operator rows
range over the larger set `X` of one-step neighbors. The sign rows have
their own index type `Y`, so none of them need be dropped. The tangent
system adds a column for each generator in `I`. Both matrices commute with
entrywise change of coefficients.
-/

namespace BinaryHecke.Sparse

open Matrix

variable {A B F X Y I : Type*} [CommRing A] [CommRing B]

/-- Finite matrices specifying the two systems. The sign matrix records
all equations for the chosen sign, e.g. the rows of `W + 1`. -/
structure System (A F X Y I : Type*) where
  extend : Matrix X F A
  sign : Matrix Y F A
  op : I → Matrix X F A
  coeff : F → A
  eig : I → A

/-- One normalizing row, one row per sign constraint and a block of
operator rows for every generator. -/
abbrev Row (X Y I : Type*) := Option (Y ⊕ I × X)

/-- The value one on the normalization row and zero everywhere else. -/
def rhs (A X Y I : Type*) [CommRing A] : Row X Y I → A
  | none => 1
  | some _ => 0

namespace System

variable (D : System A F X Y I)

/-- The matrix for the normalized eigenvector. -/
def main : Matrix (Row X Y I) F A := of fun r =>
  match r with
  | none => D.coeff
  | some (.inl y) => D.sign y
  | some (.inr (i,x)) => D.op i x - D.eig i • D.extend x

/-- Entrywise coefficient change in the original operator data. -/
def map (ρ : A →+* B) : System B F X Y I where
  extend := D.extend.map ρ
  sign := D.sign.map ρ
  op i := (D.op i).map ρ
  coeff := ρ ∘ D.coeff
  eig := ρ ∘ D.eig

theorem map_main (ρ : A →+* B) : D.main.map ρ = (D.map ρ).main := by
  ext r c
  rcases r with _|y|⟨i,x⟩
  · rfl
  · rfl
  · exact (map_sub ρ _ _).trans (congrArg (ρ (D.op i x c) - ·) (map_mul ρ _ _))

variable [Fintype F]

/-- The linear operators represented by the given matrices. -/
def frame : Support.Frame A (F → A) (X → A) (Y → A) I where
  extend := D.extend.mulVecLin
  sign := D.sign.mulVecLin
  op i := (D.op i).mulVecLin
  coeff := {
    toFun := fun x => D.coeff ⬝ᵥ x
    map_add' := fun _ _ => dotProduct_add _ _ _
    map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  eig := D.eig

/-- A row-by-row characterization for arbitrary right-hand sides. -/
theorem main_iff (x : F → A) (b : Row X Y I → A) :
    D.main *ᵥ x = b ↔
      D.frame.sign x = (fun y => b (some (.inl y))) ∧
      D.frame.coeff x = b none ∧
      ∀ i, D.frame.op i x - D.frame.eig i • D.frame.extend x =
        (fun t => b (some (.inr (i,t)))) := by
  have hop (i : I) (t : X) :
      (D.main *ᵥ x) (some (.inr (i,t))) =
      (D.frame.op i x - D.frame.eig i • D.frame.extend x) t := by
    change (D.op i t - D.eig i • D.extend t) ⬝ᵥ x =
      D.op i t ⬝ᵥ x - D.eig i • (D.extend t ⬝ᵥ x)
    rw [sub_dotProduct, smul_dotProduct]
  constructor
  · intro h
    rw [← h]
    exact ⟨rfl, rfl, fun i => funext fun t => (hop i t).symm⟩
  · rintro ⟨hs, hc, he⟩
    funext r
    rcases r with _|y|⟨i,t⟩
    · exact hc
    · exact congrFun hs y
    · exact (hop i t).trans (congrFun (he i) t)

/-- The normalized matrix includes the full sign condition. -/
theorem normalized_iff (x : F → A) :
    D.main *ᵥ x = rhs A X Y I ↔ Support.Normalized D.frame x := by
  rw [D.main_iff]
  change (_ = 0 ∧ _ = 1 ∧ ∀ i, D.frame.op i x - D.frame.eig i • D.frame.extend x = 0) ↔ _
  simp only [sub_eq_zero, Support.Normalized]

variable [DecidableEq I]

/-- The extra scalar columns have a single indicated entry on each
operator row and vanish on sign and normalization rows. -/
def correction (f : F → A) : Matrix (Row X Y I) I A := of fun r =>
  match r with
  | some (.inr (i,x)) => Pi.single i ((D.extend *ᵥ f) x)
  | _ => 0

/-- The homogeneous tangent matrix, with scalar columns moved to the left. -/
def tangent (f : F → A) : Matrix (Row X Y I) (F ⊕ I) A :=
  of fun r => Sum.elim (D.main r) (-(D.correction f r))

theorem map_correction (ρ : A →+* B) (f : F → A) :
    (D.correction f).map ρ = (D.map ρ).correction (ρ ∘ f) := by
  ext r j
  rcases r with _|y|⟨i,x⟩
  · exact map_zero ρ
  · exact map_zero ρ
  · by_cases hj : j = i
    · subst j
      simp only [map_apply, correction, of_apply, Pi.single_eq_same]
      exact ρ.map_mulVec D.extend f x
    · simp only [map_apply, correction, of_apply, Pi.single_eq_of_ne hj, map_zero]

theorem map_tangent (ρ : A →+* B) (f : F → A) :
    (D.tangent f).map ρ = (D.map ρ).tangent (ρ ∘ f) := by
  ext r j
  cases j with
  | inl c => exact congrArg (fun M => M r c) (D.map_main ρ)
  | inr i =>
    change ρ (-(D.correction f r i)) = -((D.map ρ).correction (ρ ∘ f) r i)
    rw [map_neg, ← D.map_correction]
    rfl

variable [Fintype I]

/-- Splitting the columns separates the old equations from their scalar
derivative terms. -/
theorem tangent_mulVec (f : F → A) (z : F ⊕ I → A) :
    D.tangent f *ᵥ z =
      D.main *ᵥ (z ∘ Sum.inl) - D.correction f *ᵥ (z ∘ Sum.inr) := by
  funext r
  change (∑ c, D.tangent f r c * z c) =
    (∑ c, D.main r c * z (.inl c)) - ∑ j, D.correction f r j * z (.inr j)
  rw [Fintype.sum_sum_type]
  simp only [tangent, of_apply, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem correction_iff (f y : F → A) (a : I → A) :
    D.main *ᵥ y = D.correction f *ᵥ a ↔ Support.Tangent D.frame f y a := by
  have hc (i : I) :
      (fun t => (D.correction f *ᵥ a) (some (.inr (i,t)))) = a i • D.frame.extend f := by
    funext t
    change Pi.single i ((D.extend *ᵥ f) t) ⬝ᵥ a = a i * (D.extend *ᵥ f) t
    rw [single_dotProduct, mul_comm]
  have hs : (fun t => (D.correction f *ᵥ a) (some (.inl t))) = 0 := by
    funext t
    exact zero_dotProduct a
  have hn : (D.correction f *ᵥ a) none = 0 := zero_dotProduct a
  rw [D.main_iff, hs, hn]
  simp only [hc, Support.Tangent]

theorem tangent_iff (f : F → A) (z : F ⊕ I → A) :
    z ∈ CRT.solution (D.tangent f) ↔
      Support.Tangent D.frame f (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  change D.tangent f *ᵥ z = 0 ↔ _
  rw [D.tangent_mulVec, sub_eq_zero, D.correction_iff]

/-- The kernel and the tangent directions are linearly equivalent,
with every individual coordinate preserved. -/
def tangentEquiv (f : F → A) :
    CRT.solution (D.tangent f) ≃ₗ[A] Support.directions D.frame f := by
  apply (LinearEquiv.sumArrowLequivProdArrow F I A A).ofSubmodules
  ext q
  rw [Submodule.mem_map_equiv, D.tangent_iff]
  rfl

@[simp] theorem tangentEquiv_vector (f : F → A) (z : CRT.solution (D.tangent f)) (c : F) :
    (D.tangentEquiv f z).val.1 c = z.val (.inl c) := rfl

@[simp] theorem tangentEquiv_scalar (f : F → A) (z : CRT.solution (D.tangent f)) (i : I) :
    (D.tangentEquiv f z).val.2 i = z.val (.inr i) := rfl

end System

/-- The extra tests increase only the number of rows. -/
theorem dimensions [Fintype F] [Fintype X] [Fintype Y] [Fintype I] :
    Fintype.card (Row X Y I) = Fintype.card Y + Fintype.card I * Fintype.card X + 1 ∧
    Fintype.card (F ⊕ I) = Fintype.card F + Fintype.card I := by
  simp only [Row, Fintype.card_option, Fintype.card_sum, Fintype.card_prod, and_self]

namespace System

section Composite

variable {L : ℕ} [Fintype F] (D : System (ZMod L) F X Y I)

/-- Local testing of the inhomogeneous matrix requires exactly the
normalized equations for the locally reduced input. -/
theorem local_normalized_iff (p : L.primeFactors) (v : F → ZMod (CRT.modN p)) :
    CRT.localMatrix D.main p *ᵥ v = CRT.reduceVec p (rhs (ZMod L) X Y I) ↔
    Support.Normalized (D.map (CRT.red p)).frame v := by
  have h : CRT.reduceVec p (rhs (ZMod L) X Y I) = rhs (ZMod (CRT.modN p)) X Y I := by
    funext r
    cases r with
    | none => exact map_one (CRT.red p)
    | some => exact map_zero (CRT.red p)
  rw [h, CRT.localMatrix, D.map_main, System.normalized_iff]

theorem normalized_at_prime (f : F → ZMod L) (hf : D.main *ᵥ f = rhs (ZMod L) X Y I)
    (p : L.primeFactors) :
    Support.Normalized (D.map (CRT.red p)).frame (CRT.reduceVec p f) := by
  rw [← D.local_normalized_iff, ← CRT.reduce_mulVec, hf]

variable [NeZero L]

/-- A single normalized eigenvector over the composite modulus. -/
theorem unique_solution
    (h : ∀ p : L.primeFactors, ∃! v, Support.Normalized (D.map (CRT.red p)).frame v) :
    ∃! f : F → ZMod L, D.main *ᵥ f = rhs (ZMod L) X Y I := by
  apply CRT.unique_solution
  intro p
  simp only [D.local_normalized_iff]
  exact h p

variable [DecidableEq I] [Fintype I]

omit [NeZero L] in
/-- The local kernel of the global matrix is the actual local tangent
module. The vector in its scalar columns is unchanged. -/
def localTangentEquiv (f : F → ZMod L) (p : L.primeFactors) :
    CRT.solution (CRT.localMatrix (D.tangent f) p) ≃ₗ[ZMod (CRT.modN p)]
      Support.directions (D.map (CRT.red p)).frame (CRT.reduceVec p f) := by
  refine (LinearEquiv.ofEq _ _ ?_).trans ((D.map (CRT.red p)).tangentEquiv (CRT.reduceVec p f))
  exact congrArg (fun M => CRT.solution M) (D.map_tangent (CRT.red p) f)

omit [NeZero L] in
/-- The local direction furnished by a global solution. -/
def localDirection (f : F → ZMod L) (z : CRT.solution (D.tangent f)) (p : L.primeFactors) :
    Support.directions (D.map (CRT.red p)).frame (CRT.reduceVec p f) :=
  D.localTangentEquiv f p (CRT.reduceMap (D.tangent f) z p)

omit [NeZero L] in
@[simp] theorem localDirection_vector (f : F → ZMod L) (z : CRT.solution (D.tangent f))
    (p : L.primeFactors) (c : F) :
    (D.localDirection f z p).val.1 c = CRT.red p (z.val (.inl c)) := rfl

omit [NeZero L] in
@[simp] theorem localDirection_scalar (f : F → ZMod L) (z : CRT.solution (D.tangent f))
    (p : L.primeFactors) (i : I) :
    (D.localDirection f z p).val.2 i = CRT.red p (z.val (.inr i)) := rfl

/-- Any generator of the single composite matrix gives a generator at
each prime power. No local basis has to be supplied to this lemma. -/
theorem local_generator (f : F → ZMod L) (z : CRT.solution (D.tangent f))
    (hz : CRT.Generates L z) (p : L.primeFactors) :
    CRT.Generates (CRT.modN p) (D.localDirection f z p) := by
  let E := D.localTangentEquiv f p
  let C := CRT.matrixDecomposition (D.tangent f)
  intro q
  obtain ⟨y, hy⟩ := C.loc.surjective (Pi.single p (E.symm q))
  obtain ⟨a, rfl⟩ := hz y
  refine ⟨CRT.red p a, ?_⟩
  change CRT.red p a • E (C.loc z p) = q
  rw [← E.map_smul, ← C.scalar, hy, Pi.single_eq_same, E.apply_symm_apply]

/-- Free rank one over the composite modulus from the reduced operator
systems. In particular all scalar columns are included in this rank. -/
theorem matrix_rank_one (f : F → ZMod L)
    (h : ∀ p : L.primeFactors, Nonempty
      (Support.directions (D.map (CRT.red p)).frame (CRT.reduceVec p f) ≃ₗ[ZMod (CRT.modN p)]
        ZMod (CRT.modN p))) :
    Nonempty (CRT.solution (D.tangent f) ≃ₗ[ZMod L] ZMod L) := by
  apply CRT.matrix_rank_one
  intro p
  obtain ⟨e⟩ := h p
  exact ⟨(D.localTangentEquiv f p).trans e⟩

/-- One inhomogeneous solve followed by one homogeneous solve suffices.
The hypotheses are entirely local and the two output matrices use only
the composite coefficient ring. -/
theorem solve
    (hn : ∀ p : L.primeFactors, ∃! f, Support.Normalized (D.map (CRT.red p)).frame f)
    (ht : ∀ (p : L.primeFactors) (x : F → ZMod (CRT.modN p)),
      Support.Normalized (D.map (CRT.red p)).frame x →
      Nonempty (Support.directions (D.map (CRT.red p)).frame x ≃ₗ[ZMod (CRT.modN p)]
        ZMod (CRT.modN p))) :
    ∃! f : F → ZMod L, D.main *ᵥ f = rhs (ZMod L) X Y I ∧
      Nonempty (CRT.solution (D.tangent f) ≃ₗ[ZMod L] ZMod L) ∧
      ∃ z : CRT.solution (D.tangent f), CRT.Generates L z := by
  obtain ⟨f, hf, hu⟩ := D.unique_solution hn
  have he := D.matrix_rank_one f (fun p => ht p _ (D.normalized_at_prime f hf p))
  exact ⟨f, ⟨hf, he, CRT.exists_generator he⟩, fun g hg => hu g hg.1⟩

end Composite

end System

end BinaryHecke.Sparse
