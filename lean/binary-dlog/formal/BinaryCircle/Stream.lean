import BinaryCircle.Matrix
import BinaryCircle.Select

/-!
# Fixed-width elimination for the circle matrix

The row-by-row solver applies the determinant-one updates and then
projects its final columns. The projection uses the coprime cuts
from `BinaryCircle.Select`. An optional Bézout row can be computed
from the resulting vector for the same independent acceptance test as
the general projected solver. Different choices of pivots may produce
different generators. Their scalar vectors differ by a single unit.
-/

namespace BinaryCircle

open BinaryHecke BinaryLog.Linear BinaryKummer.Presentation

namespace Stream

variable {F I J : Type*} {m : ℕ} [DecidableEq F] [DecidableEq I]

/-- Remove repeated column labels once. Repeated equations are harmless. -/
def keys (fs : List F) (ops : List I) : List (F ⊕ I) :=
  (OddSolve.columns fs ops).dedup

theorem keys_layout {fs : List F} {ops : List I} (hf : ∀ f, f ∈ fs) (hi : ∀ i, i ∈ ops) :
    Layout (keys fs ops) :=
  ⟨fun j => List.mem_dedup.mpr (OddSolve.columns_cover hf hi j), List.nodup_dedup _⟩

variable (R : J → Vec m (F ⊕ I)) (rows : List J) (fs : List F) (ops : List I)

/-- A c-by-c matrix represented by its c stored columns. -/
def basisColumns : List (Column m (F ⊕ I)) :=
  Stream.kernel R (keys fs ops) rows

/-- The remaining modulus and the selected full column. -/
def selected : ℕ × Column m (F ⊕ I) :=
  pick (keys fs ops) ((basisColumns R rows fs ops).product ops)

/-- The projected answer requires no auxiliary certification pass. -/
def solve : I → ZMod m := (selected R rows fs ops).2.read ∘ Sum.inr

variable [Fintype I]

/-- The same answer with the optional scalar-block certificate. -/
def run : Vec m (F ⊕ I) × Vec m I :=
  let y := (selected R rows fs ops).2.read
  (y, BinaryLog.Linear.normalize ops (y ∘ Sum.inr) (standard m ops))

variable [Fintype F] (hr : ∀ j, j ∈ rows) (hf : ∀ f, f ∈ fs) (hi : ∀ i, i ∈ ops)

include hf hi

theorem keys_length : (keys fs ops).length = Fintype.card F + Fintype.card I := by
  have hc := keys_layout hf hi
  have h := List.toFinset_card_of_nodup hc.nodup
  have hu : (keys fs ops).toFinset = Finset.univ := by ext j; simp [hc.cover]
  rw [hu, Finset.card_univ, Fintype.card_sum] at h
  exact h.symm

variable [NeZero m]

/-- Both dimensions of the final stored matrix are exactly c. The
same number of columns is used after every prefix of the row list. -/
theorem square :
    (basisColumns R rows fs ops).length = Fintype.card F + Fintype.card I ∧
    ∀ v ∈ basisColumns R rows fs ops, v.entries.length = Fintype.card F + Fintype.card I := by
  refine ⟨(Stream.kernel_length _ _ _).trans (keys_length fs ops hf hi), fun v hv => ?_⟩
  obtain ⟨x, rfl⟩ := kernel_stored R (keys_layout hf hi) rows v hv
  rw [save, List.length_map, keys_length fs ops hf hi]

variable (z : Vec m (F ⊕ I)) (hz : ∀ j, R j ⬝ᵥ z = 0) (hp : Primitive (z ∘ Sum.inr))

include hr hz hp

/-- All factors are assigned, the full vector solves the matrix, and
the actual scalar projection is primitive. -/
theorem selected_spec :
    (selected R rows fs ops).1 = 1 ∧
    (∀ j, R j ⬝ᵥ (selected R rows fs ops).2.read = 0) ∧
    Primitive (Stream.solve R rows fs ops) := by
  have hc := keys_layout hf hi
  have hv := kernel_stored R hc rows
  have hmem := (Stream.kernel_iff R hc hr z).mpr hz
  obtain ⟨ha, hb, hd⟩ := pick_complete hc hv hi hmem hp
  exact ⟨ha, (Stream.kernel_iff R hc hr _).mp hb, hd⟩

theorem accepted : OddSolve.accepts R rows (run R rows fs ops) = true := by
  obtain ⟨_, hsol, hprim⟩ := selected_spec R rows fs ops hr hf hi z hz hp
  apply (OddSolve.accepts_iff R rows hr _).mpr
  refine ⟨hsol, ?_⟩
  let y := Stream.solve R rows fs ops
  obtain ⟨w, hw⟩ := OddPairing.primitive_certificate hprim
  have hnorm := (normalize_correct hi y (standard m ops)
    ⟨w, standard_all hi _, (dotProduct_comm _ _).trans hw⟩).2
  exact (dotProduct_comm _ _).trans hnorm

/-- The projected answer is correct by the common acceptance theorem. -/
theorem solve_correct (hc : OddCertified.Compatible R) :
    ∃ a : ZMod m, IsUnit a ∧ ∀ i, Stream.solve R rows fs ops i = a * z (.inr i) :=
  OddCertified.accepted_correct R rows hr z hz hp hc _ (accepted R rows fs ops hr hf hi z hz hp)

end Stream

namespace Data

variable {T Γ X I : Type*} {L : ℕ} [AddCommGroup T] [AddCommGroup Γ]
  [DecidableEq T] [DecidableEq X] [Fintype T] [Fintype X]
  (D : Data T Γ X I (ZMod L)) (ts : List T) (gs : List Γ) (xs : List X) (is : List I)

/-- The projected table obtained with a fixed-width row solver. -/
def fastSolve : T → ZMod L :=
  Stream.solve D.matrix (Matrix.rows ts gs is) (Matrix.copies xs) ts

/-- Optional full solution and certificate for the same table. -/
def fastRun : (Cols T X → ZMod L) × (T → ZMod L) :=
  Stream.run D.matrix (Matrix.rows ts gs is) (Matrix.copies xs) ts

omit [Fintype X] in
@[simp] theorem fastRun_scalar : (D.fastRun ts gs xs is).1 ∘ Sum.inr = D.fastSolve ts gs xs is := rfl

variable [NeZero L] (ht : ∀ t, t ∈ ts) (hg : ∀ g, g ∈ gs)
  (hx : ∀ x, x ∈ xs) (hi : ∀ i, i ∈ is)
  (d : T → ZMod L) (p : Bool → X → ZMod L)
  (hsol : D.Solves d p) (hprim : Primitive d)
  (hcross : ∀ d p d' p', D.Solves d p → D.Solves d' p' → OddPairing.Cross d d')

include ht hg hx hi hsol hprim

theorem fastRun_accepted :
    OddSolve.accepts D.matrix (Matrix.rows ts gs is) (D.fastRun ts gs xs is) = true :=
  Stream.accepted D.matrix _ (Matrix.copies xs) ts (Matrix.rows_cover ht hg hi)
    (Matrix.copies_cover hx) ht (Matrix.vector d p) ((D.vector_iff d p).mpr hsol) hprim

theorem fastRun_correct :
    D.Solves (D.fastSolve ts gs xs is) (fun j x => (D.fastRun ts gs xs is).1 (.inl (j,x))) ∧
    (D.fastRun ts gs xs is).2 ⬝ᵥ D.fastSolve ts gs xs is = 1 := by
  obtain ⟨he, hw⟩ := (OddSolve.accepts_iff D.matrix _ (Matrix.rows_cover ht hg hi) _).mp
    (D.fastRun_accepted ts gs xs is ht hg hx hi d p hsol hprim)
  exact ⟨(D.matrix_iff _).mp he, hw⟩

include hcross

theorem fastSolve_correct :
    ∃ a : ZMod L, IsUnit a ∧ ∀ t, D.fastSolve ts gs xs is t = a * d t :=
  Stream.solve_correct D.matrix _ (Matrix.copies xs) ts (Matrix.rows_cover ht hg hi)
    (Matrix.copies_cover hx) ht (Matrix.vector d p) ((D.vector_iff d p).mpr hsol) hprim
    (D.compatible hcross)

/-- Direct agreement with the general solver, up to a unit on all
coordinates simultaneously. -/
theorem fastSolve_agrees :
    ∃ a : ZMod L, IsUnit a ∧ ∀ t, D.fastSolve ts gs xs is t = a * D.solve ts gs xs is t := by
  have he := (D.run_correct ts gs xs is ht hg hx hi d p hsol hprim hcross).1
  have hw := D.certificate ts gs xs is ht hg hx hi d p hsol hprim
  obtain ⟨he', hw'⟩ := D.fastRun_correct ts gs xs is ht hg hx hi d p hsol hprim
  exact OddPairing.unit_multiple (hcross _ _ _ _ he he') hw hw'

theorem fast_differences {Z : Type*} (φ : Z → T) (c : ZMod L) :
    ∃ a : ZMod L, IsUnit a ∧ ∀ z,
      c * (D.fastSolve ts gs xs is (φ z) - D.fastSolve ts gs xs is 0) =
        a * (c * (d (φ z) - d 0)) := by
  obtain ⟨a, ha, he⟩ := D.fastSolve_correct ts gs xs is ht hg hx hi d p hsol hprim hcross
  exact ⟨a, ha, fun z => by rw [he, he, ← mul_sub, mul_left_comm]⟩

end Data

end BinaryCircle
