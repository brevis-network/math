import BinaryLog.Select
import BinaryLog.Pipeline

/-!
# Deterministic search for the public orbit parameters

The field operations, embeddings, spanning list and two enumerations are
inputs. No search iterates through the ambient field. The first list contains
`q` small-field parameters and the second contains `q²` sampling-field
scalars. The two searches are sequential, and neither uses the log table.
-/

namespace BinaryLog.Search

open Pipeline Select

variable {X : Type*} {s : ℕ}

/-- Enumerate a finite set in the order specified by the encoding. -/
def elements (enc : X ≃ Fin s) : List X :=
  (List.finRange s).map enc.symm

@[simp] theorem length_elements (enc : X ≃ Fin s) : (elements enc).length = s := by
  simp [elements]

theorem first_valid (enc : X ≃ Fin s) (test : X → Bool) (h : ∃ x, test x = true) :
    ∃ y, (elements enc).find? test = some y ∧ test y = true := by
  obtain ⟨x,hx⟩ := h
  have hm : x ∈ elements enc := List.mem_map.mpr
    ⟨enc x, List.mem_finRange _, enc.symm_apply_apply x⟩
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨x,hm,hx⟩)
  exact ⟨y,hy,List.find?_some hy⟩

variable {F I K : Type*} [Field F] [Field I] [Field K]
  [DecidableEq I] [DecidableEq K] {k d r : ℕ}

def passPoint (q d : ℕ) (x : K) : Bool :=
  decide (∀ i j : Fin d, x ^ (q^i.val) = x ^ (q^j.val) → i = j)

theorem passPoint_iff (q d : ℕ) (x : K) : passPoint q d x = true ↔
    Function.Injective (fun i : Fin d => x ^ (q^i.val)) := by
  rw [passPoint, decide_eq_true_eq]
  exact ⟨fun h _ _ => h _ _, fun h _ _ he => h he⟩

def passScalar (q d : ℕ) (e : I →+* K) (α : K) (u : I) : Bool :=
  decide (u ^ q = u ∧ (∀ i, orbit q d e α u i ≠ 0) ∧
    ∀ i j, orbit q d e α u i = orbit q d e α u j → i = j)

theorem passScalar_iff (q d : ℕ) (e : I →+* K) (α : K) (u : I) :
    passScalar q d e α u = true ↔
      u ^ q = u ∧ (∀ i, orbit q d e α u i ≠ 0) ∧ Function.Injective (orbit q d e α u) := by
  rw [passScalar, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2.1,fun _ _ => h.2.2 _ _⟩, fun h => ⟨h.1,h.2.1,fun _ _ he => h.2.2 he⟩⟩

/-- Public parameters from two bounded searches with explicit field arithmetic. -/
def publicData (hd : 3 ≤ d) (hsize : 256*d^2 ≤ 2^k)
    (f : F →+* K) (e : I →+* K) (B : Fin r → K)
    (enc : F ≃ Fin (2^k)) (idx : I ≃ Fin ((2^k)^2)) :
    Option (Data k d F I K) :=
  match (elements enc).find? (fun u => passPoint (2^k) d (candidate f B u)) with
  | none => none
  | some y =>
    let α := candidate f B y
    match (elements idx).find? (passScalar (2^k) d e α) with
    | none => none
    | some u =>
      let hle : d ≤ 2^k := by have := (size_bounds hd hsize).2.1; omega
      let ξ := (Fin.castLEEmb hle).trans enc.symm.toEmbedding
      some ⟨e, α, u, enc, ξ, ⟨0, by omega⟩⟩

omit [Field F] [Field I] [DecidableEq I] in
theorem search_length (enc : F ≃ Fin (2^k)) (idx : I ≃ Fin ((2^k)^2)) :
    (elements enc).length + (elements idx).length = 2^k + (2^k)^2 := by
  simp

variable [Fintype F] [Fintype I] [Fintype K] [CharP K 2]

/-- For a sufficiently short spanning list, both searches succeed and give
data satisfying exactly the hypotheses of the masked solver. -/
theorem publicData_sound (hd : 3 ≤ d) (hsize : 256*d^2 ≤ 2^k)
    (f : F →+* K) (e : I →+* K) (B : Fin r → K)
    (enc : F ≃ Fin (2^k)) (idx : I ≃ Fin ((2^k)^2))
    (hK : Fintype.card K = (2^k)^d)
    (hB : ∀ x : K, ∃ c : Fin r → F, ∑ i, B i * f (c i) = x)
    (hsmall : (d-1) * (r-1) < 2^k) :
    ∃ A, publicData hd hsize f e B enc idx = some A ∧ Sound (2^k) A := by
  have hF : Fintype.card F = 2^k := (Fintype.card_congr enc).trans (Fintype.card_fin _)
  have hI : Fintype.card I = (2^k)^2 := (Fintype.card_congr idx).trans (Fintype.card_fin _)
  obtain ⟨z,hz⟩ := choose_full_orbit f B hB rfl hF hK hsmall
  obtain ⟨y,hy,hpoint⟩ := first_valid enc (fun t => passPoint (2^k) d (candidate f B t))
    ⟨z,(passPoint_iff ..).mpr hz⟩
  let α := candidate f B y
  have hinj : Function.Injective (fun i : Fin d => α ^ ((2^k)^i.val)) :=
    (passPoint_iff ..).mp hpoint
  obtain ⟨v,hv,hsep,hne,_⟩ := choose_scalar K I e α hI hd hsize hinj
  obtain ⟨u,hu,hscalar⟩ := first_valid idx (passScalar (2^k) d e α)
    ⟨v,(passScalar_iff ..).mpr ⟨hv,hne,hsep⟩⟩
  obtain ⟨hfix,hnz,hdisj⟩ := (passScalar_iff ..).mp hscalar
  have hu0 : u ≠ 0 := by
    intro he
    have ht := hnz (⟨0, by omega⟩,true)
    simp [orbit,he] at ht
  have hper : α ^ ((2^k)^d) = α := by rw [← hK, FiniteField.pow_card]
  have hlarge : α ^ ((2^k)^2) ≠ α := by
    intro he
    have h : (⟨2,by omega⟩ : Fin d) = ⟨0,by omega⟩ := hinj (by simpa using he)
    exact (by decide : (2:ℕ) ≠ 0) (congrArg Fin.val h)
  have hle : d ≤ 2^k := by have := (size_bounds hd hsize).2.1; omega
  let ξ := (Fin.castLEEmb hle).trans enc.symm.toEmbedding
  refine ⟨⟨e,α,u,enc,ξ,⟨0,by omega⟩⟩,?_,hd,rfl,hsize,hI,hfix,hu0,hper,hlarge,hdisj,hnz⟩
  unfold α at hu
  simp only [publicData, hy, hu]
  rfl

/-- The ordinary basis version requires no separate size or spanning certificate. -/
theorem from_basis [Algebra F K] (hd : 3 ≤ d) (hsize : 256*d^2 ≤ 2^k)
    (e : I →+* K) (B : Module.Basis (Fin d) F K)
    (enc : F ≃ Fin (2^k)) (idx : I ≃ Fin ((2^k)^2))
    (hK : Fintype.card K = (2^k)^d) :
    ∃ A, publicData hd hsize (algebraMap F K) e B enc idx = some A ∧
      Sound (2^k) A := by
  refine publicData_sound hd hsize (algebraMap F K) e B enc idx hK ?_ ?_
  · intro x
    refine ⟨fun i => B.repr x i, ?_⟩
    simpa only [Algebra.smul_def, mul_comm] using B.sum_repr x
  · have hq1 := (size_bounds hd hsize).1
    have hh : (d-1) * (d-1) ≤ d^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)
    omega

end BinaryLog.Search
