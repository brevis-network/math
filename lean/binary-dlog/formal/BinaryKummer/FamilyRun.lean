import BinaryKummer.FamilySolve
import BinaryLog.Execute

/-!
# Executable solver on the Kummer family

The field operations, embeddings, labellings and a chosen root in the
large field are inputs. The algorithm computes the character data, the
linear solution over the composite modulus, the complementary coordinates
and all decoder candidates. It never enumerates the large field. The
large-field cardinality and the input degree enter only the proofs.
-/

namespace BinaryKummer.Family

open BinaryLog BinaryLog.Pipeline

variable {a s q b j : ℕ} {I L F K U : Type*} [Field I] [Field L] [Field F] [Field K]
  [CommGroup U] [Fintype I] [Fintype L] [Fintype F]
  [DecidableEq I] [DecidableEq L] [DecidableEq K]

/-- Cache the combined table in the supplied small-field order. -/
def saveTable {N : ℕ} (idx : I ≃ Fin N) (v : I → ℕ) : List (I × ℕ) :=
  (Search.elements idx).map fun i => (i,v i)

omit [Fintype I] [Field I] in
theorem saveTable_eq {N : ℕ} (idx : I ≃ Fin N) (v : I → ℕ) :
    (fun i => ((saveTable idx v).lookup i).getD 0) = v := by
  funext i
  have hi : i ∈ Search.elements idx := List.mem_map.mpr
    ⟨idx i,List.mem_finRange _,idx.symm_apply_apply i⟩
  unfold saveTable
  generalize Search.elements idx = l at hi ⊢
  induction l with
  | nil => simp at hi
  | cons j js ih =>
    by_cases he : i = j
    · subst j
      simp
    · have hjs := (List.mem_cons.mp hi).resolve_left he
      simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr he] using ih hjs

/-- Convert the computed linear coordinates, fill the smooth part and
run the two-logarithm decoder. -/
def runTable (p : Parameters a s q b j) (e : I →+* L) (f : L →+* K) (θ : K) (ω : L)
    (v : L → ZMod (part a s q b)) (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2))
    (x y : K) : Option ℕ :=
  let z := (beta q j θ (f ω))⁻¹
  match prepareData p (f.comp e) z enc idx with
  | none => none
  | some A =>
    let u := smoothTable s b (f.comp e) z p.factors idx
    let logs := saveTable idx (projectedTable s q b j e ω p.cop v u)
    Execute.solve (4*a*(q-1)) A s (small s b) 1
      (fun i => (logs.lookup i).getD 0) x y

variable [CharP L 2] {f : L →+* K} {θ : K} {ω : L}

theorem runTable_correct [Fintype K] [CharP K 2] (p : Parameters a s q b j)
    (hL : Fintype.card L = q^2) (hK : Fintype.card K = q^(2*(q-1))) (e : I →+* L)
    (t : Pair q θ (f ω)) {v : L → ZMod (part a s q b)}
    (hv : Coordinates v (fun w => (θ + f w)^(big q / part a s q b)))
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2))
    (x y : K) (hx : x^(small s b) = 1) (hy : y^(small s b) = 1) :
    Correct x y (runTable p e f θ ω v enc idx x y) := by
  obtain ⟨A,hprepare,hA,he,hα⟩ := prepareData_sound p (f.comp e) t enc idx
  have hI : Fintype.card I = q := by
    rw [p.hq,p.hs]
    exact (Fintype.card_congr idx).trans (Fintype.card_fin _)
  have ht (z : I) : normBase s (f.comp e) (beta q j θ (f ω))⁻¹ z ^ small s b = 1 := by
    rw [← he,← hα]
    exact hA.exponent z
  have hu := smoothTable_correct hA p.split p.factors idx
  rw [he,hα] at hu
  obtain ⟨γ,hγ,hlog,_⟩ := projectedTable_correct p hI hL t p.split p.cop
    p.retained.const hv hu ht
  let _ : NeZero (s^(4*b)-1) := ⟨p.small_pos.ne'⟩
  let _ : NeZero (small s b) := ⟨p.small_pos.ne'⟩
  simp only [runTable,hprepare,saveTable_eq]
  apply Execute.solve_correct (hK.trans p.ambient_binary) hA (one_mul (small s b))
    (by decide : 0 < 1) hγ _ x y hx hy
  intro z
  rw [he,hα,pow_one]
  exact hlog z

section Matrix

variable [Fintype U] [DecidableEq U] {A : Circle I L U q} {c : Iˣ}

def runMatrix (p : Parameters a s q b j) (hA : Polar A)
    (D : Global.Data (part a s q b) q (q-1) (c^2) c)
    (f : L →+* K) (θ : K) (ω : L) (cols : List U)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (x y : K) : Option ℕ :=
  let v := D.extend hA (matrixPair D A idx cols).1
  runTable p A.e f θ ω v enc idx x y

variable [Fintype K] [CharP I 2] [CharP K 2]

theorem runMatrix_correct (p : Parameters a s q b j) (hA : Polar A)
    (hK : Fintype.card K = q^(2*(q-1)))
    (D : Global.Data (part a s q b) q (q-1) (c^2) c)
    (hθ : θ^(q-1) = f (A.e ((c^2 : Iˣ) : I))) (t : Pair q θ (f ω))
    (cols : List U) (hc : ∀ i, i ∈ cols)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2))
    (x y : K) (hx : x^(small s b) = 1) (hy : y^(small s b) = 1) :
    Correct x y (runMatrix p hA D f θ ω cols enc idx x y) := by
  let _ : NeZero (part a s q b) := ⟨p.retained.pos.ne'⟩
  have hF : Fintype.card F = s := (Fintype.card_congr enc).trans
    ((Fintype.card_fin _).trans p.hs.symm)
  obtain ⟨_,hex,hv⟩ := matrix p hF hA hK D hθ t
  have hl := matrixPair_valid D A idx cols hc hex
  exact runTable_correct p hA.k_card hK A.e t (hv _ _ hl) enc idx x y hx hy

end Matrix

variable [CharP I 2]

/-- End-to-end computation from the field presentations. The only
large-field parameter apart from the embedding is the Kummer root. -/
def run (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (hL : Fintype.card L = q^2) (e : I →+* L) (f : L →+* K) (θ : K)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (coeff : L ≃ Fin (q^2))
    (x y : K) : Option ℕ :=
  let _ := Fintype.ofList (Enumerate.points q coeff) (Enumerate.mem_points coeff)
  let D := chooseData p hI idx p.retained.dvd p.retained.const
  let hA : Polar (Enumerate.circle hI idx e) := by
    rw [Enumerate.circle_eq]
    exact Realize.polar hI hL e
  runMatrix p hA D f θ (chooseOmega q coeff) (Enumerate.points q coeff) enc idx x y

variable [Fintype K] [CharP K 2]

theorem run_correct (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (hL : Fintype.card L = q^2) (hK : Fintype.card K = q^(2*(q-1)))
    (e : I →+* L) (f : L →+* K) (θ : K)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (coeff : L ≃ Fin (q^2))
    (hθ : θ^(q-1) = f (e (((chooseScalar p hI idx)^2 : Iˣ) : I)))
    (x y : K) (hx : x^(small s b) = 1) (hy : y^(small s b) = 1) :
    Correct x y (run p hI hL e f θ enc idx coeff x y) := by
  let _ := Fintype.ofList (Enumerate.points q coeff) (Enumerate.mem_points coeff)
  have hA : Polar (Enumerate.circle hI idx e) := by
    rw [Enumerate.circle_eq]
    exact Realize.polar hI hL e
  have t := pair_of_root hL f (coefficient_order e (chooseScalar_order p hI idx))
    hθ (chooseOmega_spec p hL coeff)
  exact runMatrix_correct p hA hK (chooseData p hI idx p.retained.dvd p.retained.const)
    hθ t (Enumerate.points q coeff) (Enumerate.mem_points coeff) enc idx x y hx hy

/-- All nonzero inputs, including bases of proper subgroups. -/
theorem run_embedded (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (hL : Fintype.card L = q^2) (hK : Fintype.card K = q^(2*(q-1)))
    (e : I →+* L) (f : L →+* K) (θ : K)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (coeff : L ≃ Fin (q^2))
    (hθ : θ^(q-1) = f (e (((chooseScalar p hI idx)^2 : Iˣ) : I)))
    {n : ℕ} (hn : n ∣ 4*a*b) {E : Type*} [Field E] [Fintype E]
    (hE : Fintype.card E = 2^n) (fE : E →+* K) (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    Correct x y (run p hI hL e f θ enc idx coeff (fE x) (fE y)) :=
  (correct_map fE x y _).mp (run_correct p hI hL hK e f θ enc idx coeff hθ _ _
    (input_period p hn hE fE hx) (input_period p hn hE fE hy))

/-- In any model of the given size, a root and input embedding exist
for the scalar chosen by the algorithm. -/
theorem run_model (p : Parameters a s q b j) (hI : Fintype.card I = q)
    (hL : Fintype.card L = q^2) (hK : Fintype.card K = q^(2*(q-1)))
    (e : I →+* L) (f : L →+* K)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (coeff : L ≃ Fin (q^2))
    {n : ℕ} (hn : n ∣ 4*a*b) {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (hE : Fintype.card E = 2^n) :
    Nonempty (E →+* K) ∧
    ∃ θ : K, θ^(q-1) = f (e (((chooseScalar p hI idx)^2 : Iˣ) : I)) ∧
      ∀ u : E →+* K, ∀ x y : E, x ≠ 0 → y ≠ 0 →
        Correct x y (run p hI hL e f θ enc idx coeff (u x) (u y)) := by
  obtain ⟨θ,hθ⟩ := exists_theta p hL hK f
    (coefficient_order e (chooseScalar_order p hI idx))
  exact ⟨exists_input_embedding p hn hE hK,θ,hθ,
    fun u => run_embedded p hI hL hK e f θ enc idx coeff hθ hn hE u⟩

open Polynomial
open scoped Classical

/-- In the quotient presentation the residue of `X` is the specified
root. This is a specialization to a mathematical field model. An actual
implementation supplies arithmetic and equality on a coordinate model. -/
theorem quotient_run (p : Parameters a s q b j)
    (hI : Fintype.card I = q) (hL : Fintype.card L = q^2)
    (e : I →+* L) (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2))
    (coeff : L ≃ Fin (q^2))
    {n : ℕ} (hn : n ∣ 4*a*b) {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (hE : Fintype.card E = 2^n) :
    let c := chooseScalar p hI idx
    let z := e ((c^2 : Iˣ) : I)
    let P := X^(q-1) - C z
    letI : Fact (Irreducible P) := ⟨kummer_irreducible p hL
      (coefficient_order e (chooseScalar_order p hI idx))⟩
    Nonempty (E →+* AdjoinRoot P) ∧
    ∀ u : E →+* AdjoinRoot P, ∀ x y : E, x ≠ 0 → y ≠ 0 →
      Correct x y (run p hI hL e (AdjoinRoot.of P) (AdjoinRoot.root P)
        enc idx coeff (u x) (u y)) := by
  intro c z P
  let _ : Fact (Irreducible P) := ⟨kummer_irreducible p hL
    (coefficient_order e (chooseScalar_order p hI idx))⟩
  have hcard : Nat.card (AdjoinRoot P) = q^(2*(q-1)) := quotient_card p hL z
  have : Finite (AdjoinRoot P) := Nat.finite_of_card_ne_zero
    (hcard.symm ▸ pow_ne_zero _ (by have := p.hq3; omega : q ≠ 0))
  let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have hK : Fintype.card (AdjoinRoot P) = q^(2*(q-1)) := Nat.card_eq_fintype_card.symm.trans hcard
  have : CharP (AdjoinRoot P) 2 := charP_of_injective_ringHom (AdjoinRoot.of P).injective 2
  exact ⟨exists_input_embedding p hn hE hK,
    fun u => run_embedded p hI hL hK e (AdjoinRoot.of P) (AdjoinRoot.root P)
      enc idx coeff (root_X_pow_sub_C_pow _ z) hn hE u⟩

end BinaryKummer.Family
