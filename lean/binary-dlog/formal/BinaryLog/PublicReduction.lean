import BinaryLog.Certified
import BinaryLog.Search

/-!
# Reduction with public field operations

The inputs to the parameter search are field embeddings, a spanning list and
enumerations of the two small fields. For every such input satisfying the
size and spanning hypotheses, the stated searches select the public data.
There is a unique bit string accepted by the Boolean verifier, and the
online solver using that string is correct on the entire smaller group.
-/

namespace BinaryLog.PublicReduction

open Pipeline

universe u

variable {K I F : Type*} [Field K] [Field I] [Field F] [DecidableEq K]
variable {k d n : ℕ}

/-- The Boolean verifier uses a fixed list of indices, the projected
bases and the candidate code. No discrete-log instance is an argument. -/
def verify (A : Data k d F I K) (idx : I ≃ Fin ((2 ^ k) ^ 2))
    (code : Advice.Bits n k) : Bool :=
  Canonical.verify n (2 ^ n - 1)
    (fun z => normBase (2 ^ k) A.e A.α z ^ normPower (2 ^ k) d n)
    (List.ofFn idx.symm) (Encode.decode idx n code)

variable [Fintype I] [Fintype F] [DecidableEq I] [CharP K 2] [PerfectRing K 2]

theorem unique (b : Size.Bounds n k d) (A : Data k d F I K) (hs : Sound (2 ^ k) A)
    (idx : I ≃ Fin ((2 ^ k) ^ 2)) :
    ∃! code : Advice.Bits n k, verify A idx code = true := by
  let a := fun z => normBase (2 ^ k) A.e A.α z ^ normPower (2 ^ k) d n
  let is := List.ofFn idx.symm
  have cover (i : I) : i ∈ is := List.mem_ofFn.mpr ⟨idx i, idx.symm_apply_apply i⟩
  let _ : NeZero ((2 ^ k) ^ d - 1) := ⟨hs.group_pos.ne'⟩
  have ht : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
  obtain ⟨logs,hv,hu⟩ := Canonical.existsUnique_norm_table b.hM ht _
    hs.exponent hs.injective (hs.norm_mul b) (hs.norm_pos b) is cover
  refine ⟨Encode.encode idx n logs, ?_, ?_⟩
  · change verify A idx (Encode.encode idx n logs) = true
    rw [verify, Canonical.verify_eq_true_iff _ _ a is cover,
      Encode.decode_encode_logs idx n logs (fun i => (hv i).1)]
    exact hv
  · intro code h
    rw [verify, Canonical.verify_eq_true_iff _ _ a is cover] at h
    have he : Encode.decode idx n code = logs := hu _ h
    rw [← he, Encode.encode_decode]

/-- A passing bit string certifies all answers in all input presentations
that embed into the ambient field. -/
theorem correct (b : Size.Bounds n k d) (A : Data k d F I K) (hs : Sound (2 ^ k) A)
    (idx : I ≃ Fin ((2 ^ k) ^ 2)) (code : Advice.Bits n k)
    (hv : verify A idx code = true) {L : Type u} [Field L] [Fintype L]
    (hL : Fintype.card L = 2 ^ n) (f : L →+* K) (g h : L) (hg : g ≠ 0) (hh : h ≠ 0) :
    Correct g h (online A (2 ^ k) n (Encode.decode idx n code) (f g) (f h)) := by
  let a := fun z => normBase (2 ^ k) A.e A.α z ^ normPower (2 ^ k) d n
  let is := List.ofFn idx.symm
  have cover (i : I) : i ∈ is := List.mem_ofFn.mpr ⟨idx i, idx.symm_apply_apply i⟩
  have ha (i : I) : a i ^ (2 ^ n - 1) = 1 := by
    unfold a
    rw [← pow_mul, hs.norm_mul b, hs.exponent]
  rw [verify, Canonical.verify_eq_true_iff _ _ a is cover] at hv
  let logs := Encode.decode idx n code
  have check : Check A (2 ^ k) n (Canonical.candidate n (2 ^ n - 1) a is logs) logs :=
    ⟨Canonical.assemble_power n _ ha _ is, fun i => (hv i).2, fun i => (hv i).1⟩
  exact hs.embedding_correct b check hL f g h hg hh

omit [PerfectRing K 2] in
/-- Both parameter searches are explicit, and the table is uniquely
determined by the verification test after these searches have finished. -/
theorem from_basis [Fintype K] [Algebra F K]
    (b : Size.Bounds n k d) (e : I →+* K) (B : Module.Basis (Fin d) F K)
    (enc : F ≃ Fin (2^k)) (idx : I ≃ Fin ((2^k)^2)) (hK : Fintype.card K = (2^k)^d) :
    (2 ^ k)^2 * n ≤ 4194304 * n^5 ∧
    ∃ A, Search.publicData b.hd b.hsize (algebraMap F K) e B enc idx = some A ∧
      (∃! code : Advice.Bits n k, verify A idx code = true) ∧
      (∀ code : Advice.Bits n k, verify A idx code = true →
        ∀ (L : Type u) [Field L] [Fintype L], Fintype.card L = 2^n →
          ∀ (f : L →+* K) (g h : L), g ≠ 0 → h ≠ 0 →
            Correct g h (online A (2 ^ k) n (Encode.decode idx n code) (f g) (f h))) := by
  obtain ⟨A, hp, hs⟩ := Search.from_basis b.hd b.hsize e B enc idx hK
  refine ⟨b.hbits, A, hp, unique b A hs idx, ?_⟩
  intro code hv L _ _ hL
  exact correct b A hs idx code hv hL

end BinaryLog.PublicReduction
