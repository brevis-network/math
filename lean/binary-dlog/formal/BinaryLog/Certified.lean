import BinaryLog.Main
import BinaryLog.Canonical

/-!
# A unique advice string under an explicit verification test

The test `Certified` below recomputes an element from the encoded integers
and checks powers. It never calls the solver and contains no condition on
the answer for any individual discrete-log instance.
-/

namespace BinaryLog.Canonical

variable {I H : Type*} [CommMonoid H] [DecidableEq H]

/-- Check all entries in the supplied index order. For a computable ambient
monoid and equality test this is an executable verifier. -/
def verify (n L : ℕ) (A : I → H) (is : List I) (logs : I → ℕ) : Bool :=
  let g := candidate n L A is logs
  is.all fun i => decide (logs i < L ∧ g ^ logs i = A i)

theorem verify_eq_true_iff (n L : ℕ) (A : I → H) (is : List I)
    (cover : ∀ i, i ∈ is) (logs : I → ℕ) :
    verify n L A is logs = true ↔ Valid n L A is logs := by
  simp only [verify, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h i => h i (cover i), fun h i _ => h i⟩

end BinaryLog.Canonical

noncomputable section

namespace BinaryLog.Advice

open Pipeline
open scoped Classical

universe u

local instance (r : ℕ) : Fintype (GaloisField 2 r) := Fintype.ofFinite _

variable {n k d : ℕ}

/-- Public elements whose logarithms are encoded in the bit string. -/
def projectedBases (n : ℕ) (A : Public k d) (z : Index k) : Ambient k d :=
  normBase (2 ^ k) A.e A.α z ^ normPower (2 ^ k) d n

/-- The verification predicate on bit strings. It requires no auxiliary witness. -/
def Certified (A : Public k d) (e : Index k ≃ Fin ((2 ^ k) ^ 2))
    (code : Bits n k) : Prop :=
  Canonical.Valid n (2 ^ n - 1) (projectedBases n A) (List.ofFn e.symm)
    (Encode.decode e n code)

/-- The verifying base is determined by the bit string and the public data. -/
def certifiedBase (A : Public k d) (e : Index k ≃ Fin ((2 ^ k) ^ 2))
    (code : Bits n k) : Ambient k d :=
  Canonical.candidate n (2 ^ n - 1) (projectedBases n A) (List.ofFn e.symm)
    (Encode.decode e n code)

variable {A : Public k d} {e : Index k ≃ Fin ((2 ^ k) ^ 2)} {code : Bits n k}

/-- The test is exactly the generic finite-list Boolean verifier. -/
theorem certified_iff_verify :
    Certified A e code ↔
      Canonical.verify n (2 ^ n - 1) (projectedBases n A) (List.ofFn e.symm)
        (Encode.decode e n code) = true :=
  (Canonical.verify_eq_true_iff _ _ _ _ (fun i =>
    List.mem_ofFn.mpr ⟨e i, e.symm_apply_apply i⟩) _).symm

/-- Verification implies the original check, with the recomputed base. -/
theorem Certified.check (h : Certified A e code) (b : Size.Bounds n k d)
    (hs : Sound (2 ^ k) A) :
    Check A (2 ^ k) n (certifiedBase A e code) (Encode.decode e n code) := by
  have hm (z : Index k) : projectedBases n A z ^ (2 ^ n - 1) = 1 := by
    rw [projectedBases, ← pow_mul, hs.norm_mul b, hs.exponent]
  refine ⟨?_, fun i => (h i).2, fun i => (h i).1⟩
  exact Canonical.assemble_power n (projectedBases n A) hm _ _

/-- Every word passing the verification test solves all valid instances.
The certificate is unrelated to any individual pair of inputs. -/
theorem Certified.solves (h : Certified A e code) (b : Size.Bounds n k d)
    (hs : Sound (2 ^ k) A) : Solves.{u} A e code :=
  checked b hs (h.check b hs)

/-- Uniqueness holds for the test alone. Correctness of individual outputs
does not appear in the predicate being verified. -/
theorem unique_certified (b : Size.Bounds n k d) (A : Public k d)
    (hs : Sound (2 ^ k) A) (e : Index k ≃ Fin ((2 ^ k) ^ 2)) :
    ∃! code : Bits n k, Certified A e code := by
  let _ : NeZero ((2 ^ k) ^ d - 1) := ⟨hs.group_pos.ne'⟩
  have hlt : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
  have cover : ∀ i, i ∈ List.ofFn e.symm :=
    fun i => List.mem_ofFn.mpr ⟨e i, e.symm_apply_apply i⟩
  obtain ⟨logs, hv, hu⟩ := Canonical.existsUnique_norm_table b.hM hlt
    (normBase (2 ^ k) A.e A.α) hs.exponent hs.injective (hs.norm_mul b) (hs.norm_pos b)
    (List.ofFn e.symm) cover
  refine ⟨Encode.encode e n logs, ?_, ?_⟩
  · change Canonical.Valid n (2 ^ n - 1) (projectedBases n A) (List.ofFn e.symm)
      (Encode.decode e n (Encode.encode e n logs))
    rw [Encode.decode_encode_logs e n logs (fun i => (hv i).1)]
    exact hv
  · intro code hc
    have he : Encode.decode e n code = logs := hu _ hc
    rw [← he, Encode.encode_decode]

theorem unique_certified_solver (b : Size.Bounds n k d) (A : Public k d)
    (hs : Sound (2 ^ k) A) (e : Index k ≃ Fin ((2 ^ k) ^ 2)) :
    ∃! code : Bits n k, Certified A e code ∧ Solves.{u} A e code := by
  obtain ⟨code, hv, hu⟩ := unique_certified b A hs e
  exact ⟨code, ⟨hv, hv.solves b hs⟩, fun c h => hu c h.1⟩

/-- A single, uniquely verifiable advice string suffices at each extension
degree n ≥ 2. The size bound is for the string alone. The computation
of that string is not covered by the theorem. -/
theorem fixed_degree_unique (n : ℕ) (hn : 2 ≤ n) :
    ∃ k d : ℕ, Size.Bounds n k d ∧ d = 2 * n ∧
      (2 ^ k) ^ 2 * n ≤ 4194304 * n ^ 5 ∧
      ∃ A : Public k d, Sound (2 ^ k) A ∧
      ∃ e : Index k ≃ Fin ((2 ^ k) ^ 2),
        (∃! code : Bits n k, Certified A e code) ∧
        (∀ code : Bits n k, Certified A e code → Solves.{u} A e code) := by
  have b := Size.bounds hn
  obtain ⟨A, hs⟩ := Model.exists_sound b
  let e := Fintype.equivFinOfCardEq hs.card
  exact ⟨_, _, b, rfl, b.hbits, A, hs, e, unique_certified b A hs e,
    fun _ hc => hc.solves b hs⟩

end BinaryLog.Advice
