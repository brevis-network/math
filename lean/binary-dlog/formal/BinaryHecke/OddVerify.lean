import BinaryHecke.OddPairing
import BinaryHecke.Verify
import BinaryHecke.Bridge

/-!
# Primitivity of the scalar block from the projected logarithms

The joint order of the decoder bases forces the paired logarithms to
have trivial annihilator. All transformations from the odd scalar block
to these logarithms are linear, so the block itself is primitive. The
argument applies to a valid relative table, to its prime-power
projections, and to an arbitrary successful public power test.
-/

namespace BinaryHecke.OddVerify

open BinaryLog BinaryKummer BinaryKummer.Presentation Parameters

section Faithfulness

variable {I K : Type*} [Field K] {S L m : ℕ}

/-- A common power table for a faithful list gives primitive logarithms.
The power base is only required to have period dividing `L`. -/
theorem power_primitive {A : I → K} {g : K} {t : I → ℕ}
    (hM : 0 < S * L) (hf : PrimePower.Faithful A (S*L))
    (hg : g ^ L = 1) (he : ∀ i, g ^ t i = A i ^ S) :
    Primitive (fun i => (t i : ZMod L)) := by
  have hf' := PrimePower.faithful_project A hM (dvd_mul_left L S) hf
  rw [Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left hM)] at hf'
  intro r hr
  apply hf' r
  intro i
  have hd : L ∣ t i * r := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul]
    exact hr i
  obtain ⟨k, hk⟩ := hd
  change (A i ^ S) ^ r = 1
  rw [← he, ← pow_mul, hk, pow_mul, hg, one_pow]

theorem primitive_of_certificate {x w : I → ZMod L} [Fintype I] (hw : w ⬝ᵥ x = 1) :
    Primitive x := by
  intro r hr
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have h : (w ⬝ᵥ x) * (r : ZMod L) = 0 := by
    simp only [dotProduct, Finset.sum_mul, mul_assoc, hr, mul_zero, Finset.sum_const_zero]
  rwa [hw, one_mul] at h

theorem primitive_map [NeZero L] [Fintype I] (ρ : ZMod L →+* ZMod m)
    {x : I → ZMod L} (hx : Primitive x) : Primitive (ρ ∘ x) := by
  obtain ⟨w, hw⟩ := OddPairing.primitive_certificate hx
  have hm := congrArg ρ hw
  rw [RingHom.map_dotProduct, map_one] at hm
  exact primitive_of_certificate hm

end Faithfulness

section Public

variable {n a s q N C : ℕ} {F I E K : Type*} [Field F] [Field I] [Field K]
  [Fintype F] [Fintype I] [CharP K 2] [PerfectRing K 2]
  {T : Finish.Plan a N F I E K}

section Check

variable [DecidableEq I] [DecidableEq K]

/-- The power verifier supplies primitivity on precisely the paired
coordinates used by the decoder. -/
theorem verified_large (P : Good n a s q N C) (hs : Pipeline.Sound s T.decoder)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (hv : Finish.verify P T log idx = true) :
    Primitive (fun i => (Finish.large P T log i : ZMod (remaining n q C))) := by
  have hM : Finish.norm n q N * (2^n-1) = s^(8*N)-1 := by
    rw [Finish.norm_mul P, pow_mul, ← P.q_eq]
  obtain ⟨hp, _, hf⟩ := Normalize.bases_spec hs (Finish.norm_pos P) hM
  rw [← Finish.smooth_mul n q C] at hp hf
  obtain ⟨g, hg, he⟩ := (Finish.verify_iff P hs log idx).mp hv
  have hg' : g ^ remaining n q C = 1 := hg ▸ pow_orderOf_eq_one g
  exact power_primitive hp hf hg' he

/-- A successful public test already certifies primitivity on the
sampled points before the quadratic combinations were taken. -/
theorem verified_sample (P : Good n a s q N C) (hs : Pipeline.Sound s T.decoder)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (hv : Finish.verify P T log idx = true) :
    Primitive (log ∘ T.V) := by
  let _ : NeZero (remaining n q C) := ⟨P.remaining_pos.ne'⟩
  intro r hr
  apply verified_large P hs log idx hv r
  intro i
  change (Anti.large s log T.V i : ZMod (remaining n q C)) * r = 0
  simp only [Function.comp_apply] at hr
  rw [Anti.large, ZMod.natCast_zmod_val, sub_mul, add_mul, mul_assoc, hr, hr, hr]
  simp

theorem verified_primitive (P : Good n a s q N C) (hs : Pipeline.Sound s T.decoder)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (hv : Finish.verify P T log idx = true) : Primitive log :=
  fun r hr => verified_sample P hs log idx hv r fun i => hr (T.V i)

end Check

variable [AddCommGroup E] {D : Elliptic.Data q N E K} {H : K} {J : Type*}
  {φ : D.twist → J}

omit [CharP K 2] [PerfectRing K 2] in
/-- The old point-table formula is a linear combination of three
scalar entries. Any annihilator of the entries also kills the table. -/
theorem extract_primitive [DecidableEq E] {L : ℕ} {v : J → ZMod L}
    (h : Primitive (Bridge.extract D φ v)) : Primitive v := by
  intro r hr
  apply h r
  intro t
  unfold Bridge.extract
  split
  · simp only [Residues.pairValue, Function.comp_apply, sub_mul, add_mul, mul_assoc,
      hr, mul_zero, add_zero, sub_zero]
  · exact zero_mul _

/-- Verification directly certifies the raw scalar projection, without
any assumption on the support-vector columns of the candidate. -/
theorem verified_scalars [DecidableEq E] [DecidableEq I] [DecidableEq K]
    (P : Good n a s q N C) (hs : Pipeline.Sound s T.decoder)
    {v : J → ZMod (remaining n q C)} (idx : I ≃ Fin ((2^a)^2))
    (hv : Finish.verify P T (Bridge.extract D φ v) idx = true) :
    Primitive v :=
  extract_primitive (verified_primitive P hs _ idx hv)

/-- A relative table supplies primitive values on the sample. The
enumeration needed in the proof need not be given as input. -/
theorem relative_sample (P : Good n a s q N C) (hT : Finish.Valid s D H T)
    (W : Projection K (q^N-1) (remaining n q C))
    {log : E → ZMod (remaining n q C)} (hlog : Finish.Relative D W log) :
    Primitive (log ∘ T.V) := by
  classical
  let idx : I ≃ Fin ((2^a)^2) := Fintype.equivFinOfCardEq (by rw [hT.sound.card, P.s_eq])
  exact verified_sample P hT.sound log idx (Finish.verify_relative P hT W log hlog idx)

theorem relative_points (P : Good n a s q N C) (hT : Finish.Valid s D H T)
    (W : Projection K (q^N-1) (remaining n q C))
    {log : E → ZMod (remaining n q C)} (hlog : Finish.Relative D W log) :
    Primitive log :=
  fun r hr => relative_sample P hT W hlog r fun i => hr (T.V i)

/-- A relative identity at a single prime power suffices for primitivity
of the raw scalar block there. No ambient logarithm is required outside
the finite verification sample. -/
theorem relative_mod_primitive (P : Good n a s q N C) (hT : Finish.Valid s D H T)
    (W : Projection K (q^N-1) (remaining n q C))
    {m : ℕ} (ρ : ZMod (remaining n q C) →+* ZMod m) {v : J → ZMod m}
    (h : Bridge.Relative φ v (ρ ∘ Bridge.target D W)) : Primitive v := by
  let _ : NeZero (remaining n q C) := ⟨P.remaining_pos.ne'⟩
  let log : E → ZMod (remaining n q C) := fun t => W.log (D.alpha + D.x t)
  have hlog : Finish.Relative D W log := ⟨1, isUnit_one, fun _ _ _ => (one_mul _).symm⟩
  have hp := primitive_map ρ (relative_sample P hT W hlog)
  obtain ⟨b, hb, he⟩ := h
  obtain ⟨_, _, ht⟩ := hT.line
  intro r hr
  apply hp r
  intro i
  let t : D.twist := ⟨T.V i, (ht i).2.1⟩
  have ht₀ : t ≠ 0 := fun h₀ => (ht i).1 (congrArg Subtype.val h₀)
  change (ρ ∘ Bridge.target D W) t * (r : ZMod m) = 0
  apply hb.mul_left_cancel
  rw [mul_zero, ← mul_assoc, ← he t ht₀]
  simp only [Residues.pairValue, Function.comp_apply, sub_mul, add_mul, mul_assoc,
    hr, mul_zero, add_zero, sub_zero]

/-- In particular a true composite relative table has a primitive
scalar block and hence admits a Bézout certificate on that block alone. -/
theorem relative_primitive (P : Good n a s q N C) (hT : Finish.Valid s D H T)
    (W : Projection K (q^N-1) (remaining n q C))
    {v : J → ZMod (remaining n q C)}
    (h : Bridge.Relative φ v (Bridge.target D W)) : Primitive v :=
  relative_mod_primitive P hT W (RingHom.id _) h

end Public

end BinaryHecke.OddVerify
