import BinaryHecke.Verify
import BinaryLog.Execute

/-!
# Running the verified binary solver

Both the finite check and the online computation are specified by
ordinary definitions. The offline stage saves one logarithm per labelled
sample. The online stage uses the field elimination algorithm and the
concrete multiplicity reader. No enumeration of the ambient field or
external solution to a linear system is an argument to these functions.
-/

namespace BinaryHecke.Finish

open BinaryLog BinaryKummer Parameters

variable {n a s q N C : ℕ} {F I E K : Type*} [Field F] [Field I] [Field K]
  [DecidableEq K] {T : Plan a N F I E K}

/-- Materialize the full coordinate table in sampling order. -/
def coordinates (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2)) :
    Vector ℕ ((2^a)^2) :=
  let A := Normalize.bases T.decoder s (norm n q N)
  let t := Normalize.complete A p.strip_disjoint (large p T log)
    (factors p) (Search.elements idx)
  Vector.ofFn (t ∘ idx.symm)

theorem coordinates_get (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2)) (i : I) :
    (coordinates p T log idx).get (idx i) =
      Normalize.complete (Normalize.bases T.decoder s (norm n q N))
        p.strip_disjoint (large p T log) (factors p) (Search.elements idx) i := by
  simp [coordinates,Vector.get]
  congr 1
  exact idx.symm_apply_apply i

variable [DecidableEq I]

/-- The plan and table are both checked before the input pair is known. -/
def compile (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2)) :
    Option (Vector ℕ ((2^a)^2)) :=
  if decoderOK p T && verify p T log idx then some (coordinates p T log idx) else none

theorem compile_iff (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (t : Vector ℕ ((2^a)^2)) :
    compile p T log idx = some t ↔
      decoderOK p T = true ∧ verify p T log idx = true ∧ coordinates p T log idx = t := by
  cases h₁ : decoderOK p T <;> cases h₂ : verify p T log idx <;> simp [compile,h₁,h₂]

theorem compile_none (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2)) :
    compile p T log idx = none ↔ decoderOK p T = false ∨ verify p T log idx = false := by
  cases hd : decoderOK p T <;> cases hv : verify p T log idx <;> simp [compile,hd,hv]

variable [Fintype I] [Fintype F]

/-- The online computation takes the stored vector and the input elements.
The total binary degree sets the number of squarings for trace extraction. -/
def online (_p : Good n a s q N C) (T : Plan a N F I E K)
    (idx : I ≃ Fin ((2^a)^2)) (t : Vector ℕ ((2^a)^2)) (x y : K) : Option ℕ :=
  Execute.solve (a*8*N) T.decoder s (2^n-1) (norm n q N) (fun i => t.get (idx i)) x y

/-- The outer option records a failure of the checks. The inner one
records whether the target lies in the subgroup of the base. -/
def run (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (x y : K) : Option (Option ℕ) :=
  (compile p T log idx).map fun t => online p T idx t x y

theorem run_none (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2)) (x y : K) :
    run p T log idx x y = none ↔ decoderOK p T = false ∨ verify p T log idx = false := by
  rw [run,Option.map_eq_none_iff,compile_none]

private theorem norm_target (p : Good n a s q N C) :
    norm n q N * (2^n-1) = s^(8*N)-1 := by
  rw [norm_mul p,pow_mul,← p.q_eq]

variable [CharP K 2] [PerfectRing K 2]

/-- A compiled vector always carries logarithms for a single element of
the prescribed order, including when the retained modulus is one. -/
theorem compile_spec (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    {t : Vector ℕ ((2^a)^2)} (ht : compile p T log idx = some t) :
    Pipeline.Sound s T.decoder ∧
      ∃ γ : K, orderOf γ = 2^n-1 ∧ ∀ i, γ ^ t.get (idx i) =
        normBase s T.decoder.e T.decoder.α i ^ norm n q N ∧ t.get (idx i) < 2^n-1 := by
  obtain ⟨hd,hv,rfl⟩ := (compile_iff _ _ _ _ _).mp ht
  have hs := (decoderOK_iff p T idx).mp hd
  have hl := (verify_iff p hs log idx).mp hv
  obtain ⟨hp,hA,hf⟩ := Normalize.bases_spec hs (norm_pos p) (norm_target p)
  rw [← smooth_mul n q C] at hp hA hf
  have cover (i : I) : i ∈ Search.elements idx :=
    List.mem_map.mpr ⟨idx i,List.mem_finRange _,idx.symm_apply_apply _⟩
  obtain ⟨ho,hlogs⟩ := Normalize.complete_spec _ hp p.strip_disjoint
    _ hl (factors p) _ cover hA hf
  refine ⟨hs,_,ho.trans (smooth_mul _ _ _),fun i => ?_⟩
  rw [coordinates_get]
  exact ⟨(hlogs i).1,(hlogs i).2.trans_eq (smooth_mul _ _ _)⟩

variable [Fintype K] {G : Type*} [Field G] [Fintype G]

/-- For every accepted vector, the executable decoder answers all pairs
in all embedded presentations of the input field. -/
theorem online_correct (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    {t : Vector ℕ ((2^a)^2)} (ht : compile p T log idx = some t)
    (hK : Fintype.card K = q^N) (hG : Fintype.card G = 2^n)
    (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    Correct x y (online p T idx t (f x) (f y)) := by
  obtain ⟨hs,γ,ho,hl⟩ := compile_spec p T log idx ht
  let _ : NeZero (s^(8*N)-1) := ⟨hs.group_pos.ne'⟩
  let _ : NeZero (2^n-1) := ⟨p.M_pos.ne'⟩
  have hk : Fintype.card K = 2^(a*8*N) := by rw [hK,p.q_power,pow_mul 2 (a*8)]
  have he (z : G) (hz : z ≠ 0) : f z ^ (2^n-1) = 1 := by
    rw [← hG,← map_pow,FiniteField.pow_card_sub_one_eq_one _ hz,map_one]
  exact (correct_map f x y _).mp
    (Execute.solve_correct hk hs (norm_target p) (norm_pos p)
      (ho ▸ pow_orderOf_eq_one γ) (fun i => (hl i).1) _ _ (he x hx) (he y hy))

/-- Despite the different choice of enumeration and linear elimination,
the returned answer agrees with the mathematical specification. -/
theorem run_eq_verified (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (hK : Fintype.card K = q^N) (hG : Fintype.card G = 2^n)
    (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    run p T log idx (f x) (f y) = verified p T log idx (f x) (f y) := by
  cases ht : compile p T log idx with
  | none =>
    rw [run,ht,Option.map_none,eq_comm,verified_eq_none]
    exact (compile_none _ _ _ _).mp ht
  | some t =>
    obtain ⟨hd,hv,_⟩ := (compile_iff _ _ _ _ _).mp ht
    rw [run,ht,Option.map_some,eq_comm,verified_iff p T log idx hG f x y hx hy]
    exact ⟨hd,hv,online_correct p T log idx ht hK hG f x y hx hy⟩

/-- Unconditional soundness of the answer after the two finite checks. -/
theorem run_correct (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (hK : Fintype.card K = q^N) (hG : Fintype.card G = 2^n)
    (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
    (answer : Option ℕ) (hanswer : run p T log idx (f x) (f y) = some answer) :
    Correct x y answer := by
  rw [run_eq_verified p T log idx hK hG f x y hx hy] at hanswer
  exact verified_correct p T log idx hG f x y hx hy answer hanswer

/-- Equivalence for all three possible results. -/
theorem run_iff (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (hK : Fintype.card K = q^N) (hG : Fintype.card G = 2^n)
    (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) (answer : Option ℕ) :
    run p T log idx (f x) (f y) = some answer ↔
      decoderOK p T = true ∧ verify p T log idx = true ∧ Correct x y answer := by
  rw [run_eq_verified p T log idx hK hG f x y hx hy,
    verified_iff p T log idx hG f x y hx hy]

variable [AddCommGroup E] {D : Elliptic.Data q N E K} {H A : K}

omit [Fintype K] in
theorem compile_relative (p : Good n a s q N C) (hT : Valid s D H T)
    (W : Projection K (q^N-1) (remaining n q C))
    (log : E → ZMod (remaining n q C)) (hlog : Relative D W log)
    (idx : I ≃ Fin ((2^a)^2)) :
    compile p T log idx = some (coordinates p T log idx) :=
  (compile_iff _ _ _ _ _).mpr
    ⟨(decoderOK_iff p T idx).mpr hT.sound,verify_relative p hT W log hlog idx,rfl⟩

/-- The relative-coordinate condition guarantees the checks succeed. -/
theorem run_relative (p : Good n a s q N C) (hT : Valid s D H T)
    (W : Projection K (q^N-1) (remaining n q C))
    (log : E → ZMod (remaining n q C)) (hlog : Relative D W log)
    (idx : I ≃ Fin ((2^a)^2)) (hK : Fintype.card K = q^N) (hG : Fintype.card G = 2^n)
    (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ answer, run p T log idx (f x) (f y) = some answer ∧ Correct x y answer := by
  rw [run_eq_verified p T log idx hK hG f x y hx hy]
  exact verified_relative p hT W log hlog idx hG f x y hx hy

/-- Using the plan from the explicit small-field searches also gives
the guarantee for every pair. -/
theorem run_prepared {J : Type*} [Field J] [Fintype J] {mk : K → K → E}
    (p : Good n a s q N C) (model : Anti.Ordinary D A H)
    (hK : Fintype.card K = q^N) (hA : A^q=A) (hH : H^q=H) (hmv : H^(s^4) ≠ H)
    (hmk : Represents D A H mk) (e : I →+* K) (ι : J →+* K)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (labels : J ≃ Fin (q^2))
    (W : Projection K (q^N-1) (remaining n q C))
    (log : E → ZMod (remaining n q C)) (hlog : Relative D W log)
    (hG : Fintype.card G = 2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ answer, run p (prepare p D A H mk e ι enc idx labels) log idx (f x) (f y)
      = some answer ∧ Correct x y answer :=
  run_relative p (prepare_valid p model hK hA hH hmv hmk e ι enc idx labels)
    W log hlog idx hK hG f x y hx hy

end BinaryHecke.Finish
