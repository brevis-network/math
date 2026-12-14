import BinaryHecke.PlanSearch

/-!
# Independent verification of the projected logarithm table

The test reconstructs a generator by Bézout and checks its power
equations on the finite sample. It checks precisely the coordinates
used by the decoder. It makes no assertion about any point outside
that sample, nor about the procedure which computed the table.

The outer option in `checked` records whether verification succeeded.
A negative discrete-log result is represented by `some none`.
-/

namespace BinaryHecke

open BinaryLog BinaryKummer Parameters

namespace Normalize

variable {I K : Type*} [Field K] [DecidableEq K] {S L : ℕ}

/-- Reconstruct the base, then check one period and all sample powers.
There is no factorization of L in this test. -/
def checkLarge (A : I → K) (S L : ℕ) (is : List I) (large : I → ℕ) : Bool :=
  let g := recoverBase L (fun i => A i ^ S) is large
  decide (g^L=1) && is.all (fun i => decide (g^(large i)=A i^S))

theorem checkLarge_iff (A : I → K) (hM : 0 < S*L) (is : List I)
    (cover : ∀ i, i ∈ is) (large : I → ℕ) (hf : PrimePower.Faithful A (S*L)) :
    checkLarge A S L is large = true ↔
      ∃ g : K, orderOf g = L ∧ ∀ i, g ^ large i = A i ^ S := by
  simp only [checkLarge,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨hg,ht⟩
    have hall := fun i => ht i (cover i)
    exact ⟨_,(large_spec A hM large hg hall is cover hf).2,hall⟩
  · rintro ⟨g,ho,hg⟩
    have hp : g^L = 1 := ho ▸ pow_orderOf_eq_one g
    rw [(large_spec A hM large hp hg is cover hf).1]
    exact ⟨hp,fun i _ => hg i⟩

end Normalize

namespace Finish

variable {n a s q N C : ℕ} {F I E K : Type*} [Field F] [Field I] [Field K]
  [DecidableEq K] {T : Plan a N F I E K}

/-- Project the linear logs to exactly the paired table entries needed. -/
def large (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) : I → ℕ :=
  let _ : NeZero (remaining n q C) := ⟨p.remaining_pos.ne'⟩
  Anti.large s log T.V

/-- Public test performed before either input element is supplied. -/
def verify (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2)) : Bool :=
  Normalize.checkLarge (Normalize.bases T.decoder s (norm n q N))
    (smooth n q C) (remaining n q C) (Search.elements idx) (large p T log)

private theorem norm_decoder (p : Good n a s q N C) :
    norm n q N * (2^n-1) = s^(8*N)-1 := by
  rw [norm_mul p,pow_mul,← p.q_eq]

variable [Fintype I] [Fintype F] [DecidableEq I] [CharP K 2] [PerfectRing K 2]

/-- An accepted table is exactly a table with one common projected
generator. This uses only the soundness of the quadratic decoder. -/
theorem verify_iff (p : Good n a s q N C) (hs : Pipeline.Sound s T.decoder)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2)) :
    verify p T log idx = true ↔
      ∃ g : K, orderOf g = remaining n q C ∧ ∀ i,
        g ^ large p T log i =
          (normBase s T.decoder.e T.decoder.α i ^ norm n q N) ^ smooth n q C := by
  obtain ⟨hp,_,hf⟩ := Normalize.bases_spec hs (norm_pos p) (norm_decoder p)
  rw [← smooth_mul n q C] at hp hf
  have cover (i : I) : i ∈ Search.elements idx :=
    List.mem_map.mpr ⟨idx i,List.mem_finRange _,idx.symm_apply_apply _⟩
  exact Normalize.checkLarge_iff _ hp _ cover _ hf

/-- A genuine relative table always passes the independent power checks. -/
theorem verify_relative [AddCommGroup E] {D : Elliptic.Data q N E K} {H : K}
    (p : Good n a s q N C) (hT : Valid s D H T)
    (W : Projection K (q^N-1) (remaining n q C))
    (log : E → ZMod (remaining n q C)) (hlog : Relative D W log)
    (idx : I ≃ Fin ((2^a)^2)) : verify p T log idx = true := by
  apply (verify_iff p hT.sound log idx).mpr
  have hq := p.q_eq
  subst q
  let _ : NeZero (remaining n (s^8) C) := ⟨p.remaining_pos.ne'⟩
  have hw := W.value
  rw [projection_power p] at hw
  obtain ⟨c,hα,hV⟩ := hT.line
  rw [hα]
  exact Anti.large_spec D p.s_eq hT.moves T.decoder.e T.V hV
    log W.γ W.order W.log hw hlog

/-- Return none if the table is invalid. For a valid table the inner
option distinguishes a logarithm from nonmembership. -/
noncomputable def checked (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (x y : K) : Option (Option ℕ) :=
  if verify p T log idx then some (solve p T log x y) else none

omit [CharP K 2] [PerfectRing K 2] in
theorem checked_eq_some (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (x y : K) (answer : Option ℕ) :
    checked p T log idx x y = some answer ↔
      verify p T log idx = true ∧ solve p T log x y = answer := by
  unfold checked
  split <;> simp_all

omit [CharP K 2] [PerfectRing K 2] in
theorem checked_eq_none (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2)) (x y : K) :
    checked p T log idx x y = none ↔ verify p T log idx = false := by
  unfold checked
  split <;> simp_all

variable {G : Type*} [Field G] [Fintype G]

/-- A passing table works for all inputs. No elliptic or Hecke condition
on the table is required. -/
theorem solve_verified (p : Good n a s q N C) (hs : Pipeline.Sound s T.decoder)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (hv : verify p T log idx = true)
    (hG : Fintype.card G = 2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    Correct x y (solve p T log (f x) (f y)) := by
  have hl := (verify_iff p hs log idx).mp hv
  exact Normalize.solve_embedded hs (smooth_mul _ _ _) p.strip_disjoint
    (norm_pos p) (norm_decoder p) _ hl (factors p) Finset.univ.toList (by simp)
    (by rw [hG]) f x y hx hy

/-- The verifier may reject, but an accepted answer is always correct,
including a negative answer. -/
theorem checked_correct (p : Good n a s q N C) (hs : Pipeline.Sound s T.decoder)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (hG : Fintype.card G = 2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
    (answer : Option ℕ) (hanswer : checked p T log idx (f x) (f y) = some answer) :
    Correct x y answer := by
  obtain ⟨hv,he⟩ := (checked_eq_some _ _ _ _ _ _ _).mp hanswer
  rw [← he]
  exact solve_verified p hs log idx hv hG f x y hx hy

omit [Fintype G] in
private theorem answer_unique {x y : G} {r t : Option ℕ}
    (hr : Correct x y r) (ht : Correct x y t) : r = t := by
  cases r with
  | none =>
    cases t with
    | none => rfl
    | some v => exact (hr ⟨v,ht.1⟩).elim
  | some u =>
    cases t with
    | none => exact (ht ⟨u,hr.1⟩).elim
    | some v => exact congrArg some (Nat.le_antisymm (hr.2 _ ht.1) (ht.2 _ hr.1))

/-- The exact decision contract. In particular, `some none` is returned
precisely when verification passed and there is no exponent. -/
theorem checked_iff (p : Good n a s q N C) (hs : Pipeline.Sound s T.decoder)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (hG : Fintype.card G = 2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
    (answer : Option ℕ) :
    checked p T log idx (f x) (f y) = some answer ↔
      verify p T log idx = true ∧ Correct x y answer := by
  rw [checked_eq_some]
  refine and_congr_right fun hv => ?_
  have hr := solve_verified p hs log idx hv hG f x y hx hy
  exact ⟨fun he => he ▸ hr,answer_unique hr⟩

/-- A relative table gives a successful verification and an answer for
every pair. Neither result depends on the choice of labelling. -/
theorem checked_relative [AddCommGroup E] {D : Elliptic.Data q N E K} {H : K}
    (p : Good n a s q N C) (hT : Valid s D H T)
    (W : Projection K (q^N-1) (remaining n q C))
    (log : E → ZMod (remaining n q C)) (hlog : Relative D W log)
    (idx : I ≃ Fin ((2^a)^2)) (hG : Fintype.card G = 2^n) (f : G →+* K)
    (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ answer, checked p T log idx (f x) (f y) = some answer ∧ Correct x y answer := by
  have hv := verify_relative p hT W log hlog idx
  exact ⟨_,(checked_eq_some _ _ _ _ _ _ _).mpr ⟨hv,rfl⟩,
    solve_verified p hT.sound log idx hv hG f x y hx hy⟩

/-- Independently inspect the proposed decoder, including the entire
pair of orbits. The remaining size checks follow from the arithmetic
parameters and the supplied indexing equivalence. -/
def decoderOK (_p : Good n a s q N C) (T : Plan a N F I E K) : Bool :=
  let D := T.decoder
  decide (D.α ^ (s^(8*N)) = D.α ∧ D.α ^ (s^2) ≠ D.α) &&
    Search.passScalar s (8*N) D.e D.α D.u

omit [Fintype F] [CharP K 2] [PerfectRing K 2] in
theorem decoderOK_iff (p : Good n a s q N C) (T : Plan a N F I E K)
    (idx : I ≃ Fin ((2^a)^2)) :
    decoderOK p T = true ↔ Pipeline.Sound s T.decoder := by
  simp only [decoderOK,Bool.and_eq_true,decide_eq_true_eq,Search.passScalar_iff]
  constructor
  · rintro ⟨⟨hp,hl⟩,hf,hne,hinj⟩
    have hd : 3 ≤ 8*N := by have := p.N_pos; omega
    have hi : Fintype.card I = s^2 := by
      rw [p.s_eq]
      exact (Fintype.card_congr idx).trans (Fintype.card_fin _)
    have hu : T.decoder.u ≠ 0 := by
      intro he
      have hn := hne (⟨0,by omega⟩,true)
      simp [orbit,he] at hn
    exact ⟨hd,p.s_eq,PlanSearch.size p,hi,hf,hu,hp,hl,hinj,hne⟩
  · intro h
    exact ⟨⟨h.period,h.large⟩,h.fixed,h.nonzero,h.distinct⟩

/-- Check both the plan and the table before returning an answer.
Here the plan itself may be supplied by an unverified procedure. -/
noncomputable def verified (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (x y : K) : Option (Option ℕ) :=
  if decoderOK p T then checked p T log idx x y else none

omit [CharP K 2] [PerfectRing K 2] in
theorem verified_eq_none (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2)) (x y : K) :
    verified p T log idx x y = none ↔
      decoderOK p T = false ∨ verify p T log idx = false := by
  cases hd : decoderOK p T <;> simp [verified,hd,checked_eq_none]

/-- A specification with no assumed soundness of the submitted plan,
the elliptic model or the table. -/
theorem verified_iff (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (hG : Fintype.card G = 2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
    (answer : Option ℕ) :
    verified p T log idx (f x) (f y) = some answer ↔
      decoderOK p T = true ∧ verify p T log idx = true ∧ Correct x y answer := by
  by_cases hd : decoderOK p T = true
  · have hs := (decoderOK_iff p T idx).mp hd
    rw [verified,if_pos hd,checked_iff p hs log idx hG f x y hx hy]
    exact (and_iff_right hd).symm
  · simp [verified,hd]

theorem verified_correct (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2))
    (hG : Fintype.card G = 2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0)
    (answer : Option ℕ) (hanswer : verified p T log idx (f x) (f y) = some answer) :
    Correct x y answer :=
  ((verified_iff p T log idx hG f x y hx hy answer).mp hanswer).2.2

theorem verified_relative [AddCommGroup E] {D : Elliptic.Data q N E K} {H : K}
    (p : Good n a s q N C) (hT : Valid s D H T)
    (W : Projection K (q^N-1) (remaining n q C))
    (log : E → ZMod (remaining n q C)) (hlog : Relative D W log)
    (idx : I ≃ Fin ((2^a)^2)) (hG : Fintype.card G = 2^n) (f : G →+* K)
    (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ answer, verified p T log idx (f x) (f y) = some answer ∧ Correct x y answer := by
  simp only [verified,if_pos ((decoderOK_iff p T idx).mpr hT.sound)]
  exact checked_relative p hT W log hlog idx hG f x y hx hy

end Finish
end BinaryHecke
