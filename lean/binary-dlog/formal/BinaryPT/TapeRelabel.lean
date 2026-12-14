import BinaryPT.PublicStatement
import BinaryPT.Main

/-!
# Numbering the states and tape alphabet

Reserve state zero for the initial state and tape symbols zero, one and
two for the blank and the two bits. The remaining numbers can hold a
copy of the entire old finite type. Unused codes need no special treatment
because a mapped transition always stays in the image. A single mapped
transition still performs exactly one TM0 instruction.
-/

namespace BinaryDLP

open Turing BinaryPT.SingleTape

/-- Prepend one distinguished value to a finite decoding table. -/
private def prepend {A : Type} {n : ℕ} (x : A) (f : Fin n → A) : Fin (n+1) → A :=
  Fin.cases (motive := fun _ => A) x f

private theorem stateCodes {Q : Type} [Inhabited Q] (h : Finite Q) :
    ∃ (s : ℕ) (g : Q → Fin (s+1)) (d : Fin (s+1) → Q),
      g default = 0 ∧ ∀ q, d (g q) = q := by
  classical
  obtain ⟨s,⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp h
  let g : Q → Fin (s+1) := fun q => if q = default then 0 else (e q).succ
  refine ⟨s,g,prepend default e.symm,if_pos rfl,fun q => ?_⟩
  unfold g
  split
  next hq => exact hq.symm
  next => exact e.symm_apply_apply q

private theorem symbolCodes :
    ∃ (a : ℕ) (f : PointedMap Column (Fin (a+3))) (d : PointedMap (Fin (a+3)) Column),
      Function.RightInverse f d ∧ ∀ b, f (embed b) = if b then 2 else 1 := by
  obtain ⟨hf,hi,hb⟩ := BinaryPT.alphabet
  obtain ⟨a,⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp hf
  let code : Column → Fin (a+3) := fun c =>
    if c = default then 0 else if c = embed false then 1 else
    if c = embed true then 2 else (e c).succ.succ.succ
  let read := prepend default (prepend (embed false) (prepend (embed true) e.symm))
  refine ⟨a,⟨code,if_pos rfl⟩,⟨read,rfl⟩,fun c => ?_,fun b => ?_⟩
  · change read (code c) = c
    unfold code
    split_ifs with h₀ h₁ h₂
    · exact h₀.symm
    · exact h₁.symm
    · exact h₂.symm
    · exact e.symm_apply_apply c
  · change code (embed b) = _
    cases b <;> simp [code,hb,hi.eq_iff]

private theorem mapTape {a : ℕ} (f : PointedMap Column (Fin (a+3)))
    (hb : ∀ b, f (embed b) = if b then 2 else 1) (w : List Bool) :
    (Tape.mk₁ (w.map embed)).map f = tape w := by
  simp only [Tape.map_mk₁,List.map_map,Function.comp_def,hb,tape]

/-- Renaming commutes with the option-valued step, including at a halt. -/
private theorem mapStep {Q : Type} [Inhabited Q] {a s : ℕ}
    (M : TM0.Machine Column Q) (f : PointedMap Column (Fin (a+3)))
    (d : PointedMap (Fin (a+3)) Column) (g : Q → Fin (s+1)) (r : Fin (s+1) → Q)
    (hf : Function.RightInverse f d) (hg : ∀ q, r (g q) = q) :
    Function.Semiconj (Option.map (TM0.Cfg.map f g))
      (fun z => z.bind (TM0.step M)) (fun z => z.bind (TM0.step (M.map f d g r))) := by
  intro z
  cases z with
  | none => rfl
  | some c =>
    exact M.map_step f d g r (S := Set.univ) hf (fun q _ => hg q) c (Set.mem_univ _)

/-- Transport the raw word solver to the standalone numerical specification.
Both the step count and the word on the final tape are preserved. -/
theorem transport (hc : ∀ w : List Bool, Correct w (BinaryPT.Raw.result w)) :
    PolynomialTime := by
  obtain ⟨Q,hQ,M,k,hf,hm⟩ := BinaryPT.one_tape
  obtain ⟨s,g,r,hzero,hg⟩ := stateCodes hf
  obtain ⟨a,f,d,hd,hb⟩ := symbolCodes
  have step := mapStep M f d g r hd hg
  refine ⟨a,s,k,M.map f d g r,fun w => ?_⟩
  obtain ⟨j,hj,q,hr,hh⟩ := hm w
  refine ⟨j,hj,g q,BinaryPT.Raw.result w,?_,?_,hc w⟩
  · have h := step.iterate_right j (some (TM0.init (w.map embed)))
    rw [hr] at h
    simp only [Option.map_some,TM0.init,TM0.Cfg.map,hzero,mapTape f hb] at h
    exact h.symm
  · have h := M.map_step f d g r (S := Set.univ) hd (fun q _ => hg q)
      ⟨q,Tape.mk₁ ((BinaryPT.Raw.result w).map embed)⟩ (Set.mem_univ _)
    rw [hh] at h
    simp only [Option.map_none,TM0.Cfg.map,mapTape f hb] at h
    exact h.symm

end BinaryDLP
