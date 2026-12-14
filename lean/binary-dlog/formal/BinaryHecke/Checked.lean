import BinaryHecke.Arithmetic

/-!
# A finite checked procedure and its nonfailure criterion

`run_sound` applies to arbitrary operator tables and arbitrary column
lists. The only data needed for soundness are well-typed small field
parameters, the sizes of the ambient and input fields and the embedding.
`run_complete` proves the additional fact that the two checks succeed,
given the arithmetic data and the standard finite-field model.
-/

namespace BinaryHecke.Bridge

open BinaryKummer Parameters CRT

variable {n a s q N C : ℕ}
  {F X I E K Base Index G : Type*}
  [Fintype F] [Fintype I] [DecidableEq F] [DecidableEq I]
  [AddCommGroup E] [DecidableEq E] [Field K] [DecidableEq K]
  [Field Base] [Field Index] [Fintype Base] [Fintype Index] [DecidableEq Index]
  {A H : K} {D : Elliptic.Data q N E K}

/-- The first `Option` records whether the finite certificate passed.
The second records whether a discrete logarithm exists. -/
def run (P : Good n a s q N C) (D : Elliptic.Data q N E K)
    (B : Sparse.System (ZMod (remaining n q C)) F X X I) (φ : D.twist → I)
    (rows : List (Sparse.Row X X I)) (cols : List F) (ops : List I)
    (T : Finish.Plan a N Base Index E K) (idx : Index ≃ Fin ((2^a)^2)) (x y : K) :
    Option (Option ℕ) :=
  Finish.run P T (pointTable B rows cols ops D φ) idx x y

variable [Fintype K] [CharP K 2] [Field G] [Fintype G]

/-- Acceptance is unconditionally sound, even if the curve prescription,
neighbourhood data or arithmetic theorems used to select the table fail. -/
theorem run_sound (P : Good n a s q N C) (D : Elliptic.Data q N E K)
    (B : Sparse.System (ZMod (remaining n q C)) F X X I) (φ : D.twist → I)
    (rows : List (Sparse.Row X X I)) (cols : List F) (ops : List I)
    (T : Finish.Plan a N Base Index E K) (idx : Index ≃ Fin ((2^a)^2))
    (hK : Fintype.card K = q^N) (hG : Fintype.card G = 2^n) (u : G →+* K)
    (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) (answer : Option ℕ)
    (ha : run P D B φ rows cols ops T idx (u x) (u y) = some answer) :
    BinaryLog.Correct x y answer :=
  Finish.run_correct P T _ idx hK hG u x y hx hy answer ha

variable [NeZero N]

/-- The linear readout passes before any input pair has been specified.
Even the choice of ambient logarithm is internal to the proof. -/
theorem compile_complete (P : Good n a s q N C) (model : Anti.Ordinary D A H)
    (B : Sparse.System (ZMod (remaining n q C)) F X X I) (φ : D.twist → I)
    (h : Arithmetic P B D φ)
    (rows : List (Sparse.Row X X I)) (cols : List F) (ops : List I)
    (hr : ∀ r, r ∈ rows) (hc : ∀ c, c ∈ cols) (hi : ∀ i, i ∈ ops)
    (T : Finish.Plan a N Base Index E K) (hT : Finish.Valid s D H T)
    (idx : Index ≃ Fin ((2^a)^2)) (hK : Fintype.card K = q^N) :
    ∃ values, Finish.compile P T (pointTable B rows cols ops D φ) idx = some values := by
  obtain ⟨W⟩ := Finish.projection_exists P hK
  exact ⟨_,Finish.compile_relative P hT W _ (h.relative model hK W hr hc hi) idx⟩

/-- The same matrix and table serve arbitrary nonzero elements in any
embedded presentation of the input field. -/
theorem run_complete (P : Good n a s q N C) (model : Anti.Ordinary D A H)
    (B : Sparse.System (ZMod (remaining n q C)) F X X I) (φ : D.twist → I)
    (h : Arithmetic P B D φ)
    (rows : List (Sparse.Row X X I)) (cols : List F) (ops : List I)
    (hr : ∀ r, r ∈ rows) (hc : ∀ c, c ∈ cols) (hi : ∀ i, i ∈ ops)
    (T : Finish.Plan a N Base Index E K) (hT : Finish.Valid s D H T)
    (idx : Index ≃ Fin ((2^a)^2)) (hK : Fintype.card K = q^N)
    (hG : Fintype.card G = 2^n) (u : G →+* K)
    (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ answer, run P D B φ rows cols ops T idx (u x) (u y) = some answer ∧
      BinaryLog.Correct x y answer := by
  obtain ⟨W⟩ := Finish.projection_exists P hK
  exact Finish.run_relative P hT W _ (h.relative model hK W hr hc hi) idx hK hG u x y hx hy

section Preparation

variable {J : Type*} [Field J] [Fintype J] {mk : K → K → E}

/-- A completely specified choice of the sample points. Search is only
over fields of sizes at most q². -/
theorem run_prepared (P : Good n a s q N C) (model : Anti.Ordinary D A H)
    (B : Sparse.System (ZMod (remaining n q C)) F X X I) (φ : D.twist → I)
    (h : Arithmetic P B D φ)
    (rows : List (Sparse.Row X X I)) (cols : List F) (ops : List I)
    (hr : ∀ r, r ∈ rows) (hc : ∀ c, c ∈ cols) (hi : ∀ i, i ∈ ops)
    (hK : Fintype.card K = q^N) (hA : A^q=A) (hH : H^q=H) (hmv : H^(s^4) ≠ H)
    (hmk : Finish.Represents D A H mk) (e : Index →+* K) (ι : J →+* K)
    (enc : Base ≃ Fin (2^a)) (idx : Index ≃ Fin ((2^a)^2)) (labels : J ≃ Fin (q^2))
    (hG : Fintype.card G = 2^n) (u : G →+* K)
    (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ answer, run P D B φ rows cols ops (Finish.prepare P D A H mk e ι enc idx labels)
      idx (u x) (u y) = some answer ∧ BinaryLog.Correct x y answer :=
  run_complete P model B φ h rows cols ops hr hc hi _
    (Finish.prepare_valid P model hK hA hH hmv hmk e ι enc idx labels) idx hK hG u x y hx hy

end Preparation

end BinaryHecke.Bridge
