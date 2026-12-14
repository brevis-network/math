import BinaryKummer.FamilyLog
import BinaryLog.Search

/-!
# Choosing a decoder for the transformed Kummer element

The only search below tests a list of size `s² = q`. It is independent of
the exponent and of the values of the linear table.
-/

namespace BinaryKummer.Family

open BinaryLog BinaryLog.Pipeline

variable {a s q b j : ℕ} {I L K F : Type*} [Field I] [Field L] [Field K] [Field F]
variable [DecidableEq I] [DecidableEq K]

/-- Search for the second orbit, starting with the given first element. -/
def prepareData (p : Parameters a s q b j) (e : I →+* K) (x : K)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) :
    Option (Data a (4*b) F I K) :=
  match (Search.elements idx).find? (Search.passScalar s (4*b) e x) with
  | none => none
  | some u =>
    let hle : 4*b ≤ 2^a := by
      rw [← p.hs]
      have := (size_bounds p.hd p.size).2.1
      omega
    let ξ := (Fin.castLEEmb hle).trans enc.symm.toEmbedding
    some ⟨e,x,u,enc,ξ,⟨0,by have := p.hd; omega⟩⟩

def Table.prepare (T : Table I L K) (p : Parameters a s q b j)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) :
    Option (Data a (4*b) F I K) :=
  prepareData p T.embedding (T.eta q j) enc idx

variable [Fintype I] [CharP K 2]

/-- The search succeeds for every pair satisfying the orbit hypotheses,
independently of any logarithm data. -/
theorem prepareData_sound (p : Parameters a s q b j) (e : I →+* K)
    {θ ω : K} (t : Pair q θ ω)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) :
    ∃ A : Data a (4*b) F I K,
      prepareData p e (beta q j θ ω)⁻¹ enc idx = some A ∧
      Sound s A ∧ A.e = e ∧ A.α = (beta q j θ ω)⁻¹ := by
  let x := (beta q j θ ω)⁻¹
  have hI : Fintype.card I = s^2 := by
    rw [p.hs]
    exact (Fintype.card_congr idx).trans (Fintype.card_fin _)
  have hd := p.hd
  obtain ⟨v,hv,hsep,hne,_⟩ := choose_scalar K I e x hI hd p.size (t.inverse_orbit p)
  obtain ⟨u,hu,hpass⟩ := Search.first_valid idx (Search.passScalar s (4*b) e x)
    ⟨v,(Search.passScalar_iff ..).mpr ⟨hv,hne,hsep⟩⟩
  obtain ⟨hfix,hzero,hinj⟩ := (Search.passScalar_iff ..).mp hpass
  have hu0 : u ≠ 0 := by
    intro he
    have ht := hzero (⟨0,by omega⟩,true)
    simp [orbit,he] at ht
  have hlarge : x^(s^2) ≠ x := by
    intro he
    have hh : (⟨2,by omega⟩ : Fin (4*b)) = ⟨0,by omega⟩ :=
      t.inverse_orbit p (by simpa [x] using he)
    exact (by decide : (2:ℕ) ≠ 0) (congrArg Fin.val hh)
  have hle : 4*b ≤ 2^a := by
    rw [← p.hs]
    have := (size_bounds hd p.size).2.1
    omega
  let ξ := (Fin.castLEEmb hle).trans enc.symm.toEmbedding
  refine ⟨⟨e,x,u,enc,ξ,⟨0,by omega⟩⟩,?_,
    ⟨hd,p.hs,p.size,hI,hfix,hu0,t.inverse_fixed p,hlarge,hinj,hzero⟩,rfl,rfl⟩
  unfold x at hu
  simp only [prepareData,hu]
  rfl

omit [DecidableEq I] [DecidableEq K] in
theorem exists_sound [Fintype F] (p : Parameters a s q b j) (e : I →+* K)
    {θ ω : K} (t : Pair q θ ω) (hF : Fintype.card F = s) (hI : Fintype.card I = q) :
    ∃ A : Data a (4*b) F I K, Sound s A ∧ A.e = e ∧ A.α = (beta q j θ ω)⁻¹ := by
  classical
  let enc := Fintype.equivFinOfCardEq (hF.trans p.hs)
  let idx := Fintype.equivFinOfCardEq (hI.trans (p.hq.trans (congrArg (·^2) p.hs)))
  obtain ⟨A,_,ha⟩ := prepareData_sound p e t enc idx
  exact ⟨A,ha⟩

theorem CorrectTable.prepare_sound [Fintype L] {T : Table I L K} (h : CorrectTable q T)
    (p : Parameters a s q b j) (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) :
    ∃ A : Data a (4*b) F I K, T.prepare p enc idx = some A ∧
      Sound s A ∧ A.e = T.embedding ∧ A.α = T.eta q j :=
  prepareData_sound p T.embedding h.pair enc idx

end BinaryKummer.Family
