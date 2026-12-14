import BinaryHecke.Branches
import BinaryHecke.BridgeSolve
import BinaryHecke.Run
import BinaryHecke.PadicPair

/-!
# Local arithmetic inputs and the checked answer

Only matrix entries and point labels are used by the two eliminations.
The objects in `Place` are used exclusively in the nonfailure proof.
In particular the operator algebra, generic representations and prime
powers can be chosen independently for each retained prime.
-/

namespace BinaryHecke.Bridge

open BinaryKummer Parameters Cocycle GaloisBound Dihedral DihedralGroup CRT
open scoped BinaryHecke.LocalParameters

variable {n a s q N C : ℕ} [NeZero N]
  {K E : Type*} [Field K] [CharP K 2] [AddCommGroup E]
  {F X I : Type*} [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I] {D : Elliptic.Data q N E K}

/-- Data at one retained prime. The lift, operator algebra and Frobenius
representatives do not appear in the computational definitions. -/
inductive Place (P : Good n a s q N C) {p e : ℕ} [Fact p.Prime]
    (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (sys : Sparse.System (ZMod (p^e)) F X X I)
    (D : Elliptic.Data q N E K) (φ : D.twist → I) : Prop
  | realize {G T S V Y J : Type}
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CommRing T] [Algebra ℤ_[p] T] [TopologicalSpace T] [IsTopologicalAddGroup T]
      [T2Space T] [ContinuousSMul ℤ_[p] T]
      [Field S] [TopologicalSpace S] [T2Space S] [Algebra ℤ_[p] S]
      [ContinuousAdd S] [ContinuousSMul ℤ_[p] S]
      [AddCommGroup V] [Module ℤ_[p] V] [Module T V] [IsScalarTower ℤ_[p] T V]
      [Module (ZMod (p^e)) V] [SMulCommClass T (ZMod (p^e)) V]
      [IsScalarTower ℤ_[p] (ZMod (p^e)) V]
      {w : V →ₗ[ZMod (p^e)] ZMod (p^e)} {v : I → T}
      {π : G →* DihedralGroup N} {aug : T →ₐ[ℤ_[p]] ℤ_[p]}
      {z f deck : G} {degree : G → ZMod p} {frob : D.twist → G}
      (pair : Sparse.System.PadicInput.{0, _, _, _, 0, 0} sys w aug v)
      (old : Old.Certificate P he hd aug)
      (onto : Function.Surjective π) (marked : π f = r 2)
      (tame : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
      (geometry : Geometry n (PadicCharacter.lift P he hd) π D z degree deck frob)
      (turn : π deck = r 1) (points : ∀ x, π (frob x) = sr 0)
      (spectrum : Spectrum (PadicCharacter.lift P he hd) π aug v φ frob S Y J) :
      Place P he hd sys D φ

variable {P : Good n a s q N C} {B : Sparse.System (ZMod (remaining n q C)) F X X I}
  {φ : D.twist → I} {A H : K}

/-- Every retained prime can use its own system of arithmetic witnesses.
For the trivial modulus the condition is vacuous. -/
def Arithmetic (P : Good n a s q N C)
    (B : Sparse.System (ZMod (remaining n q C)) F X X I)
    (D : Elliptic.Data q N E K) (φ : D.twist → I) : Prop :=
  ∀ l : (remaining n q C).primeFactors,
    letI : Fact (l:ℕ).Prime := ⟨CRT.prime l⟩
    Place P (CRT.exp_pos l) (Nat.ordProj_dvd _ (l:ℕ)) (B.map (CRT.red l)) D φ

variable [Fintype K]

/-- Full prime-power accuracy of both the kernel description and its
values follows from the arithmetic data. -/
theorem Arithmetic.component (H₀ : Arithmetic P B D φ) (model : Anti.Ordinary D A H)
    (hK : Fintype.card K = q^N) (W : Projection K (q^N-1) (remaining n q C))
    (l : (remaining n q C).primeFactors) :
    Component (B.map (red l)) φ (red l ∘ target D W) := by
  have : Fact (l:ℕ).Prime := ⟨CRT.prime l⟩
  cases H₀ l with
  | realize pair old onto marked tame geometry turn points spectrum =>
    exact of_spectrum P (exp_pos l) (Nat.ordProj_dvd _ (l:ℕ)) hK W model φ
      pair.perfect old onto marked tame geometry turn points spectrum

variable [DecidableEq E]
  {rows : List (Sparse.Row X X I)} {cols : List F} {ops : List I}

theorem Arithmetic.relative (H₀ : Arithmetic P B D φ) (model : Anti.Ordinary D A H)
    (hK : Fintype.card K = q^N) (W : Projection K (q^N-1) (remaining n q C))
    (hr : ∀ r, r ∈ rows) (hc : ∀ c, c ∈ cols) (hi : ∀ i, i ∈ ops) :
    Finish.Relative D W (pointTable B rows cols ops D φ) := by
  have : NeZero (remaining n q C) := ⟨P.remaining_pos.ne'⟩
  exact pointTable_correct B φ W (H₀.component model hK W) _ _ _ hr hc hi

end BinaryHecke.Bridge
