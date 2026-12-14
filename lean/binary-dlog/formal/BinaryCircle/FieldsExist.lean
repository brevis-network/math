import BinaryCircle.Fields

/-!
# Existence of compatible binary field presentations

Construct the three finite fields at degrees 2a, 4a and 2ad. The
base-to-ambient map is the composite of the two subfield embeddings,
so all three algebra structures form a tower. Existence of a binary
basis supplies the trace coordinates. This is a mathematical existence
result and does not specify a bit-level field construction.
-/

namespace BinaryCircle.Fields

open BinaryTwo.Parameters (q k square size_input)
open BinaryKummer.Family (binary_embedding)

variable {G : Type*} [Field G] [Fintype G] [CharP G 2] {n : ℕ}

/-- Any three fields of the prescribed sizes can be equipped with
compatible embeddings, labels, the input map and the trace coordinates. -/
theorem of_card {F J K : Type} [Field F] [Field J] [Field K]
    [Fintype F] [Fintype J] [Fintype K] [CharP F 2] [CharP J 2] [CharP K 2]
    (hn : 4 ≤ n) (hG : Fintype.card G = 2^n)
    (hF : Fintype.card F = q (2*n)) (hJ : Fintype.card J = (q (2*n))^2)
    (hK : Fintype.card K = (q (2*n))^(2*n)) :
    Nonempty (Fields n G) := by
  classical
  let a := k (2*n)
  let d := 2*n
  have P := square (by omega : 2 ≤ n)
  have h₁ : Fintype.card F = 2^(2*a) := hF.trans P.q_power
  have h₂ : Fintype.card J = 2^(4*a) := by
    rw [hJ,P.q_power,← pow_mul,show 2*k (2*n)*2=4*a by unfold a; ring]
  have h₃ : Fintype.card K = 2^(2*a*d) := by
    rw [hK,P.q_power,← pow_mul]
  obtain ⟨e⟩ := binary_embedding (show 2*a ∣ 4*a from ⟨2,by ring⟩) h₁ h₂
  obtain ⟨ι⟩ := binary_embedding (show 4*a ∣ 2*a*d from ⟨n,by unfold d; ring⟩) h₂ h₃
  obtain ⟨f⟩ := P.input_embedding hK hG
  obtain ⟨b⟩ := (size_input hn).coordinates hK
  let _ : Algebra F J := e.toAlgebra
  let _ : Algebra J K := ι.toAlgebra
  let _ : Algebra F K := (ι.comp e).toAlgebra
  let _ : IsScalarTower F J K := IsScalarTower.of_algebraMap_eq' rfl
  exact ⟨{ base := F
           quadratic := J
           ambient := K
           enc := Fintype.equivFinOfCardEq hF
           labels := Fintype.equivFinOfCardEq hJ
           inject := f
           card := Nat.card_eq_fintype_card.trans hK
           basis := b }⟩

/-- The required field presentations exist for every binary input
field in the large-degree branch. No smoothness hypothesis is needed. -/
theorem exists_model (hn : 4 ≤ n) (hG : Fintype.card G = 2^n) :
    Nonempty (Fields n G) := by
  let a := k (2*n)
  let d := 2*n
  have P := square (by omega : 2 ≤ n)
  have ha : 0 < a := P.a_pos
  have hd : 0 < d := P.N_pos
  let F := GaloisField 2 (2*a)
  let J := GaloisField 2 (4*a)
  let K := GaloisField 2 (2*a*d)
  let _ : Fintype F := Fintype.ofFinite _
  let _ : Fintype J := Fintype.ofFinite _
  let _ : Fintype K := Fintype.ofFinite _
  have hF : Fintype.card F = q (2*n) := by
    rw [← Nat.card_eq_fintype_card,P.q_power]
    exact GaloisField.card 2 _ (by omega)
  have hJ : Fintype.card J = (q (2*n))^2 := by
    rw [← Nat.card_eq_fintype_card,P.q_power,← pow_mul,show 2*k (2*n)*2=4*a by unfold a; ring]
    exact GaloisField.card 2 _ (by omega)
  have hK : Fintype.card K = (q (2*n))^(2*n) := by
    rw [← Nat.card_eq_fintype_card,P.q_power,← pow_mul]
    exact GaloisField.card 2 (2*a*d) (Nat.mul_pos (by omega) hd).ne'
  exact of_card hn hG hF hJ hK

end BinaryCircle.Fields
