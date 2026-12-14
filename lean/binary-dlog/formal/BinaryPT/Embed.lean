import BinaryPT.EmbedBase
import BinaryPT.Roots
import BinaryPT.VectorPack
import BinaryCircle.BinaryInput

/-!
# Embeddings by binary trace splitting

The input polynomial is mapped coefficientwise into the ambient
field. Finding its first root is independent of the element being
embedded. Each query then needs only the coefficients of that element
and the Horner evaluator.
-/

namespace BinaryPT.PField

open BinaryCircle
open BinaryHecke.BinaryRoots (Coordinates)

variable {I : Type} {X : I → Tree}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {G : I → Type} [∀ i, Field (G i)]
  {n m : I → ℕ}

/-- A selector for the first root of the binary polynomial in the larger field. -/
theorem inputFirst [∀ i, DecidableEq (K i)] (hK : PField X K)
    (D : ∀ i, InputEmbedding.Input (n i) (G i))
    (b : ∀ i, Coordinates (K i) (m i)) (hmod : P X (fun i => (D i).modulus))
    (hb : P X (fun i => (b i).pairs)) :
    P X (fun i => (D i).first (b i)) := by
  have hc : P X (fun i => ((D i).modulus.map InputEmbedding.bit : List (K i))) := by
    apply hmod.map
    intro J Y σ hs c _ hc
    exact hK.inputBit hs hc
  exact (hK.roots (b := b) hb hc).head?.getD hK.zero

variable [∀ i, CharP (K i) 2] [∀ i, Pack (G i)] [∀ i, CharP (G i) 2]

/-- The embedding at a specified root only reads the coefficient list. -/
theorem inputAtRoot (hK : PField X K) (D : ∀ i, InputEmbedding.Input (n i) (G i))
    {z : ∀ i, K i} (hroot : ∀ i, InputEmbedding.value (z i) (D i).modulus = 0)
    (hz : P X z) (hcoeff : PF X (fun i => (D i).coeffs)) :
    PF X (fun i => ⇑((D i).atRoot (z i) (hroot i))) := by
  intro J Y σ hs a ha
  exact (hK.pull hs).inputValue (hz.pull hs) (hcoeff hs ha)

variable [∀ i, DecidableEq (K i)]

theorem inputInject (hK : PField X K) (D : ∀ i, InputEmbedding.Input (n i) (G i))
    (b : ∀ i, Coordinates (K i) (m i))
    (hm : ∀ i, n i ∣ m i) (hg : ∀ i, Nat.card (G i) = 2 ^ n i)
    (hk : ∀ i, Nat.card (K i) = 2 ^ m i) (hmod : P X (fun i => (D i).modulus))
    (hcoeff : PF X (fun i => (D i).coeffs))
    (hb : P X (fun i => (b i).pairs)) :
    PF X (fun i => ⇑((D i).inject (b i) (hm i) (hg i) (hk i))) :=
  hK.inputAtRoot D (fun i => (D i).first_spec (b i) (hm i) (hg i) (hk i))
    (hK.inputFirst D b hmod hb) hcoeff

/-- Covers both the original binary quotient and the quadratic model. -/
theorem presentInject (hK : PField X K) (M : ∀ i, BinaryInput.Modulus (n i))
    (b : ∀ i, Coordinates (K i) (m i))
    (hm : ∀ i, n i ∣ m i) (hk : ∀ i, Nat.card (K i) = 2 ^ m i)
    (hmod : P X (fun i => (M i).cs))
    (hb : P X (fun i => (b i).pairs)) :
    PF X (fun i => ⇑((SmallField.present (M i)).inject (b i) (hm i)
      (BinaryInput.card (M i)) (hk i))) := by
  refine hK.inputInject (fun i => SmallField.present (M i)) b hm (fun i => BinaryInput.card (M i)) hk
    hmod ?_ hb
  intro J Y σ _ a ha
  exact ha.vectorCoeffs

end BinaryPT.PField
