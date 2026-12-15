import DLog.Polyspace.MomentTransform

/-!
# A bit bound on the pending modular matrices of one face calculation

The traversal has a measured expression-tree height. Allow two whole
operand matrices per level and a result matrix. Their entries have
a fixed-width encoding. Row and column labels are recoverable because
Stored tables have a canonical materialization. This is a local storage
bound for mathematical data, without a model of runtime allocation.
-/

namespace MomentWorkspace

open ModularIntegral Finset DLog.IntegralError DLog.MomentTable
open FaceMoments (vertexColumn)

abbrev Table (m K : ℕ) := Stored (Fin m) (ModularIntegral.Mod K)
abbrev Code (h m K : ℕ) := Fin h → Fin m → Fin m → ZMod (2^K) × ZMod (2^K)

def encode {h m K : ℕ} (x : Fin h → Table m K) : Code h m K :=
  fun i a b => ((x i).read a b |>.re, (x i).read a b |>.im)

theorem encode_injective (h m K : ℕ) : Function.Injective (@encode h m K) := by
  intro x y hxy
  funext i
  apply readEquiv.injective
  apply Matrix.ext
  intro a b
  have ht := congrFun (congrFun (congrFun hxy i) a) b
  exact QuadraticAlgebra.ext (congrArg Prod.fst ht) (congrArg Prod.snd ht)

theorem code_card (h m K : ℕ) : Fintype.card (Code h m K) = 2^(h*m^2*(2*K)) := by
  simp only [Code, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card,
    ← pow_add, ← pow_mul]
  congr 1
  ring

/-- The same h and K are used by the executable readRows call. -/
def traversal (p : Leaf) :=
  let d := Fintype.card (Fin p.dim)
  let w := transitions (p.degree+d) p.A p.u p.c univ
  let v := vertexColumn (p.degree+d) p.A p.u p.c
  tableRun (modulusBits p) (scan w v univ).val w v univ

def slots (p : Leaf) := 2*(traversal p).stack+1

def width (p : Leaf) := p.degree + Fintype.card (Fin p.dim) + 1

def payload (p : Leaf) := slots p * (width p)^2 * (2*modulusBits p)

theorem shape (p : Leaf) :
    let t := traversal p
    (t.val.rows.map fun r => r.2.length).sum = (width p)^2 ∧
      t.stack ≤ 5*p.dim+2 ∧ t.work+1 ≤ 2^(5*p.dim+2) := by
  intro t
  refine ⟨?_, ?_⟩
  · simpa only [width, Fintype.card_fin] using t.val.entries
  · let d := Fintype.card (Fin p.dim)
    let w := transitions (p.degree+d) p.A p.u p.c univ
    let v := vertexColumn (p.degree+d) p.A p.u p.c
    have h := tableRun_cost (modulusBits p) (scan w v univ).val w v univ
    rw [show (univ : Finset (Fin p.dim)).card = p.dim by simp] at h
    exact ⟨h.2, h.1⟩

theorem modulus_le (p : Leaf) {L : ℕ} (hin : ∀ i, FaceHeight.Within L (input p.A p.u p.c i)) :
    modulusBits p ≤ 4104 * (p.dim+p.degree+L+1)^9 := by
  let B := p.dim+p.degree+L+1
  have hB : 1 ≤ B := by dsimp [B]; omega
  have h₁ : p.dim*p.dim+p.dim+1+2*(L+1)+2 ≤ 8*B^2 := by
    have hm : p.dim ≤ B := by dsimp [B]; omega
    have hl : L+1 ≤ B := by dsimp [B]; omega
    nlinarith
  refine (precision p hin).trans ?_
  have h₂ : (p.dim*p.dim+p.dim+1+2*(L+1)+2)*p.degree ≤ 8*B^9 := calc
    _ ≤ 8*B^2*B := Nat.mul_le_mul h₁ (by dsimp [B]; omega)
    _ = 8*B^3 := by ring
    _ ≤ 8*B^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (by decide))
  change 4096*B^9 + _ ≤ 4104*B^9
  omega

theorem payload_le (p : Leaf) {L : ℕ} (hin : ∀ i, FaceHeight.Within L (input p.A p.u p.c i)) :
    payload p ≤ 82080 * (p.dim+p.degree+L+1)^12 := by
  let B := p.dim+p.degree+L+1
  have hs : slots p ≤ 10*B := by
    have ht := (shape p).2.1
    unfold slots
    dsimp only [B]
    omega
  have hw : width p ≤ B := by
    rw [width, Fintype.card_fin]
    dsimp only [B]
    omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul hs (Nat.pow_le_pow_left hw 2))
    (Nat.mul_le_mul_left 2 (modulus_le p hin))).trans_eq ?_
  change 10*B*B^2*(2*(4104*B^9)) = 82080*B^12
  ring

/-- The codomain has exactly 2^payload elements. This bounds the number
of bits needed for every tuple of pending matrices, including the root. -/
theorem pack (p : Leaf) :
    ∃ f : (Fin (slots p) → Table (width p) (modulusBits p)) → Fin (2^payload p),
      Function.Injective f := by
  let e := Fintype.equivFinOfCardEq (code_card (slots p) (width p) (modulusBits p))
  exact ⟨fun x => e (encode x), e.injective.comp (encode_injective _ _ _)⟩

open DLog
open DLog.ContinuousCost (digits limit)

/-- An actual adaptive task uses a cube with two coordinates per digit.
Only a bound on the unscaled rational coefficients is still needed. -/
theorem adapted_payload {n r d : ℕ} (hn : 2 ≤ n) (hr : r ≤ limit n) (hd : d = digits n)
    (T : PrefixBlocks.Task d) (hT : T.Valid) (hb : T.b = ContinuousCost.bits n r)
    (hl : ∀ i, 0 < FiniteTransform.sideLengths T i) (i : FiniteTransform.Points T hl) :
    let p := MomentTransform.adapted T hl i
    ∀ L, (∀ j, FaceHeight.Within L (input p.A p.u p.c j)) →
      payload p ≤ 82080 * (2^27*n+L)^12 := by
  intro p L hin
  have hs := (Resources.leaf_shape hn hr hd T hb hl i).2
  have hd' : p.dim = (FiniteTransform.leaf T hl i).dim := rfl
  have he : p.degree ≤ (FiniteTransform.leaf T hl i).degree :=
    MomentTransform.size hT hl i
  exact (payload_le p hin).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

#print axioms encode_injective
#print axioms code_card
#print axioms shape
#print axioms payload_le
#print axioms pack
#print axioms adapted_payload

end MomentWorkspace
