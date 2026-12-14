import BinaryHermite.OddUpper
import BinaryHermite.OddSums

/-!
# Incidence matrices and two-step modifications

A reverse row sums over all twists of an odd column with the
corresponding reciprocal automorphism weights. The forward row is a
negative sum over upper directions. The minus sign is canceled by the
degree sign in the odd pairing. Commutativity only requires a
permutation of two successive choices of direction preserving the
final twist orbit. We also allow omitted even rows, represented by
empty tags, provided this permutation still preserves the final tag.
-/

namespace BinaryHermite.OddHecke

open Matrix

variable {R E F T Y O W : Type*} [CommRing R] {q L : ℕ} [DecidableEq E]

/-- The input of an odd row is an orbit of actual odd classes. -/
def reverseMatrix (targets : F → Finset Y) (c : Y → R)
    (lower : T → Y → Fin (q+1) → Option E) (a : T) : Matrix F E R :=
  Matrix.of fun g e => ∑ y ∈ targets g, c y *
    ∑ i, if lower a y i = some e then 1 else 0

variable [Fintype E]

/-- Each direction contributes, including repeated target classes. -/
theorem reverse_apply (targets : F → Finset Y) (c : Y → R)
    (lower : T → Y → Fin (q+1) → Option E) (a : T) (g : F) (v : E → R) :
    (reverseMatrix targets c lower a *ᵥ v) g =
      ∑ y ∈ targets g, c y * ∑ j, (lower a y j).elim 0 v := by
  simp only [mulVec,dotProduct,reverseMatrix,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [mul_assoc,Finset.sum_mul,← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro i
  cases lower a y i with
  | none => simp
  | some e => simp

/-- The odd-to-odd endpoint after lowering at a and raising at b. -/
def endpoint (tag : O → Option F) (source : E → W) (upper : T → W → Fin (q+1) → O)
    (lower : T → Y → Fin (q+1) → Option E) (a b : T) (y : Y)
    (i : Fin (q+1) × Fin (q+1)) : Option F :=
  (lower a y i.1).bind fun e => tag (upper b (source e) i.2)

/-- The endpoint is an orbit label, so the two actual bundles may differ
by a degree-zero twist. -/
def Switch (tag : O → Option F) (source : E → W) (upper : T → W → Fin (q+1) → O)
    (lower : T → Y → Fin (q+1) → Option E) : Prop :=
  ∀ a b y, ∃ π : Equiv.Perm (Fin (q+1) × Fin (q+1)),
    ∀ i, endpoint tag source upper lower a b y i =
      endpoint tag source upper lower b a y (π i)

variable [DecidableEq F]

omit [Fintype E] [DecidableEq E] in
private theorem single_step (L : ℕ) (tag : O → Option F) (source : E → W)
    (upper : T → W → Fin (q+1) → O) (lower : T → Y → Fin (q+1) → Option E)
    (a b : T) (y : Y) (g : F) (i : Fin (q+1)) :
    (lower a y i).elim 0 (fun e => upperMatrix L tag source upper b e g) =
      -(∑ j, if endpoint tag source upper lower a b y (i,j) = some g
        then (1:ZMod (L^2)) else 0) := by
  cases he : lower a y i with
  | none => simp [endpoint,he]
  | some e => simp [upperMatrix,endpoint,he]

omit [Fintype E] [DecidableEq E] in
private theorem two_steps (L : ℕ) {tag : O → Option F} {source : E → W}
    {upper : T → W → Fin (q+1) → O} {lower : T → Y → Fin (q+1) → Option E}
    (hs : Switch tag source upper lower) (a b : T) (y : Y) (g : F) :
    ∑ i, (lower a y i).elim 0 (fun e => upperMatrix L tag source upper b e g) =
    ∑ i, (lower b y i).elim 0 (fun e => upperMatrix L tag source upper a e g) := by
  obtain ⟨π,hπ⟩ := hs a b y
  simp only [single_step,Finset.sum_neg_distrib]
  congr 1
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  apply Fintype.sum_equiv π
  intro i
  simp only [Prod.mk.eta,hπ]

/-- Two opposite rectangular matrices commute in the required mixed
sense. No loop over all isomorphism classes is needed. -/
theorem Switch.commute {tag : O → Option F} {source : E → W}
    {upper : T → W → Fin (q+1) → O} {lower : T → Y → Fin (q+1) → Option E}
    (hs : Switch tag source upper lower) (targets : F → Finset Y)
    (c : Y → ZMod (L^2)) (a b : T) :
    reverseMatrix targets c lower a * upperMatrix L tag source upper b =
      reverseMatrix targets c lower b * upperMatrix L tag source upper a := by
  ext g j
  change (reverseMatrix targets c lower a *ᵥ (fun e => upperMatrix L tag source upper b e j)) g =
    (reverseMatrix targets c lower b *ᵥ (fun e => upperMatrix L tag source upper a e j)) g
  rw [reverse_apply,reverse_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [two_steps L hs a b y j]

end BinaryHermite.OddHecke
