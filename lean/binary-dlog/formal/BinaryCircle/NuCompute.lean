import BinaryCircle.NuDescent
import BinaryCircle.Representatives
import BinaryHermite.SquareLift

/-!
# Evaluating the circle character by a coset search

The executable operations use a list of rational image points, the
distinguished point, and the Frobenius action on the quadratic group.
The auxiliary homomorphism on geometric points occurs only in proofs.
-/

namespace BinaryHermite.Square

variable {n a q d : ℕ} (P : Square n a q d)

/-- The reduced parameter can be formed before taking a Newton lift. -/
def residueUnit (P : Square n a q d) : (ZMod (remaining n q))ˣ where
  val := 2^a
  inv := (2^a)^(d-1)
  val_inv := by rw [← pow_succ', Nat.sub_add_cancel P.N_pos, P.sqrt_period]
  inv_val := by rw [← pow_succ, Nat.sub_add_cancel P.N_pos, P.sqrt_period]

theorem residueUnit_val : P.residueUnit.val = 2^a := rfl

theorem residueUnit_square : P.residueUnit.val ^ 2 = (q:ZMod (remaining n q)) := by
  rw [P.residueUnit_val, ← pow_mul, Nat.mul_comm a 2, ← Nat.cast_two (R:=ZMod (remaining n q)),
    ← Nat.cast_pow, ← P.q_power]

theorem residueUnit_period : P.residueUnit ^ d = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, P.residueUnit_val, P.sqrt_period]

theorem residueUnit_lift :
    Units.map (reduce (remaining n q)).toMonoidHom P.lift.u = P.residueUnit :=
  Units.ext P.lift_reduce

end BinaryHermite.Square

namespace BinaryCircle.NuCompute

variable {H T Γ E E₁ X I R F : Type*} [AddCommGroup H] [DecidableEq H]
  [AddCommGroup T] [AddCommGroup Γ] [AddCommGroup E] [AddCommGroup E₁]
  [CommRing R] [Field F] {q d : ℕ}

/-- Enumerate the d cosets of the rational image in increasing order. -/
def classIndex (d : ℕ) (zs : List H) (A V : H) : ℕ :=
  ((List.range d).find? fun i => decide (V - i • A ∈ zs)).getD 0

/-- Apply the coset test to the sum of a point and its ordinary
Frobenius conjugate. In twist coordinates the latter is minus sigma. -/
def character (d : ℕ) (zs : List H) (A V : H) (u : Rˣ) : Rˣ :=
  (u⁻¹) ^ classIndex d zs A V

/-- Construct the coefficient data directly from finite point operations. -/
def assemble (d : ℕ) (g : Geometry T Γ) (emb : Γ → H) (zs : List H)
    (A : Γ) (u : Rˣ) (b : Bool → T) (label : Bool → Γ → X)
    (pair : T → I → Γ × Γ) (mult : Bool → T → I → I → X → ℕ) :
    Data T Γ X I R where
  toGeometry := g
  A := A
  b := b
  χ z := character d zs (emb A) (emb (z - g.σ z)) u
  label := label
  pair := pair
  mult := mult

theorem classIndex_lt (hd : 0 < d) (zs : List H) (A V : H) : classIndex d zs A V < d := by
  unfold classIndex
  cases he : (List.range d).find? fun i => decide (V - i • A ∈ zs) with
  | none => exact hd
  | some i => exact List.mem_range.mp (List.mem_of_find?_eq_some he)

/-- The search returns the canonical representative whenever membership
in the enumerated classes tests equality to the given residue. -/
theorem classIndex_spec [NeZero d] {zs : List H} {A V : H} (r : ZMod d)
    (htest : ∀ i : ℕ, V-i • A ∈ zs ↔ r = (i:ZMod d)) :
    classIndex d zs A V = r.val := by
  let test : ℕ → Bool := fun i => decide (V - i • A ∈ zs)
  have ht (i : ℕ) : test i = true ↔ r = (i:ZMod d) := by
    rw [show test i = decide (V-i • A ∈ zs) by rfl, decide_eq_true_eq, htest]
  change ((List.range d).find? test).getD 0 = _
  cases he : (List.range d).find? test with
  | none =>
    let j := (r).val
    have hj : j ∈ List.range d := List.mem_range.mpr (ZMod.val_lt _)
    exact (List.find?_eq_none.mp he j hj ((ht j).mpr (ZMod.natCast_zmod_val _).symm)).elim
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some he)
    rw [(ht i).mp (List.find?_some he), ZMod.val_natCast, Nat.mod_eq_of_lt hi]
    rfl

open Nu BinaryHecke.Elliptic

variable [DecidableEq E₁] {D : BinaryHecke.Elliptic.Data q d E F} (U : BinaryHecke.Elliptic.Quotient D E₁)
    (hs : Function.Surjective U.φ) {zs : List E₁}

omit [DecidableEq E₁] in
/-- A list covering the ordinary rational subgroup gives the image
list without computing any quotient group. -/
theorem image_spec (xs : List (G D.π)) (cover : ∀ z, z ∈ xs) (V : E₁) :
    V ∈ xs.map (fun x => U.φ x.val) ↔ V ∈ K₀ U := by
  rw [List.mem_map]
  constructor
  · rintro ⟨z, _, rfl⟩
    exact ⟨z.val, z.property, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z,hz⟩, cover _, rfl⟩

variable [NeZero d] (hz : ∀ V : E₁, V ∈ zs ↔ V ∈ K₀ U)

include hz in
theorem classIndex_eq (V : G U.π') :
    classIndex d zs U.A V.val = (iota U hs V).val := by
  apply classIndex_spec
  intro i
  rw [hz, iota_coset]

include hz in
theorem character_eq (u : Rˣ) (V : Gamma U.π') :
    character d zs U.A ((V - sigma U.π' V).val) u = χ U hs u V := by
  have hnorm : (V - sigma U.π' V).val = (norm U.π' V).val := by
    rw [AddSubgroup.coe_sub, sigma_val, sub_neg_eq_add, norm_val]
  rw [hnorm, character, classIndex_eq U hs hz]
  rfl

include hz in
theorem assemble_eq (u : Rˣ) (b : Bool → Nu.T U.π')
    (label : Bool → Gamma U.π' → X) (pair : Nu.T U.π' → I → Gamma U.π' × Gamma U.π')
    (mult : Bool → Nu.T U.π' → I → I → X → ℕ) :
    assemble d (geometry U.π') Subtype.val zs (mark U) u b label pair mult =
      circleData U hs u b label pair mult := by
  have hχ : (fun z : Gamma U.π' =>
      character d zs (mark U).val (z - (geometry U.π').σ z).val u) = χ U hs u :=
    funext (character_eq U hs hz u)
  rw [assemble, circleData, hχ]

section FiniteCoordinates

omit [DecidableEq E₁] in
/-- The rational image points can themselves be stored inside the
quadratic group. -/
def imagePoint (z : G D.π) : Gamma U.π' :=
  inclG U.π' ⟨U.φ z.val, (mem_G _ _).mpr (by rw [U.comm, rat])⟩

omit [NeZero d] [DecidableEq E₁] [DecidableEq H] in
theorem finite_image (f : Gamma U.π' →+ H) (hf : Function.Injective f)
    (xs : List (G D.π)) (cover : ∀ z, z ∈ xs) (V : Gamma U.π') :
    f V ∈ xs.map (fun x => f (imagePoint U x)) ↔ V.val ∈ K₀ U := by
  rw [List.mem_map]
  constructor
  · rintro ⟨w, _, hw⟩
    rw [← hf hw]
    exact ⟨w.val, w.property, rfl⟩
  · rintro ⟨w, hw, he⟩
    refine ⟨⟨w, hw⟩, cover _, congrArg f ?_⟩
    exact Subtype.ext he

variable (f : Gamma U.π' →+ H) {ys : List H}
    (hy : ∀ V : Gamma U.π', f V ∈ ys ↔ V.val ∈ K₀ U)

include hy in
omit [DecidableEq E₁] in
theorem j_eq (V : Gamma U.π') :
    classIndex d ys (f (mark U)) (f (V - sigma U.π' V)) = (Nu.j U hs V).val := by
  apply classIndex_spec
  intro i
  rw [← map_nsmul, ← map_sub, hy, j_spec, iota_coset, AddSubgroup.coe_sub,
    AddSubgroup.coe_sub, sigma_val, sub_neg_eq_add, norm_val]
  rfl

include hy in
omit [DecidableEq E₁] in
theorem assemble_finite (u : Rˣ) (b : Bool → Nu.T U.π')
    (label : Bool → Gamma U.π' → X) (pair : Nu.T U.π' → I → Gamma U.π' × Gamma U.π')
    (mult : Bool → Nu.T U.π' → I → I → X → ℕ) :
    assemble d (geometry U.π') f ys (mark U) u b label pair mult =
      circleData U hs u b label pair mult := by
  have hχ : (fun z : Gamma U.π' =>
      character d ys (f (mark U)) (f (z - (geometry U.π').σ z)) u) = χ U hs u := by
    funext z
    change (u⁻¹) ^ classIndex d ys (f (mark U)) (f (z - sigma U.π' z)) = _
    rw [j_eq U hs f hy]
    rfl
  rw [assemble, circleData, hχ]

include hs hy in
omit [DecidableEq E₁] in
/-- The computed coefficients have the desired identities over the
retained modulus once the labels and the divisor sums are correct. -/
theorem valid {n a : ℕ} (P : BinaryHermite.Square n a q d)
    (b : Bool → Nu.T U.π') (label : Bool → Gamma U.π' → X)
    (pair : Nu.T U.π' → I → Gamma U.π' × Gamma U.π')
    (mult : Bool → Nu.T U.π' → I → I → X → ℕ)
    (hl : ∀ i t w, label i t = label i w ↔ w=t ∨ w=inclT U.π' (b i)+mark U-t)
    (hp : ∀ a i, (pair a i).1+(pair a i).2=inclT U.π' a) :
    (assemble d (geometry U.π') f ys (mark U) P.residueUnit b label pair mult).Valid
      q P.residueUnit := by
  rw [assemble_finite U hs f hy]
  exact Nu.valid U hs _ b label pair mult P.residueUnit_period P.residueUnit_square hl hp

end FiniteCoordinates
end BinaryCircle.NuCompute
