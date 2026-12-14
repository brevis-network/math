import BinaryKummer.Composite
import BinaryKummer.Projection

/-!
# Reading the Kummer presentation

Both the rows and their acceptance predicate are functions of the public
parameters. Any Smith basis of the quotient gives an accepted pair.  The
radial formula extends the coordinates to all linear factors.  The proof
works with the projected generation condition alone.
-/

namespace BinaryKummer

open Presentation

variable {F K U L : Type*} [Field F] [Field K] [CommGroup U] [Field L]
  [Fintype F] [Fintype K] [Fintype U] [DecidableEq F]
  {q d m : ℕ} {g c : Fˣ} {A : Circle F K U q}

namespace Global.Data

variable (D : Data m q d g c) [DecidableEq U]

/-- Public verification equations for two output vectors of the Smith computation. -/
def Valid (A : Circle F K U q) (x w : U → ZMod m) : Prop :=
  (∀ r, D.rows A r ⬝ᵥ x = 0) ∧ w ⬝ᵥ x = 1

omit [Fintype K] in
/-- An arbitrary identification of the presented module with Z/m yields
a pair accepted by the same verification equations. -/
theorem valid_of_basis (E : ((U → ZMod m) ⧸ relations (D.rows A)) ≃ₗ[ZMod m] ZMod m)
    (w : U → ZMod m) (hw : E (Submodule.Quotient.mk w) = 1) :
    D.Valid A (fun i => E (Submodule.Quotient.mk (Pi.single i 1))) w :=
  coordinates_of_equiv (D.rows A) E w hw

variable [CharP K 2] [DecidableEq K]

/-- The lookup takes the value at zero separately. At every other point
it only requires the radial factor and the norm-one factor. -/
def extend (_hA : Polar A) (x : U → ZMod m) (z : K) : ZMod m :=
  ∑ p : Fˣ × U, if A.e p.1.val * A.u p.2 = z then D.χ p.1.val * x p.2 else 0

variable {f : K →+* L} {θ : L} {log : L → ZMod m}

omit [DecidableEq U] in
theorem extend_eq (hA : Polar A) (hd : LogData A c D.χ D.ε f θ log)
    (hzero : log θ = 0) {x : U → ZMod m} {b : ZMod m}
    (he : ∀ i, b * x i = log (θ + f (A.u i))) (z : K) :
    b * D.extend hA x z = log (θ + f z) := by
  by_cases hz : z = 0
  · have hn (p : Fˣ × U) := mul_ne_zero (Polar.unit_nz A p.1) (Polar.unz A p.2)
    simp only [extend, hz, if_neg (hn _), Finset.sum_const_zero, mul_zero, map_zero,
      add_zero, hzero]
  let p := hA.param.symm (Units.mk0 z hz)
  have hp : A.e p.1.val * A.u p.2 = z :=
    congrArg Units.val (hA.param.apply_symm_apply (Units.mk0 z hz))
  rw [extend, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · rw [if_pos hp, mul_left_comm, he, ← hd.scale, hp]
  intro u _ hu
  exact if_neg (fun h => hu (hA.radial_injective (h.trans hp.symm)))

omit [DecidableEq U] in
theorem restrict_primitive (hA : Polar A) (hd : LogData A c D.χ D.ε f θ log)
    (hzero : log θ = 0) (hp : Primitive (fun z => log (θ + f z))) :
    Primitive (fun i => log (θ + f (A.u i))) := by
  intro r hr
  apply hp
  intro z
  by_cases hz : z = 0
  · simp [hz, hzero]
  obtain ⟨⟨t,i⟩,hi⟩ := hA.param.surjective (Units.mk0 z hz)
  have he : A.e t.val * A.u i = z := congrArg Units.val hi
  dsimp only at hr ⊢
  rw [← he, hd.scale, mul_assoc, hr, mul_zero]

end Global.Data

/-- A word evaluated at the projected linear factors of the circle. -/
def word (A : Circle F K U q) (d : ℕ) (f : K →+* L) (θ : L) (w : U → ZMod m) : L :=
  ∏ i, ((θ + f (A.u i)) ^ ((q^(2*d)-1)/m)) ^ (w i).val

variable {f : K →+* L} {θ : L}

omit [Fintype F] [Fintype K] [DecidableEq F] in
theorem word_eq [NeZero m] (W : Projection L (q^(2*d)-1) m)
    (ho : ∀ z, θ + f z ≠ 0) (w : U → ZMod m) :
    word A d f θ w = W.γ ^ (w ⬝ᵥ (fun i => W.log (θ + f (A.u i)))).val := by
  simp_rw [word, ← W.value _ (ho _), ← pow_mul, Finset.prod_pow_eq_pow_sum]
  apply pow_eq_pow_of_modEq _ W.pow
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp [Nat.cast_sum, dotProduct, mul_comm]

omit [Fintype K] in
theorem projected_primitive [NeZero m] (W : Projection L (q^(2*d)-1) m)
    (ho : ∀ z, θ + f z ≠ 0)
    (hG : Generate (fun z => θ + f z) (q^(2*d)-1) m) :
    Primitive (fun z => W.log (θ + f z)) := by
  intro r hr
  apply hG
  intro z
  dsimp only at hr ⊢
  have hv : m ∣ (W.log (θ + f z)).val*r := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, hr])
  rw [pow_mul, ← W.value _ (ho _), ← pow_mul]
  obtain ⟨t, ht⟩ := hv
  rw [ht, pow_mul, W.pow, one_pow]

namespace Global.Data

variable [DecidableEq U] [DecidableEq K] [Fintype L]
  [CharP F 2] [CharP K 2] [CharP L 2]
  (D : Data m q d g c)

/-- Public matrix and readout correctness on the retained part. The
assumption on the linear factors is the only generation input. -/
theorem readout (H : Retained m q d) (hA : Polar A) (hc : c^2 = g)
    (hL : Fintype.card L = q^(2*d))
    (hθq : θ^q = (f (A.e c.val))^2 * θ) (hθ : θ ≠ 0)
    (hG : Generate (fun z => θ + f z) (q^(2*d)-1) m) :
    Nonempty (((U → ZMod m) ⧸ relations (D.rows A)) ≃ₗ[ZMod m] ZMod m) ∧
    (∃ x w, D.Valid A x w) ∧
    ∀ x w, D.Valid A x w →
      orderOf (word A d f θ w) = m ∧
      ∀ z, word A d f θ w ^ (D.extend hA x z).val = (θ + f z) ^ ((q^(2*d)-1)/m) := by
  have : NeZero m := ⟨H.pos.ne'⟩
  obtain ⟨W⟩ := Projection.exists_of_card (congrArg (· - 1) hL) H.dvd
  obtain ⟨hd,hz⟩ := D.log_data H hA hc hθq hθ W.add
  have hp := D.restrict_primitive hA hd hz (projected_primitive W hd.out hG)
  have ht := D.true_rows H hA hc hd
  have hr := D.local_rank A H hc hp ht
  refine ⟨⟨quotientEquiv hp ht hr⟩, ?_, ?_⟩
  · obtain ⟨w,hw⟩ := (primitive_iff_surjective _).mp hp 1
    exact ⟨_,w,ht,hw⟩
  intro x w hv
  obtain ⟨hu, he⟩ := coordinates hp ht hr hv.1 hv.2
  rw [word_eq W hd.out w]
  constructor
  · have hb : (w ⬝ᵥ (fun i => W.log (θ + f (A.u i)))).val.Coprime m := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact hu
    exact IsPrimitiveRoot.iff_orderOf.mp ((IsPrimitiveRoot.iff_orderOf.mpr W.order).pow_of_coprime _ hb)
  · intro z
    rw [← pow_mul, ← W.value _ (hd.out z)]
    apply pow_eq_pow_of_modEq _ W.pow
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    exact D.extend_eq hA hd hz he z

end Global.Data

end BinaryKummer
