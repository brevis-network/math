import BinaryHecke.ExplicitCharacter
import BinaryHecke.SplitOrigin

/-!
# Comparing the explicit character with the upper entry of the cocycle

The point-counting argument works over prime powers when all integers
up to the point count are units. The tame relation kills the lower
entry at the chosen branch. Thus the upper entry vanishes on reflection
conjugates and has the required weight on translation conjugates.
Subtracting the explicit character leaves a multiple of the degree.
-/

namespace BinaryHecke.Explicit

open Dihedral DihedralGroup GaloisBound Cocycle

variable {R G Q J : Type*} [CommRing R] [Group G] [TopologicalSpace G]

section Split

variable [Group Q] [Fintype J] {p : ℕ} {π : G →* Q} {z o : G}
  {degree : G → ZMod p} {b : G → R}

/-- In a nonzero image, the first card J + 1 powers of a suitable
element all have distinct labels in the split fiber. -/
theorem split_zero (H : SplitOrigin π z o degree J)
    (hsmall : ∀ t : ℕ, 0 < t → t ≤ Fintype.card J → IsUnit (t:R))
    (h2 : IsUnit (2:R)) (hc : IsLocallyConstant b) (hb : AddOn π b)
    (ho : b o = 0) (hi : ∀ g, b (g*z*g⁻¹) = 0)
    (x : G) (hx : π x = 1) : b x = 0 := by
  let φ : π.ker →* Multiplicative R :=
    { toFun := fun g => Multiplicative.ofAdd (b g.val)
      map_one' := congrArg Multiplicative.ofAdd hb.one
      map_mul' := fun g t => congrArg Multiplicative.ofAdd (hb g t g.property t.property) }
  have hop : IsOpen (φ.ker : Set π.ker) := (hc.isOpen_fiber 0).preimage continuous_subtype_val
  obtain ⟨place,hplace⟩ := H.fiber φ.ker (by infer_instance) hop
    (show b o = 0 from ho) (fun g _ => (show b (g*z*g⁻¹) = 0 from hi g))
    (fun t ht => (show b t.val = 0 from hb.wild_zero hc h2 t.property ht))
  by_contra hn
  let y : π.ker := ⟨x,hx⟩
  let label : Fin (Fintype.card J+1) → J := fun r => place (y^r.val)
  have hsep (i j : Fin (Fintype.card J+1)) (hij : i < j) : label i ≠ label j := by
    intro he
    have hz := hplace (y^j.val) (y^i.val) he.symm
    change b (x^j.val * (x^i.val)⁻¹) = 0 at hz
    have hx' (k : ℕ) : π (x^k) = 1 := by rw [map_pow, hx, one_pow]
    have hlt : i.val < j.val := hij
    rw [hb _ _ (hx' _) (by rw [map_inv, hx', inv_one]), hb.inv (hx' _),
      hb.pow hx, hb.pow hx, ← sub_eq_add_neg, ← sub_mul, ← Nat.cast_sub hlt.le] at hz
    exact hn ((hsmall (j.val-i.val) (by omega) (by omega)).mul_left_cancel
      (hz.trans (mul_zero _).symm))
  have hinj : Function.Injective label := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact (hsep i j h hij).elim
    · exact h
    · exact (hsep j i h hij.symm).elim
  have hle := Fintype.card_le_of_injective label hinj
  rw [Fintype.card_fin] at hle
  exact Nat.not_succ_le_self _ hle

/-- Equal inertia values allow comparison over any coefficient ring
with enough small units. This only uses the global degree over R to
split off the character of the rational origin. -/
theorem through_degree (H : SplitOrigin π z o degree J)
    (hsmall : ∀ t : ℕ, 0 < t → t ≤ Fintype.card J → IsUnit (t:R))
    (h2 : IsUnit (2:R)) (hc : IsLocallyConstant b) (hb : AddOn π b)
    (hi : ∀ g, b (g⁻¹*z*g) = 0)
    (δ : G → R) (hδ : ∀ g t, δ (g*t) = δ g + δ t)
    (hcδ : IsLocallyConstant δ) (hz : δ z = 0) (ho : δ o = 1)
    (x : G) (hx : π x = 1) : b x = b o * δ x := by
  let c := fun g => b g - b o * δ g
  have hc' : IsLocallyConstant c := hc.comp₂ hcδ (fun u v => u - b o * v)
  have ha : AddOn π c := by
    intro g t hg ht
    simp only [c, hb g t hg ht, hδ]
    ring
  have h₀ : c o = 0 := by simp [c,ho]
  have hd : AddOn π δ := fun g t _ _ => hδ g t
  have hi' (g : G) : c (g*z*g⁻¹) = 0 := by
    have he := hi g⁻¹
    rw [inv_inv] at he
    dsimp only [c]
    rw [he, hδ, hδ, hz, add_zero, ← hδ, mul_inv_cancel, hd.one, mul_zero, sub_self]
  exact sub_eq_zero.mp (split_zero H hsmall h2 hc' ha h₀ hi' x hx)

end Split

section Action

variable {d : ℕ} [NeZero d] {π : G →* DihedralGroup d} {u : Rˣ} {hu : u^d = 1}
  {D : G → M R} {z f : G} {q : ℕ}

omit [TopologicalSpace G] in
theorem upper_rotation (hD : Deriv (inflate π u hu) D) (hz : π z = 1)
    {a : G} {i : ZMod d} (ha : π a = r i) :
    upper (inflate π u hu) D (a⁻¹*z*a) = weight (u^2) i * upper (inflate π u hu) D z := by
  have hg : (inflate π u hu a⁻¹).val = diag (character u i)⁻¹ := by
    rw [inflate, MonoidHom.comp_apply, map_inv, ha, inv_r, repr_val, value,
      ← zero_sub i, character_sub hu, character_zero, mul_one]
  have he := hD.upper_conj a⁻¹ z hg (Dihedral.trivial hu hz)
  rw [inv_inv, ← Units.val_pow_eq_pow_val, inv_pow, character, pow_right_comm] at he
  exact he

omit [TopologicalSpace G] in
private theorem lower_action {ρ : G →* (M R)ˣ} {v : Rˣ}
    (hf : (ρ f).val = diag v) (B : M R) :
    (act ρ f B) 1 0 = (v⁻¹).val^2 * B 1 0 := by
  rw [act_diag hf]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [diag]
  ring

/-- Nonresonance kills the lower-left inertia entry even over a
nonreduced coefficient ring. -/
theorem lower_zero (hD : Deriv (inflate π u hu) D)
    (hc : IsLocallyConstant (coc (inflate π u hu) D))
    (hz : π z = 1) (hf : π f = r 2)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (hq : (u^2).val = (q:R)) (h4 : IsUnit ((q:R)^4-1)) (h2 : IsUnit (2:R)) :
    (coc (inflate π u hu) D z) 1 0 = 0 := by
  let b := fun g => coc (inflate π u hu) D g 1 0
  have ha : AddOn π b := fun g t hg _ =>
    congrArg (fun B : M R => B 1 0) (hD.coc_add g t (Dihedral.trivial hu hg))
  have he := ha.tame (hc.comp (fun B => B 1 0)) h2 hz hwild
  dsimp only [b] at he
  rw [hD.coc_conj f z (Dihedral.trivial hu hz), lower_action (Dihedral.frob hu hf)] at he
  apply h4.mul_left_cancel
  rw [mul_zero, sub_mul, one_mul, sub_eq_zero]
  calc
    _ = (q:R)^2 * ((q:R)^2 * b z) := by dsimp [b]; ring
    _ = b z := by
      dsimp only [b]
      rw [← he, ← hq, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

omit [TopologicalSpace G] in
theorem upper_reflection (hD : Deriv (inflate π u hu) D) (hz : π z = 1)
    (hl : coc (inflate π u hu) D z 1 0 = 0)
    {a : G} {i : ZMod d} (ha : π a = sr i) :
    upper (inflate π u hu) D (a⁻¹*z*a) = 0 := by
  have he := hD.coc_conj a⁻¹ z (Dihedral.trivial hu hz)
  rw [inv_inv, act, ← map_inv, inv_inv] at he
  have hs : (inflate π u hu a).val = swap R * diag (character u i) := by
    rw [inflate, MonoidHom.comp_apply, ha, repr_val, value]
  have hs' : (inflate π u hu a⁻¹).val = swap R * diag (character u i) := by
    rw [inflate, MonoidHom.comp_apply, map_inv, ha, inv_sr, repr_val, value]
  rw [upper, he, hs, hs']
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [swap, diag, hl]

variable {p : ℕ} {V : Type*} [CommGroup V] [MulDistribMulAction G V]
  [Fintype J] {o : G} {degree : G → ZMod p}

/-- Comparison at arbitrary degree. Both sides subtract the same degree
times their value at the origin. The inertia entry and the explicit
factor appear with no choice of a unit multiple. -/
theorem comparison (S : Symbols π z (u^2) V) (H : SplitOrigin π z o degree J)
    (hD : Deriv (inflate π u hu) D)
    (hc : IsLocallyConstant (coc (inflate π u hu) D))
    (hf : π f = r 2) (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (hq : (u^2).val = (q:R)) (h4 : IsUnit ((q:R)^4-1)) (h2 : IsUnit (2:R))
    (hsmall : ∀ t : ℕ, 0 < t → t ≤ Fintype.card J → IsUnit (t:R))
    (δ : G → R) (hδ : ∀ g t, δ (g*t) = δ g + δ t)
    (hcδ : IsLocallyConstant δ) (hz : δ z = 0) (ho : δ o = 1)
    (x : G) (hx : π x = 1) :
    (1-(u^2).val)^2 * (upper (inflate π u hu) D x - δ x * upper (inflate π u hu) D o) =
      upper (inflate π u hu) D z * (S.χ x - δ x * S.χ o) := by
  let β := upper (inflate π u hu) D
  let b := fun g => (1-(u^2).val)^2 * β g - β z * S.χ g
  have ha : AddOn π β := fun g t hg _ => hD.upper_add g t (Dihedral.trivial hu hg)
  have hb : AddOn π b := by
    intro g t hg ht
    simp only [b, ha g t hg ht, S.additive g t hg ht]
    ring
  have hcb : IsLocallyConstant b :=
    (hc.comp (fun B => B 0 1)).comp₂ S.locally (fun u' v => (1-(u^2).val)^2 * u' - β z * v)
  have hl := lower_zero hD hc S.inertia hf hwild hq h4 h2
  have hi (a : G) : b (a⁻¹*z*a) = 0 := by
    dsimp only [b, β]
    cases he : π a with
    | r i =>
      rw [upper_rotation hD S.inertia he, S.rotation he]
      ring
    | sr i =>
      rw [upper_reflection hD S.inertia hl he, S.reflection he, mul_zero, mul_zero, sub_self]
  have he := through_degree H hsmall h2 hcb hb hi δ hδ hcδ hz ho x hx
  dsimp only [b, β] at he
  linear_combination he

end Action

end BinaryHecke.Explicit
