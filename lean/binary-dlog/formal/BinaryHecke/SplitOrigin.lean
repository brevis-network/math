import BinaryHecke.GaloisParameters

/-!
# Unramified characters from covers with a split origin

This is the point-counting alternative to the unramified Artin map.
The external geometric assertion is `SplitOrigin.fiber`. For an open
normal subgroup containing all inertia and the origin Frobenius, the
corresponding everywhere étale cover is connected and has a split
rational origin. Riemann--Hurwitz and isogeny invariance of point counts
then identify the size of its rational point set with the size of J.
Label each deck translate of a chosen point over the origin by an element
of J. Distinct cosets must receive distinct labels.

Below, a nonzero residual character would give p such points, whereas
the chosen primes exceed the Hasse upper bound. No model of the
profinite completion of the Picard group is used.
-/

namespace BinaryHecke.GaloisBound

open Cocycle

variable {p : ℕ} {G Q J : Type*} [Group G] [TopologicalSpace G] [Group Q]

/-- The degree is taken over the quadratic constants, hence is one
at the Frobenius o there. For the geometric application z is a lift
of a topological generator of the full prime-to-two tame quotient.
Together with wild inertia, its conjugates test all removed points.
The conclusion about labels expresses the injection of the split
fiber into a set of the same size as the base curve's point set. -/
structure SplitOrigin (π : G →* Q) (z o : G) (degree : G → ZMod p)
    (J : Type*) : Prop where
  inertia : π z = 1
  origin : π o = 1
  degree_inertia : degree z = 0
  degree_origin : degree o = 1
  degree_add : ∀ g t, degree (g*t) = degree g + degree t
  degree_continuous : IsLocallyConstant degree
  fiber : ∀ H : Subgroup π.ker, H.Normal → IsOpen (H : Set π.ker) →
    (⟨o,origin⟩ : π.ker) ∈ H →
    (∀ g (hg : π (g*z*g⁻¹) = 1), (⟨g*z*g⁻¹,hg⟩ : π.ker) ∈ H) →
    (∀ t : π.ker, ProTwo t.val → t ∈ H) →
    ∃ place : π.ker → J, ∀ x y, place x = place y → x*y⁻¹ ∈ H

namespace SplitOrigin

variable {π : G →* Q} {z o : G} {degree b : G → ZMod p}

theorem degree_conj (H : SplitOrigin π z o degree J) (g t : G) :
    degree (g*t*g⁻¹) = degree t := by
  have hd : AddOn π degree := fun a c _ _ => H.degree_add a c
  rw [H.degree_add, H.degree_add, add_right_comm, ← H.degree_add,
    mul_inv_cancel, hd.one, zero_add]

variable [Fact p.Prime] [Fintype J]

/-- A nonzero value generates p distinct labels above the origin. -/
theorem vanishes (H : SplitOrigin π z o degree J)
    (hsmall : Fintype.card J < p) (h2 : (2 : ZMod p) ≠ 0)
    (hc : IsLocallyConstant b) (hb : AddOn π b)
    (ho : b o = 0) (hi : ∀ g, b (g*z*g⁻¹) = 0)
    (x : G) (hx : π x = 1) : b x = 0 := by
  let φ : π.ker →* Multiplicative (ZMod p) :=
    { toFun := fun g => Multiplicative.ofAdd (b g.val)
      map_one' := congrArg Multiplicative.ofAdd hb.one
      map_mul' := fun g t => congrArg Multiplicative.ofAdd (hb g t g.property t.property) }
  have hop : IsOpen (φ.ker : Set π.ker) := (hc.isOpen_fiber 0).preimage continuous_subtype_val
  obtain ⟨place,hplace⟩ := H.fiber φ.ker (by infer_instance) hop
    (show b o = 0 from ho) (fun g _ => (show b (g*z*g⁻¹) = 0 from hi g))
    (fun t ht => (show b t.val = 0 from hb.wild_zero hc h2.isUnit t.property ht))
  by_contra hn
  let y : π.ker := ⟨x,hx⟩
  let label : ZMod p → J := fun r => place (y^r.val)
  have hinj : Function.Injective label := by
    intro r t he
    have hz := hplace (y^r.val) (y^t.val) he
    change b (x^r.val * (x^t.val)⁻¹) = 0 at hz
    have hx' (i : ℕ) : π (x^i) = 1 := by rw [map_pow, hx, one_pow]
    rw [hb _ _ (hx' _) (by rw [map_inv, hx', inv_one]), hb.inv (hx' _),
      hb.pow hx, hb.pow hx, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ← sub_eq_add_neg, sub_eq_zero] at hz
    exact mul_right_cancel₀ hn hz
  have hle := Fintype.card_le_of_injective label hinj
  rw [ZMod.card] at hle
  exact (not_lt_of_ge hle) hsmall

/-- Subtract the degree character first. The remainder must vanish. -/
theorem unramified (H : SplitOrigin π z o degree J)
    (hsmall : Fintype.card J < p) (h2 : (2 : ZMod p) ≠ 0)
    (hc : IsLocallyConstant b) (hb : AddOn π b)
    (hi : ∀ g, b (g*z*g⁻¹) = 0) :
    ∃ a : ZMod p, ∀ t, π t = 1 → b t = a * degree t := by
  let c := fun t => b t - b o * degree t
  have hc' : IsLocallyConstant c := hc.comp₂ H.degree_continuous (fun x d => x - b o * d)
  have ha : AddOn π c := by
    intro g t hg ht
    simp only [c, hb g t hg ht, H.degree_add]
    ring
  have ho : c o = 0 := by rw [show c o = b o - b o * degree o by rfl,
    H.degree_origin, mul_one, sub_self]
  have hi' (g : G) : c (g*z*g⁻¹) = 0 := by
    simp only [c, hi, H.degree_conj, H.degree_inertia, mul_zero, sub_self]
  exact ⟨b o, fun t ht => sub_eq_zero.mp (H.vanishes hsmall h2 hc' ha ho hi' t ht)⟩

/-- Residual Galois hypotheses via the split-fiber geometry. -/
theorem hyp [Fintype Q] (H : SplitOrigin π z o degree J)
    (hsmall : Fintype.card J < p) (h2 : (2 : ZMod p) ≠ 0)
    (hπ : Function.Surjective π) (hQ : (Fintype.card Q : ZMod p) ≠ 0)
    {ρ : G →* (M (ZMod p))ˣ} (hρ : ∀ g, π g = 1 → ρ g = 1)
    {u : (ZMod p)ˣ} {f s : G} (hf : (ρ f).val = diag u) (hs : (ρ s).val = swap (ZMod p))
    (h4 : u.val ^ 4 ≠ 1) {q : ℕ} (hq : u.val = (q : ZMod p))
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2)) :
    Hyp π ρ u f s z degree where
  onto := hπ
  order := hQ
  trivial := hρ
  inertia := H.inertia
  frob := hf
  exchange := hs
  four := h4
  two := h2
  degree_conj := fun g t _ => H.degree_conj g t
  tame := fun _ hc h => by rw [hq]; exact h.tame hc h2.isUnit H.inertia hwild
  unramified := fun _ hc h hi => H.unramified hsmall h2 hc h hi

end SplitOrigin

end BinaryHecke.GaloisBound

namespace BinaryHecke.Dihedral.PadicCharacter

open GaloisBound DihedralGroup Parameters
open scoped BinaryHecke.LocalParameters

variable {p e n a s q N C : ℕ} [Fact p.Prime] [NeZero N]
  {G J : Type*} [Group G] [TopologicalSpace G] [Fintype J]
  {π : G →* DihedralGroup N} {z o f s₀ : G} {degree : G → ZMod p}

/-- All arithmetic inequalities are consequences of retention and the
Hasse bound on the finite set J. -/
theorem split_hyp (χ : PadicCharacter p e N s)
    (h : Good n a s q N C) (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (H : SplitOrigin π z o degree J) (hj : Fintype.card J ≤ (q+1)^2)
    (hπ : Function.Surjective π) (hf : π f = r 2) (hs : π s₀ = sr 0)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2)) :
    Hyp π (χ.over π (ZMod p)) ((χ.scalar (ZMod p))^2) f s₀ z degree := by
  have hp := (dvd_pow_self p he.ne').trans hd
  let φ := ZMod.castHom hp (ZMod p)
  have hsmall : Fintype.card J < p :=
    lt_of_le_of_lt (hj.trans h.quadratic_card_bound) (h.retained_large Fact.out hp)
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_two] using (h.small_unit_at φ (show 0 < 2 by decide)
      (by have := h.q_large; have := h.q_le; omega)).ne_zero
  have hN := (h.small_unit_at φ (Nat.mul_pos (show 0 < 2 by decide) h.N_pos)
    h.double_N_bound).ne_zero
  have h4 : (q : ZMod p)^4 ≠ 1 :=
    sub_ne_zero.mp (h.q_power_unit_at φ (show 0 < 4 by decide) (by have := h.c_min; omega)).ne_zero
  have hv : ((χ.scalar (ZMod p))^2).val = (q : ZMod p) := by
    rw [Units.val_pow_eq_pow_val, χ.residue_square h he]
  exact H.hyp hsmall h2 hπ (by rw [DihedralGroup.card]; exact hN)
    (fun _ => Dihedral.trivial (χ.scalar_period _))
    (Dihedral.frob (χ.scalar_period _) hf) (Dihedral.transposition (χ.scalar_period _) hs)
    (by rw [hv]; exact h4) hv hwild

end BinaryHecke.Dihedral.PadicCharacter
