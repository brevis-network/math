import BinaryHecke.GaloisParameters
import BinaryHecke.LangGeometry

/-!
# The dihedral quotient from a cyclic geometric fibre

Label a fibre of the isogeny by Z+iQ. A Galois element carries consecutive
points to consecutive points with sign determined by its action on Q.
This gives a canonical dihedral quotient after the choice of labels.
Transitivity and a single rational lift imply surjectivity.
-/

noncomputable section

namespace BinaryHecke.Dihedral

open DihedralGroup

variable {N : ℕ} [NeZero N]

/-- The left action uses the convention sr(i) = s * r(i). -/
def act : DihedralGroup N → ZMod N → ZMod N
  | r i, x => i+x
  | sr i, x => -(i+x)

omit [NeZero N] in
theorem act_mul (g h : DihedralGroup N) (x : ZMod N) :
    act (g*h) x = act g (act h x) := by
  cases g <;> cases h <;> simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, act] <;> abel

omit [NeZero N] in
private theorem two (h : 2 < N) : (2 : ZMod N) ≠ 0 := by
  intro h₂
  have hh : ((2:ℕ) : ZMod N) = 0 := by simpa only [Nat.cast_ofNat] using h₂
  exact h.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hh))

omit [NeZero N] in
private theorem distinct (h : 2 < N) {i j : ZMod N}
    (h0 : i + 0 = -(j + 0)) (h1 : i + 1 = -(j + 1)) : False := by
  rw [add_zero, add_zero] at h0
  rw [h0, neg_add] at h1
  have hi : (1 : ZMod N) = -1 := add_left_cancel h1
  apply two h
  rw [← one_add_one_eq_two]
  exact eq_neg_iff_add_eq_zero.mp hi

omit [NeZero N] in
/-- Two adjacent labels already distinguish all deck transformations
when the isogeny has order at least three. -/
theorem eq_of_act (h : 2 < N) {a b : DihedralGroup N}
    (h0 : act a 0 = act b 0) (h1 : act a 1 = act b 1) : a = b := by
  cases a <;> cases b
  · exact congrArg r (add_right_cancel h0)
  · exact (distinct h h0 h1).elim
  · exact (distinct h h0.symm h1.symm).elim
  · exact congrArg sr (add_right_cancel (neg_injective h0))

variable {G : Type*} [Group G] {τ : G →* Equiv.Perm (ZMod N)}

/-- A Galois action preserving the oriented generator up to sign. -/
structure Cycle (τ : G →* Equiv.Perm (ZMod N)) : Prop where
  large : 2 < N
  step : ∀ g : G,
    (∀ i : ZMod N, τ g (i+1) = τ g i + 1) ∨
    (∀ i : ZMod N, τ g (i+1) = τ g i - 1)

namespace Cycle

variable (H : Cycle τ)

include H in
/-- Every permutation in the image is induced by a deck element. -/
theorem exists_deck (g : G) : ∃ a : DihedralGroup N, ∀ i, act a i = τ g i := by
  rcases H.step g with h | h
  · refine ⟨r (τ g 0), fun i => ?_⟩
    rw [← ZMod.natCast_zmod_val i]
    generalize i.val = n
    induction n with
    | zero => simp [act]
    | succ n ih =>
      rw [Nat.cast_succ, h, ← ih, act, act, add_assoc]
  · refine ⟨sr (-(τ g 0)), fun i => ?_⟩
    rw [← ZMod.natCast_zmod_val i]
    generalize i.val = n
    induction n with
    | zero => simp [act]
    | succ n ih =>
      rw [Nat.cast_succ, h, ← ih, act, act]
      abel

/-- The permutation representation canonically determines the quotient map. -/
def deck : G →* DihedralGroup N where
  toFun g := (H.exists_deck g).choose
  map_one' := by
    apply eq_of_act H.large
    · rw [(H.exists_deck 1).choose_spec, map_one τ, one_def, act, zero_add]
      rfl
    · rw [(H.exists_deck 1).choose_spec, map_one τ, one_def, act, zero_add]
      rfl
  map_mul' := by
    intro g t
    apply eq_of_act H.large
    · rw [act_mul, (H.exists_deck g).choose_spec, (H.exists_deck t).choose_spec,
        (H.exists_deck (g*t)).choose_spec, map_mul]
      rfl
    · rw [act_mul, (H.exists_deck g).choose_spec, (H.exists_deck t).choose_spec,
        (H.exists_deck (g*t)).choose_spec, map_mul]
      rfl

theorem acts (g : G) (i : ZMod N) : act (H.deck g) i = τ g i :=
  (H.exists_deck g).choose_spec i

theorem deck_eq {g : G} {a : DihedralGroup N}
    (h : ∀ i, τ g i = act a i) : H.deck g = a :=
  eq_of_act H.large ((H.acts g _).trans (h _)) ((H.acts g _).trans (h _))

theorem kernel_iff (g : G) : H.deck g = 1 ↔ τ g = 1 := by
  constructor
  · intro h
    ext i
    rw [← H.acts g i, h, one_def, act, zero_add]
    rfl
  · intro h
    apply H.deck_eq
    intro i
    rw [h, one_def, act, zero_add]
    rfl

/-- Transitivity of the original fibre and one reflection fixing the
origin generate all rotations and then all reflections. -/
theorem onto (trans : ∀ i : ZMod N, ∃ g, τ g 0 = i)
    {s : G} (hs : H.deck s = sr 0) : Function.Surjective H.deck := by
  have hrot (i : ZMod N) : ∃ g, H.deck g = r i := by
    obtain ⟨g,hg⟩ := trans i
    rw [← H.acts] at hg
    cases hx : H.deck g with
    | r j =>
      rw [hx, act, add_zero] at hg
      exact ⟨g, by rw [hx,hg]⟩
    | sr j =>
      rw [hx, act, add_zero] at hg
      exact ⟨g*s, by rw [map_mul,hx,hs,sr_mul_sr,zero_sub,hg]⟩
  rintro (i | i)
  · exact hrot i
  · obtain ⟨g,hg⟩ := hrot i
    exact ⟨s*g, by rw [map_mul,hs,hg,sr_mul_r,zero_add]⟩

end Cycle


section Geometry

open LangGeometry

variable {E E' F : Type*} [AddCommGroup E] [AddCommGroup E'] [Field F]
  {q : ℕ} (D : Elliptic.Data q N E F)

/-- The element indexed by i in the fibre based at Z. -/
def label (Z : E) (i : ZMod N) : E := Z + i.val • D.Q

theorem label_injective (Z : E) : Function.Injective (label D Z) := by
  intro i j hij
  have h := nsmul_eq_nsmul_iff_modEq.mp (add_left_cancel hij)
  rw [D.order] at h
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt (ZMod.val_lt i), Nat.mod_eq_of_lt (ZMod.val_lt j)] at h
  rw [← ZMod.natCast_zmod_val i, h, ZMod.natCast_zmod_val]

theorem label_shift (Z : E) (i : ZMod N) (n : ℕ) :
    label D Z ((n : ZMod N) + i) = label D Z i + n • D.Q := by
  rw [label, label, add_assoc, ← add_nsmul, add_left_cancel_iff]
  apply nsmul_eq_nsmul_iff_modEq.mpr
  rw [D.order]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, add_comm]

theorem label_neg (Z : E) (i : ZMod N) :
    label D Z (-i) = Z - i.val • D.Q := by
  have h₁ : (-i).val • D.Q + i.val • D.Q = 0 := by
    rw [← add_nsmul, ← zero_smul ℕ D.Q]
    apply nsmul_eq_nsmul_iff_modEq.mpr
    rw [D.order]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      neg_add_cancel, Nat.cast_zero]
  rw [label, eq_neg_of_add_eq_zero_left h₁, sub_eq_add_neg]

omit [NeZero N] in
theorem fibre_eq (U : Elliptic.Quotient D E') (Z : E) (i : ZMod N) :
    U.φ (label D Z i) = U.φ Z := by
  rw [label, map_add, (U.kernel _).mpr ⟨i.val,rfl⟩, add_zero]

variable {D} (H : Cycle τ) {Z : E} {f s₀ : G}

/-- Transport of a local arithmetic Frobenius to the labelled fibre.
The condition is independent of a presentation of the quotient group. -/
def FrobeniusAt (D : Elliptic.Data q N E F) (τ : G →* Equiv.Perm (ZMod N))
    (g : G) (Z : E) (d : ℕ) : Prop :=
  ∀ i, label D Z (τ g i) = (twist D.π)^[d] (label D Z i)

/-- At the marked degree-two point, the action is the rotation by 2j. -/
theorem Cycle.marked (U : Elliptic.Quotient D E') {j : ℕ} (hZ : U.φ Z = j • U.A)
    (hf : FrobeniusAt D τ f Z 2) : H.deck f = r (2*j : ℕ) := by
  apply H.deck_eq
  intro i
  apply label_injective D Z
  rw [hf, act, label_shift]
  have h := marked_translation U ((fibre_eq D U Z i).trans hZ)
  exact sub_eq_iff_eq_add'.mp h

/-- A degree-one Frobenius with an anti-rational chosen lift is the
unshifted reflection. -/
theorem Cycle.anti (hZ : D.π Z = -Z) (hf : FrobeniusAt D τ s₀ Z 1) :
    H.deck s₀ = sr 0 := by
  apply H.deck_eq
  intro i
  apply label_injective D Z
  rw [hf, act, zero_add, label_neg, Function.iterate_one, label, twist, map_add,
    hZ, map_nsmul, D.fixed, neg_add, neg_neg, sub_eq_add_neg]

open Parameters GaloisBound Cocycle
open scoped BinaryHecke.LocalParameters

variable {p e n a s C : ℕ} [Fact p.Prime]

/-- Certified degree-two eigenvalue directly from the geometric lift. -/
theorem Cycle.marked_eigen (χ : PadicCharacter p e N s) (U : Elliptic.Quotient D E')
    {j : ℕ} (hZ : U.φ Z = j • U.A) (hf : FrobeniusAt D τ f Z 2) :
    (q : ℤ_[p]) * (χ.integral H.deck f).val.trace = eigen (q : ℤ_[p]) χ.u j :=
  χ.degree_two j (Or.inl (H.marked U hZ hf))

/-- Certified exchange matrix at an anti-rational point. -/
theorem Cycle.anti_swap (χ : PadicCharacter p e N s) (hZ : D.π Z = -Z)
    (hf : FrobeniusAt D τ s₀ Z 1) (R : Type*) [CommRing R] [Algebra ℤ_[p] R] :
    (χ.over H.deck R s₀).val = swap R :=
  χ.exchange_at (H.anti hZ hf) R

variable [TopologicalSpace G] {J : Type*} [AddCommGroup J] [Fintype J]
  {z : G} {degree : G → ZMod p} {rep : ℤ × J → G}

/-- The residual Galois hypotheses for the actual quotient of the given
fibre action. Frobenius at the first marked point and at the origin is
specified only by its action on points. -/
theorem Cycle.residual_hyp (χ : PadicCharacter p e N s)
    (h : Good n a s q N C) (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (U : Elliptic.Quotient D E')
    (trans : ∀ i : ZMod N, ∃ g, τ g 0 = i)
    (hf : FrobeniusAt D τ f D.P 2) (hs : FrobeniusAt D τ s₀ 0 1)
    (Hrec : Artin H.deck z degree rep) (hj : Fintype.card J ≤ (q+1)^2)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2)) :
    Hyp H.deck (χ.over H.deck (ZMod p)) ((χ.scalar (ZMod p))^2) f s₀ z degree := by
  have h₁ : H.deck f = r 2 := by
    simpa only [mul_one, Nat.cast_ofNat] using H.marked U
      (j := 1) (Z := D.P) (by rw [one_smul]; rfl) hf
  have h₂ := H.anti (by rw [map_zero, neg_zero]) hs
  exact χ.residual_hyp h he hd Hrec hj (H.onto trans h₂) h₁ h₂ hwild


section LangPoint

variable {W : E} {a₀ : G}

omit [NeZero N] in
/-- Lang's theorem for the quadratic constants gives a lift W with
ordinary Frobenius squared translating W by Q. -/
theorem lang_point (surj : Function.Surjective (fun X => D.π (D.π X) - X)) :
    ∃ W, (twist D.π)^[2] W - W = D.Q := by
  obtain ⟨W,hW⟩ := surj D.Q
  exact ⟨W,by simpa [twist, Function.iterate_succ_apply'] using hW⟩

omit [NeZero N] in
/-- Such a lift lies above a genuine degree-two point of the twist. -/
theorem lang_point_degree_two (U : Elliptic.Quotient D E')
    (hW : (twist D.π)^[2] W - W = D.Q) :
    (twist U.π')^[2] (U.φ W) = U.φ W ∧ twist U.π' (U.φ W) ≠ U.φ W := by
  constructor
  · have hc (Z : E) : twist U.π' (U.φ Z) = U.φ (twist D.π Z) := by
      rw [twist, U.comm, twist, map_neg]
    change twist U.π' (twist U.π' (U.φ W)) = _
    rw [hc, hc]
    apply sub_eq_zero.mp
    rw [← map_sub]
    change U.φ ((twist D.π)^[2] W - W) = _
    rw [hW]
    exact (U.kernel _).mpr ⟨1, by simp⟩
  · intro hfix
    rw [square_on_twist_fibre U hfix, sub_self] at hW
    exact D.Q_ne hW.symm

omit [NeZero N] in
/-- In particular the extra test point lies away from the level. It is
also disjoint from the two other marked pairs when N is at least eight. -/
theorem lang_point_away (U : Elliptic.Quotient D E') {j : ℕ}
    (hj : 1 ≤ j) (hn : 2*j+1 < N)
    (hW : (twist D.π)^[2] W - W = D.Q) : U.φ W ∉ pair U j := by
  simp only [pair, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (he | he)
  · have h := marked_translation U he
    rw [hW] at h
    have hm := nsmul_eq_nsmul_iff_modEq.mp ((one_smul ℕ D.Q).trans h)
    rw [D.order] at hm
    have := hm.eq_of_lt_of_lt (by omega) (by omega)
    omega
  · have h := marked_translation U (Z := -W) (j := j) (by rw [map_neg, he, neg_neg])
    have hinv : (twist D.π)^[2] (-W) - -W = -((twist D.π)^[2] W - W) := by
      simp [twist, Function.iterate_succ_apply']
      abel
    rw [hinv, hW] at h
    have hz : (2*j+1) • D.Q = 0 := by rw [succ_nsmul, ← h, neg_add_cancel]
    have hd := addOrderOf_dvd_of_nsmul_eq_zero hz
    rw [D.order] at hd
    exact hn.not_ge (Nat.le_of_dvd (by omega) hd)

omit [TopologicalSpace G] in
/-- The Frobenius at the extra point realizes the generating rotation. -/
theorem Cycle.lang_rotation (hW : (twist D.π)^[2] W - W = D.Q)
    (hg : FrobeniusAt D τ a₀ W 2) : H.deck a₀ = r 1 := by
  apply H.deck_eq
  intro i
  apply label_injective D W
  rw [hg, act, ← Nat.cast_one (R := ZMod N), label_shift, one_smul]
  have he : (twist D.π)^[2] (label D W i) = (twist D.π)^[2] W + i.val • D.Q := by
    simp [label,twist,Function.iterate_succ_apply',D.fixed]
  rw [he, sub_eq_iff_eq_add'.mp hW, label, add_right_comm]

omit [TopologicalSpace G] in
/-- The orbit condition required by the quotient follows from this one
Frobenius. -/
theorem Cycle.transitive (ha : H.deck a₀ = r 1) :
    ∀ i : ZMod N, ∃ g, τ g 0 = i := by
  intro i
  refine ⟨a₀^i.val, ?_⟩
  rw [← H.acts, map_pow, ha, r_one_pow, ZMod.natCast_zmod_val, act, add_zero]

omit [TopologicalSpace G] in
/-- An integral eigenbasis test for the interpolation construction. -/
theorem Cycle.lang_diagonal (χ : PadicCharacter p e N s)
    (hW : (twist D.π)^[2] W - W = D.Q) (hg : FrobeniusAt D τ a₀ W 2)
    (R : Type*) [CommRing R] [Algebra ℤ_[p] R] :
    (χ.over H.deck R a₀).val = diag (χ.scalar R) :=
  χ.diagonal_at (H.lang_rotation hW hg) R

/-- The Lang witness replaces the transitivity hypothesis by a single
local Frobenius identity, using the same test element as interpolation. -/
theorem Cycle.residual_hyp_of_lang (χ : PadicCharacter p e N s)
    (h : Good n a s q N C) (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (U : Elliptic.Quotient D E')
    (hW : (twist D.π)^[2] W - W = D.Q) (hg : FrobeniusAt D τ a₀ W 2)
    (hf : FrobeniusAt D τ f D.P 2) (hs : FrobeniusAt D τ s₀ 0 1)
    (Hrec : Artin H.deck z degree rep) (hj : Fintype.card J ≤ (q+1)^2)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2)) :
    Hyp H.deck (χ.over H.deck (ZMod p)) ((χ.scalar (ZMod p))^2) f s₀ z degree :=
  H.residual_hyp χ h he hd U (H.transitive (H.lang_rotation hW hg)) hf hs Hrec hj hwild

end LangPoint
end Geometry

end BinaryHecke.Dihedral
