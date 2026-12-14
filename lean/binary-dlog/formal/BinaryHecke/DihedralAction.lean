import BinaryHecke.DihedralFibre

/-!
# A geometric group action gives the signed cyclic permutation action

Take a point Y above the generic point of the quotient and a generator Q
of the kernel. The orbit of Y is contained in the fibre, and the Galois
action sends Q to Q or to −Q. The induced permutation action below requires
no assumption on its image or on the choice of coordinates for each
element of the group.
-/

noncomputable section

namespace BinaryHecke.Dihedral

variable {G E : Type*} [Group G] [AddCommGroup E] [DistribMulAction G E]
  {N : ℕ} [NeZero N] {Y Q : E}

/-- The geometric action before choosing indices. -/
structure TranslationFibre (G : Type*) [Group G] {E : Type*} [AddCommGroup E]
    [DistribMulAction G E] (N : ℕ) (Y Q : E) : Prop where
  large : 2 < N
  order : addOrderOf Q = N
  fibre : ∀ g : G, ∃ j : ℕ, g • Y = Y + j • Q
  sign : ∀ g : G, g • Q = Q ∨ g • Q = -Q

namespace TranslationFibre

omit [NeZero N] in
/-- An invariant point downstairs and the kernel condition imply the
geometric fibre condition. -/
theorem of_quotient {F : Type*} [AddCommGroup F] (φ : E →+ F)
    (hN : 2 < N) (hQ : addOrderOf Q = N)
    (hk : ∀ X, φ X = 0 → ∃ j : ℕ, X = j • Q)
    (hy : ∀ g : G, φ (g • Y) = φ Y)
    (hs : ∀ g : G, g • Q = Q ∨ g • Q = -Q) : TranslationFibre G N Y Q := by
  refine ⟨hN, hQ, fun g => ?_, hs⟩
  obtain ⟨j,hj⟩ := hk (g • Y - Y) (by rw [map_sub,hy,sub_self])
  exact ⟨j, sub_eq_iff_eq_add'.mp hj⟩

variable (H : TranslationFibre G N Y Q)

/-- Fibre coordinates at the generic point. -/
def position (Y Q : E) (i : ZMod N) : E := Y + i.val • Q

include H in
theorem injective : Function.Injective (position (N := N) Y Q) := by
  intro i j h
  have hm := nsmul_eq_nsmul_iff_modEq.mp (add_left_cancel h)
  rw [H.order] at hm
  exact (ZMod.natCast_zmod_val i).symm.trans
    (((ZMod.natCast_eq_natCast_iff _ _ _).mpr hm).trans (ZMod.natCast_zmod_val j))

include H in
theorem step (i : ZMod N) : position Y Q (i+1) = position Y Q i + Q := by
  rw [position, position, add_assoc, ← succ_nsmul, add_left_cancel_iff]
  apply nsmul_eq_nsmul_iff_modEq.mpr
  rw [H.order]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [ZMod.natCast_zmod_val, Nat.cast_succ, ZMod.natCast_zmod_val]

include H in
theorem back (i : ZMod N) : position Y Q (i-1) = position Y Q i - Q := by
  rw [eq_sub_iff_add_eq, ← H.step, sub_add_cancel]

include H in
theorem stable (g : G) (i : ZMod N) : ∃ j : ZMod N, position Y Q j = g • position Y Q i := by
  rw [← ZMod.natCast_zmod_val i]
  generalize i.val = n
  induction n with
  | zero =>
    obtain ⟨j,hj⟩ := H.fibre g
    refine ⟨(j : ZMod N), ?_⟩
    simp only [position, Nat.cast_zero, ZMod.val_zero, zero_smul, add_zero, hj,
      add_right_inj]
    apply nsmul_eq_nsmul_iff_modEq.mpr
    rw [H.order, ZMod.val_natCast]
    exact Nat.mod_mod _ _
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih
    rw [Nat.cast_succ, H.step, smul_add, ← hj]
    rcases H.sign g with hg | hg
    · exact ⟨j+1, by rw [H.step,hg]⟩
    · exact ⟨j-1, by rw [H.back,hg,sub_eq_add_neg]⟩

def index (g : G) (i : ZMod N) : ZMod N := (H.stable g i).choose

theorem index_spec (g : G) (i : ZMod N) :
    position Y Q (H.index g i) = g • position Y Q i := (H.stable g i).choose_spec

theorem index_one (i : ZMod N) : H.index 1 i = i := by
  apply H.injective
  rw [H.index_spec, one_smul]

theorem index_mul (g t : G) (i : ZMod N) : H.index (g*t) i = H.index g (H.index t i) := by
  apply H.injective
  rw [H.index_spec, H.index_spec, H.index_spec, mul_smul]

def perm (g : G) : Equiv.Perm (ZMod N) where
  toFun := H.index g
  invFun := H.index g⁻¹
  left_inv i := by rw [← H.index_mul, inv_mul_cancel, H.index_one]
  right_inv i := by rw [← H.index_mul, mul_inv_cancel, H.index_one]

def action : G →* Equiv.Perm (ZMod N) where
  toFun := H.perm
  map_one' := Equiv.ext H.index_one
  map_mul' g t := Equiv.ext (H.index_mul g t)

theorem action_spec (g : G) (i : ZMod N) :
    position Y Q (H.action g i) = g • position Y Q i := H.index_spec g i

/-- Signed adjacency follows by applying the geometric action to the
difference between consecutive lifts. -/
theorem cycle : Cycle H.action := by
  refine ⟨H.large, fun g => ?_⟩
  rcases H.sign g with h | h
  · left
    intro i
    apply H.injective
    rw [H.action_spec, H.step, H.step, H.action_spec, smul_add, h]
  · right
    intro i
    apply H.injective
    rw [H.action_spec, H.step, H.back, H.action_spec, smul_add, h, sub_eq_add_neg]

/-- The quotient kernel fixes exactly the chosen lift and generator. -/
theorem kernel (g : G) : H.cycle.deck g = 1 ↔ g • Y = Y ∧ g • Q = Q := by
  rw [H.cycle.kernel_iff]
  have h0 : position (N := N) Y Q 0 = Y := by simp [position]
  constructor
  · intro hg
    have hz := H.action_spec g 0
    rw [hg, Equiv.Perm.one_apply, h0] at hz
    have hq := H.action_spec g (0+1)
    rw [hg, Equiv.Perm.one_apply, H.step, h0, smul_add, ← hz] at hq
    exact ⟨hz.symm, add_left_cancel hq.symm⟩
  · rintro ⟨hy,hq⟩
    ext i
    apply H.injective
    rw [H.action_spec, Equiv.Perm.one_apply, position, smul_add, hy,
      smul_comm g i.val Q, hq]

end TranslationFibre

end BinaryHecke.Dihedral
