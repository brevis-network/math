import BinaryHermite.OddRectangle
import BinaryHermite.ScalarPadic
import BinaryHecke.RootOrder

/-!
# The prime-power odd pairing with a square binary cardinality

The input scalars use only q=2^(2a), d=2n and the retained order.
In particular the auxiliary field can have quadratic size in d.
The two flag counts imply the exact p-adic order of the self-pairing.
The rectangular row equations then force every projected minor to vanish
over the whole prime power.
-/

namespace BinaryHermite.OddHecke

open Matrix BinaryHecke BinaryHecke.Old BinaryHecke.Parameters

variable {Γ X E H F I : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype H] [Fintype F]
  {n a q d C p e : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ}

omit [AddCommGroup Γ] [DecidableEq Γ] in
/-- A point can be stored in affine coordinates with one extra
symbol for the identity. No sharp point bound is needed for the norm. -/
theorem point_bound (s : Scalars n a q d C) {K : Type*} [Fintype K]
    (hk : Fintype.card K = q^2) (m : Γ ↪ Option (K × K)) :
    Fintype.card Γ ≤ q^C := by
  apply (Fintype.card_le_of_injective m m.injective).trans
  rw [Fintype.card_option,Fintype.card_prod,hk,← pow_add]
  have hq := s.q_large
  calc
    q^(2+2)+1 ≤ q^4 + q^4 := Nat.add_le_add_left (Nat.one_le_pow _ _ s.q_pos) _
    _ = q^4 * 2 := by ring
    _ ≤ q^4 * q := Nat.mul_le_mul_left _ (by omega)
    _ = q^5 := (pow_succ q 4).symm
    _ ≤ q^C := Nat.pow_le_pow_right s.q_pos s.c_min

theorem fourth_unit (s : Scalars n a q d C) (he : 0 < e)
    (hd : p^e ∣ remaining n q C) (hu : PadicInt.toZModPow e u.val = (2:ZMod (p^e))^a) :
    IsUnit (u.val^4-1) := by
  have hp := (dvd_pow_self p he.ne').trans hd
  have hr := s.root_square_at (Scalars.root_residue he hu)
  apply isUnit_of_map_unit (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
  rw [show 4 = 2*2 by rfl,pow_mul,map_sub,map_pow,map_pow,hr,map_one]
  exact s.q_power_unit_at (ZMod.castHom hp (ZMod p)) (by decide) (by have := s.c_min; omega)

namespace Sphere

theorem padic_unit (D : Sphere Γ X q u) (s : Scalars n a q d C) (he : 0 < e)
    (hd : p^e ∣ remaining n q C) (hu : PadicInt.toZModPow e u.val = (2:ZMod (p^e))^a)
    (hΓ : Fintype.card Γ ≤ q^C) :
    IsUnit (weighted D.b D.F D.F) := by
  have hp := (dvd_pow_self p he.ne').trans hd
  have h₁ := s.padic_q_power hp (by decide : 0 < 1) (by have := s.c_min; omega)
  rw [pow_one] at h₁
  exact D.norm_unit (s.padic_q hp) h₁ (s.padic_two hp) (fourth_unit s he hd hu)
    (s.padic_unit Fintype.card_pos hΓ hp)

end Sphere

namespace Flags

variable (P : Flags Γ X E H q u) (s : Scalars n a q d C)
  (he : 0 < e) (hd : p^e ∣ remaining n q C) (hhi : ¬p^(e+1) ∣ q^d-1)
  (hn : u^d = 1) (hu : PadicInt.toZModPow e u.val = (2:ZMod (p^e))^a)
  (hΓ : Fintype.card Γ ≤ q^C)

include s he hd hhi hn hu hΓ

/-- The norm generates exactly the prime-power kernel. -/
theorem norm_kernel :
    RingHom.ker (PadicInt.toZModPow e : ℤ_[p] →+* ZMod (p^e)) =
      Ideal.span {weighted P.w P.old P.old} := by
  have hp := (dvd_pow_self p he.ne').trans hd
  have hB := P.data.padic_unit s he hd hu hΓ
  rw [P.self_formula,Ideal.span_singleton_mul_right_unit hB,
    Ideal.span_singleton_mul_left_unit (s.padic_two hp)]
  exact s.old_kernel he hd hhi hn hu

theorem norm_order :
    weighted P.w P.old P.old ≠ 0 ∧ (weighted P.w P.old P.old).valuation = e :=
  valuation_of_kernel (P.norm_kernel s he hd hhi hn hu hΓ)

theorem norm_exact :
    ∃ v : ℤ_[p], IsUnit v ∧ weighted P.w P.old P.old = (p:ℤ_[p])^e * v := by
  obtain ⟨h₀,hv⟩ := P.norm_order s he hd hhi hn hu hΓ
  refine ⟨(PadicInt.unitCoeff h₀).val,(PadicInt.unitCoeff h₀).isUnit,?_⟩
  rw [← hv,mul_comm]
  exact PadicInt.unitCoeff_spec h₀

end Flags

namespace Rows

variable {P : Flags Γ X E H q u} {M : I → Matrix E F ℤ_[p]} (D : Rows P M)
    (s : Scalars n a q d C) (he : 0 < e) (hd : p^e ∣ remaining n q C)
    (hhi : ¬p^(e+1) ∣ q^d-1) (hn : u^d = 1)
    (hu : PadicInt.toZModPow e u.val = (2:ZMod (p^e))^a)
    (hΓ : Fintype.card Γ ≤ q^C)

include D s he hd hhi hn hu hΓ

theorem hyp :
    OddRows.Hyp (weighted P.w) (fun i => (M i).mulVecLin) P.old ((p:ℤ_[p])^e) :=
  D.hyp_of_norm (NeZero.ne _) (P.norm_exact s he hd hhi hn hu hΓ)

/-- Any two solutions on the prescribed even rows, including all
boundary rows, have zero projected minors modulo p^e. -/
theorem cross {x y : F → ZMod (p^e)} {α β : I → ZMod (p^e)}
    (hx : ∀ i, (M i).map (PadicInt.toZModPow e) *ᵥ x =
      α i • (PadicInt.toZModPow e ∘ P.old))
    (hy : ∀ i, (M i).map (PadicInt.toZModPow e) *ᵥ y =
      β i • (PadicInt.toZModPow e ∘ P.old)) :
    OddPairing.Cross α β := by
  apply (D.hyp s he hd hhi hn hu hΓ).cross_rows (PadicInt.toZModPow e) _ _ hx hy
  · intro z
    exact ⟨(z.val:ℤ_[p]),by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  · intro z
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]

end Rows

end BinaryHermite.OddHecke
