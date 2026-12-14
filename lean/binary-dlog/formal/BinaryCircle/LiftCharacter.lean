import BinaryCircle.FlagAtlas
import BinaryHermite.SquarePoints

/-!
# Recovering the square-modulus character from the circle data

The exponent d times the size of the quadratic point group kills both
the residue character and the chosen lifted scalar. It is a unit modulo
the retained modulus. Uniqueness of each root lift forces multiplicativity,
triviality on rational labels and the correct marked value simultaneously.
-/

namespace BinaryCircle.FlagAtlas

open BinaryHermite BinaryHermite.Square

private theorem lift_root {L e : ℕ} (hL : 0 < L) (he : 0 < e) (hc : Nat.Coprime e L)
    (v : (ZMod L)ˣ) (hv : v^e = 1) :
    ∃! x : (ZMod (L^2))ˣ, x^e = 1 ∧ reduce L x.val = v.val := by
  let : NeZero L := ⟨hL.ne'⟩
  let b := v.val.val + L
  have hb : 0 < b := by unfold b; omega
  have hvb : (b:ZMod L) = v.val := by
    rw [show b = v.val.val + L from rfl,Nat.cast_add,ZMod.natCast_self,add_zero,
      ZMod.natCast_zmod_val]
  have hbc : Nat.Coprime b L :=
    (ZMod.isUnit_iff_coprime _ _).mp (by rw [hvb]; exact v.isUnit)
  have hdiv : L ∣ b^e-1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ hb),Nat.cast_pow,
      Nat.cast_one,hvb,← Units.val_pow_eq_pow_val,hv,Units.val_one,sub_self]
  let x := rootUnit he hb hc hbc hdiv
  have hx : x.val ^ e = 1 := root_period hb hc hbc hdiv
  have hr : reduce L x.val = (b:ZMod L) := root_reduce L e b
  refine ⟨x,⟨Units.ext (by rw [Units.val_pow_eq_pow_val,hx,Units.val_one]),
    hr.trans hvb⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  exact Units.ext (unique_root hL hc hbc
    (by rw [← Units.val_pow_eq_pow_val,hy,Units.val_one]) hx (hy'.trans hvb.symm) hr)

variable {n a q d : ℕ} {T Γ X I : Type*} [AddCommGroup T] [AddCommGroup Γ]
  [Fintype Γ] [Fintype T] (s : Square n a q d)
  {D : Data T Γ X I (ZMod (remaining n q))} {v : (ZMod (remaining n q))ˣ}

omit [Fintype T] in
private theorem period (H : D.Valid q v) (x : Γ) : (D.χ x)⁻¹ ^ (d * Fintype.card Γ) = 1 := by
  have hn (m : ℕ) : D.χ x ^ m = D.χ (m • x) := by
    induction m with
    | zero => rw [pow_zero,zero_smul,← map_zero D.ι,H.trivial]
    | succ m ih => rw [pow_succ,ih,add_nsmul,one_nsmul,H.add]
  rw [inv_pow,mul_comm,pow_mul,hn,card_nsmul_eq_zero,← map_zero D.ι,H.trivial,
    one_pow,inv_one]

/-- A character on the circle group has a unique lift of the required
exponent. No auxiliary character needs to be supplied by the geometry. -/
theorem exists_character (H : D.Valid q v)
    (hT : Fintype.card T ≤ 2*q) (hG : Nat.card D.tr.ker ≤ 2*q) :
    ∃ C : Character D.σ D.A s.lift.u,
      ∀ x, reduce (remaining n q) (C.χ x).val = ((D.χ x)⁻¹).val := by
  let m := d * Fintype.card Γ
  have hm : 0 < m := Nat.mul_pos s.N_pos Fintype.card_pos
  have hc : Nat.Coprime m (remaining n q) := by
    have hu := (s.points_unit D.toGeometry hT hG).map (reduce (remaining n q))
    rw [map_natCast,ZMod.isUnit_iff_coprime] at hu
    exact s.degree_coprime.mul_left hu
  have he (x : Γ) := lift_root s.remaining_pos hm hc _ (period (d:=d) H x)
  choose c hc₀ hc₁ using fun x => (he x).exists
  have add (x y : Γ) : c (x+y) = c x * c y := by
    refine (he (x+y)).unique ⟨hc₀ _,hc₁ _⟩ ⟨?_,?_⟩
    · rw [mul_pow,hc₀,hc₀,one_mul]
    · rw [Units.val_mul,map_mul,hc₁,hc₁,H.add,mul_inv,Units.val_mul]
  have triv (x : Γ) (hx : D.σ x = x) : c x = 1 := by
    obtain ⟨t,rfl⟩ := (D.fixed x).mp hx
    exact (he _).unique ⟨hc₀ _,hc₁ _⟩ ⟨one_pow _,by rw [H.trivial,inv_one,Units.val_one,map_one,Units.val_one]⟩
  have mark : c D.A = s.lift.u^2 := by
    refine (he _).unique ⟨hc₀ _,hc₁ _⟩ ⟨?_,?_⟩
    · rw [pow_right_comm,show m=d*Fintype.card Γ by rfl,pow_mul,s.lift.period,
        one_pow,one_pow]
    · rw [Units.val_pow_eq_pow_val,s.lift_square,H.marked,← inv_pow,inv_inv,
        Units.val_pow_eq_pow_val,H.square]
  exact ⟨⟨c,add,triv,H.anti,mark⟩,hc₁⟩

end BinaryCircle.FlagAtlas
