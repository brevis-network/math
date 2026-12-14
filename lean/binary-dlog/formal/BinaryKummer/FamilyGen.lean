import BinaryKummer.FamilyDecoder
import BinaryKummer.LogData
import BinaryKummer.Presentation

/-!
# Generation for the Kummer transfer without a character-sum bound

Only the component in the target subfield is needed for this transfer.
The quadratic common-power theorem implies that any exponent annihilating
all shifts of β is divisible by the full target order. This gives generation
for the projected linear factors in precisely the required component.
No estimate for a multiplicative character sum is used here.
-/

namespace BinaryKummer.Family

open BinaryLog

variable {a s q b j m : ℕ}

namespace Parameters

/-- The subfield index is a geometric sum with `j` terms. -/
theorem cut_geom (p : Parameters a s q b j) :
    cut s q b = ∑ i ∈ Finset.range j, (small s b + 1)^i := by
  have he : small s b + 1 = q^(2*b) := by
    have h := p.small_pos
    unfold small at *
    rw [p.q_small] at *
    omega
  have hq := p.hq3
  have hw : big q + 1 = q^(2*(q-1)) := by
    have h := p.big_pos
    unfold big at *
    omega
  apply Nat.mul_right_cancel p.small_pos
  apply Nat.add_right_cancel (m := 1)
  rw [p.cut_mul,hw,geom_sum_mul_add,he,← pow_mul, Nat.mul_assoc, p.hj]

/-- Reduction of the index modulo any divisor of the subfield order. -/
theorem cut_mod (p : Parameters a s q b j) (hm : m ∣ small s b) :
    (cut s q b : ZMod m) = j := by
  rw [p.cut_geom,Nat.cast_sum]
  simp [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hm]

theorem cut_coprime (p : Parameters a s q b j) (hm : m ∣ small s b)
    (hc : m.Coprime (q^2-1)) : m.Coprime (cut s q b) := by
  have hj : j ∣ q^2-1 := by
    refine dvd_trans ?_ (Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd 2))
    rw [pow_one, ← p.hj]
    exact dvd_mul_left _ _
  rw [Nat.coprime_comm, ← ZMod.isUnit_iff_coprime, p.cut_mod hm, ZMod.isUnit_iff_coprime]
  exact (hc.coprime_dvd_right hj).symm

/-- The projection to order `m` kills every element of the coefficient
field when `m` is coprime to the coefficient field's unit group order. -/
theorem const_dvd (p : Parameters a s q b j) (hm : m ∣ small s b)
    (hc : m.Coprime (q^2-1)) : q^2-1 ∣ big q / m := by
  have hd := hm.trans p.sub_dvd
  exact hc.symm.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' hd]; exact p.base_dvd)

/-- Restriction of exponents to the target subfield loses no factor of
`m`, even for prime powers. -/
theorem cancel_projection (p : Parameters a s q b j) (hm : m ∣ small s b)
    (hc : m.Coprime (q^2-1)) {r : ℕ} (hr : small s b ∣ big q / m * r) : m ∣ r := by
  have h := Nat.mul_dvd_mul_left m hr
  rw [← Nat.mul_assoc m, Nat.mul_div_cancel' (hm.trans p.sub_dvd),
    ← p.cut_mul, Nat.mul_comm (cut s q b), Nat.mul_assoc, Nat.mul_comm m] at h
  exact (p.cut_coprime hm hc).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left p.small_pos h)

/-- The projection exponent expressed in terms of the complementary
factor of the target order. -/
theorem projection_eq (p : Parameters a s q b j) {S : ℕ} (hs : small s b = S*m) :
    big q / m = cut s q b * S := by
  have hm := Nat.pos_of_mul_pos_left (hs ▸ p.small_pos : 0 < S*m)
  rw [← p.cut_mul, hs, ← Nat.mul_assoc, Nat.mul_div_cancel _ hm]

end Parameters

variable {I L K F : Type*} [Field I] [Field L] [Field K] [Field F]
  [Fintype I] [Fintype L] [Fintype F] [CharP K 2] [PerfectRing K 2]
  {θ : K} {ω : L}

/-- An exponent annihilating the quadratic table is a multiple of the
order. This is the only input from the common-power decoder. -/
theorem norm_annihilator {D : Pipeline.Data a (4*b) F I K}
    (hD : Pipeline.Sound s D) {r : ℕ}
    (hr : ∀ y, normBase s D.e D.α y ^ r = 1) :
    small s b ∣ r := by
  classical
  let _ : NeZero (s^(4*b)-1) := ⟨hD.group_pos.ne'⟩
  apply (ZMod.natCast_eq_zero_iff r (s^(4*b)-1)).mp
  apply hD.injective
  funext y
  rw [commonPowers,commonPowers,ZMod.val_natCast,ZMod.val_zero,pow_zero,
    pow_eq_pow_of_modEq (Nat.mod_modEq r _) (hD.exponent y),hr]

/-- For any prime-power component, at least one projected quadratic
sample has the full prime-power order. The exponent `e` need not be the
largest one for which the divisibility holds. -/
theorem norm_generator {D : Pipeline.Data a (4*b) F I K}
    (hD : Pipeline.Sound s D) {ℓ e : ℕ} (hp : ℓ.Prime) (he : 0 < e)
    (hd : ℓ^e ∣ small s b) :
    ∃ y, orderOf (normBase s D.e D.α y ^ (small s b / ℓ^e)) = ℓ^e := by
  by_contra! hnone
  have hkill : ∀ y, normBase s D.e D.α y ^ (small s b / ℓ^e * ℓ^(e-1)) = 1 := by
    intro y
    rw [pow_mul]
    have hz : orderOf (normBase s D.e D.α y ^ (small s b / ℓ^e)) ∣ ℓ^e :=
      orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, Nat.div_mul_cancel hd]; exact hD.exponent y)
    obtain ⟨i,hi,hok⟩ := (Nat.dvd_prime_pow hp).mp hz
    have hne : i ≠ e := fun h => hnone y (h ▸ hok)
    rw [← orderOf_dvd_iff_pow_eq_one, hok]
    exact Nat.pow_dvd_pow _ (by omega)
  have h := Nat.mul_dvd_mul_left (ℓ^e) (norm_annihilator hD hkill)
  rw [← Nat.mul_assoc, Nat.mul_div_cancel' hd, Nat.mul_comm (ℓ^e)] at h
  have hl := Nat.dvd_of_mul_dvd_mul_left hD.group_pos h
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right hp.one_lt (show e - 1 < e by omega)))
    (Nat.le_of_dvd (Nat.pow_pos hp.pos) hl)

/-- Coordinates for any projected quadratic table are primitive. -/
theorem norm_primitive [NeZero m] {D : Pipeline.Data a (4*b) F I K}
    (hD : Pipeline.Sound s D) (hm : m ∣ small s b)
    {g : K} (hg : g^m = 1) {v : I → ZMod m}
    (hv : ∀ y : I, g ^ (v y).val = normBase s D.e D.α y ^ (small s b / m)) :
    Presentation.Primitive v := by
  intro r hr
  have he : small s b ∣ small s b / m * r := by
    apply norm_annihilator hD
    intro y
    have hd : m ∣ (v y).val*r := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, hr])
    rw [pow_mul, ← hv, ← pow_mul]
    obtain ⟨w, hw⟩ := hd
    rw [hw, pow_mul, hg, one_pow]
  have h := Nat.mul_dvd_mul_left m he
  rw [← Nat.mul_assoc m, Nat.mul_div_cancel' hm,Nat.mul_comm m] at h
  exact Nat.dvd_of_mul_dvd_mul_left hD.group_pos h

/-- The common-power theorem detects *every* annihilating exponent. -/
theorem shift_annihilator (p : Parameters a s q b j)
    (hF : Fintype.card F = s) (hI : Fintype.card I = q)
    (e : I →+* K) {ω' : K} (t : Pair q θ ω') {r : ℕ}
    (hr : ∀ y : I, (beta q j θ ω' + e y)^r = 1) :
    small s b ∣ r := by
  obtain ⟨D,hD,he,hα⟩ := exists_sound p e t hF hI
  have hbeta : (beta q j θ ω') ^ r = 1 := by simpa using hr 0
  have hy (y : I) : (1 + (beta q j θ ω')⁻¹ * e y)^r = 1 := by
    rw [show 1 + (beta q j θ ω')⁻¹ * e y =
        (beta q j θ ω')⁻¹ * (beta q j θ ω' + e y) by
          rw [mul_add,inv_mul_cancel₀ (t.beta_ne_zero p)],mul_pow,inv_pow,hbeta,hr,
        inv_one,one_mul]
  apply norm_annihilator hD
  intro y
  rw [normBase,he,hα,← map_pow,mul_pow,hy,hy,mul_one]

variable [CharP L 2]

omit [PerfectRing K 2] in
/-- Every power relation common to the linear factors and the base-field
constants holds also for the shifted elements of the target subfield. -/
theorem shift_of_linear (p : Parameters a s q b j)
    (hI : Fintype.card I = q) (hL : Fintype.card L = q^2)
    (e : I →+* L) (f : L →+* K) (t : Pair q θ (f ω))
    {r : ℕ} (hr : ∀ z : L, (θ + f z)^r = 1) (hc : q^2-1 ∣ r)
    (y : I) : (beta q j θ (f ω) + (f.comp e) y)^r = 1 := by
  classical
  have hω : ω^(q^2) = ω := by rw [← hL,FiniteField.pow_card]
  have hωq : ω^q ≠ ω := by
    intro hh
    exact t.moves (by rw [← map_pow, hh])
  have hy : (e y)^q = e y := by rw [← map_pow,← hI,FiniteField.pow_card]
  have hconst : (f (e y + ω^q))^r = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one _ (ratio_denom hω hωq hy)
    rw [hL] at h
    obtain ⟨d, hd⟩ := hc
    rw [hd, ← map_pow, pow_mul, h, one_pow, map_one]
  have hsplit {z : L} (hz : z^(q+1) = 1) : (θ^j + f z)^r = 1 := by
    rw [linear_prod p f hL θ hz, ← Finset.prod_pow]
    exact Finset.prod_eq_one (fun x _ => hr x)
  have hden := hsplit (one_pow (q+1) : (1:L)^(q+1)=1)
  rw [map_one] at hden
  rw [RingHom.comp_apply, beta_shift p f t hω hωq hy,div_pow,mul_pow,hconst,
    hsplit (ratio_norm p hω hωq hy), hden, one_mul,div_one]

/-- Generation criterion stated only in terms of powers in the large field. -/
theorem linear_annihilator (p : Parameters a s q b j)
    (hF : Fintype.card F = s) (hI : Fintype.card I = q) (hL : Fintype.card L = q^2)
    (e : I →+* L) (f : L →+* K) (t : Pair q θ (f ω))
    (hm : m ∣ small s b) (hc : m.Coprime (q^2-1)) {r : ℕ}
    (hr : ∀ z : L, (θ + f z)^(big q / m * r) = 1) : m ∣ r :=
  p.cancel_projection hm hc <| shift_annihilator p hF hI (f.comp e) t <|
    shift_of_linear p hI hL e f t hr (dvd_mul_of_dvd_left (p.const_dvd hm hc) _)

/-- A true coordinate vector of the projected linear factor values is
primitive. The statement does not require knowing any actual logarithm. -/
theorem linear_primitive [NeZero m] (p : Parameters a s q b j)
    (hF : Fintype.card F = s) (hI : Fintype.card I = q) (hL : Fintype.card L = q^2)
    (e : I →+* L) (f : L →+* K) (t : Pair q θ (f ω))
    (hm : m ∣ small s b) (hc : m.Coprime (q^2-1))
    {g : K} (hg : g^m = 1) {v : L → ZMod m}
    (hv : ∀ z, g ^ (v z).val = (θ + f z)^(big q / m)) :
    Presentation.Primitive v := by
  intro r hr
  apply linear_annihilator p hF hI hL e f t hm hc
  intro z
  have hd : m ∣ (v z).val*r := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, hr])
  rw [pow_mul, ← hv, ← pow_mul]
  obtain ⟨w, hw⟩ := hd
  rw [hw, pow_mul, hg, one_pow]

omit [CharP K 2] [PerfectRing K 2] in
/-- The polar equations reduce the set of all linear factors to just the
circle coordinates. This reduction also works for a composite modulus. -/
theorem primitive_restrict {U : Type*} [CommGroup U] [Fintype U]
    {A : Circle I L U q} (hA : Polar A) {c : Iˣ} {χ : I →*₀ ZMod m}
    {ε : ZMod m} {f : L →+* K} {log : K → ZMod m}
    (hd : LogData A c χ ε f θ log) (hzero : log θ = 0)
    (hl : Presentation.Primitive (fun z : L => log (θ + f z))) :
    Presentation.Primitive (fun i : U => log (θ + f (A.u i))) := by
  classical
  intro r hr
  exact hl r fun z => by
    by_cases hz : z = 0
    · simp [hz,hzero]
    obtain ⟨⟨b,i⟩,hi⟩ := hA.param.surjective (Units.mk0 z hz)
    have he : A.e b.val * A.u i = z := congrArg Units.val hi
    dsimp only at hr ⊢
    rw [← he, hd.scale, mul_assoc, hr, mul_zero]

/-- No unproved generation hypothesis is needed on the subfield component
where the Kummer relation matrix will actually be used. -/
theorem circle_primitive [NeZero m] {U : Type*} [CommGroup U] [Fintype U]
    (p : Parameters a s q b j) (hF : Fintype.card F = s)
    {A : Circle I L U q} (hA : Polar A)
    {f : L →+* K} (t : Pair q θ (f ω))
    (hm : m ∣ small s b) (hc : m.Coprime (q^2-1))
    {c : Iˣ} {χ : I →*₀ ZMod m} {ε : ZMod m} {log : K → ZMod m}
    (hd : LogData A c χ ε f θ log) (hzero : log θ = 0)
    {g : K} (hg : g^m = 1)
    (hv : ∀ z : L, g ^ (log (θ + f z)).val = (θ + f z)^(big q / m)) :
    Presentation.Primitive (fun i : U => log (θ + f (A.u i))) :=
  primitive_restrict hA hd hzero <|
    linear_primitive p hF hA.f_card hA.k_card A.e f t hm hc hg hv

/-- For the small-prime part, work directly with the shifts of β.
No coprimality assumption on the index is then needed. -/
theorem shift_primitive [NeZero m] (p : Parameters a s q b j)
    (hF : Fintype.card F = s) (hI : Fintype.card I = q)
    (e : I →+* K) {ω' : K} (t : Pair q θ ω') (hm : m ∣ small s b)
    {g : K} (hg : g^m = 1) {v : I → ZMod m}
    (hv : ∀ y : I, g ^ (v y).val = (beta q j θ ω' + e y)^(small s b / m)) :
    Presentation.Primitive v := by
  intro r hr
  have he : small s b ∣ small s b / m * r := by
    apply shift_annihilator p hF hI e t
    intro y
    have hd : m ∣ (v y).val*r := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, hr])
    rw [pow_mul, ← hv, ← pow_mul]
    obtain ⟨w, hw⟩ := hd
    rw [hw, pow_mul, hg, one_pow]
  have h := Nat.mul_dvd_mul_left m he
  rw [← Nat.mul_assoc m, Nat.mul_div_cancel' hm,Nat.mul_comm m] at h
  exact Nat.dvd_of_mul_dvd_mul_left p.small_pos h

end BinaryKummer.Family
