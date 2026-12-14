import BinaryCircle.CoverGeometry

/-!
# Nonvanishing of the two sections along the Lang fiber

A nonzero bilinear equation invariant up to scale under conjugation
and interchange has only quadratic roots on the Frobenius graph.
The argument works over the ambient geometric field and also covers
a degenerate equation. It applies separately to the coefficient
conjugate, before taking a norm.
-/

namespace BinaryCircle.Plane.Raw

variable {L : Type*} [Field L] {q : ℕ} {B : Raw L}

private theorem affine_zero {a b x y : L} (hn : x ≠ y)
    (hx : a*x+b = 0) (hy : a*y+b = 0) : a = 0 ∧ b = 0 := by
  have he : a*(x-y) = 0 := by
    rw [mul_sub,show a*x = a*y from add_right_cancel (hx.trans hy.symm),sub_self]
  have ha := (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hn)
  rw [ha,zero_mul,zero_add] at hx
  exact ⟨ha,hx⟩

private theorem two_zeros {x y z : L} (hn : x ≠ y)
    (hx : B.eval (some x) (some z) = 0) (hy : B.eval (some y) (some z) = 0) :
    B.e*z + B.t = 0 ∧ B.u*z + B.f = 0 := by
  have he (w : L) :
      (B.e*z+B.t)*w+(B.u*z+B.f) = B.eval (some w) (some z) := by
    rw [eval]
    ring
  exact affine_zero hn ((he _).trans hx) ((he _).trans hy)

variable [CharP L 2]

theorem compatible_zero (hp : ∃ n : ℕ, q = 2^n) (hc : B.Compatible q) {x y : L}
    (he : B.eval (some x) (some y) = 0) : B.eval (some (y^q)) (some (x^q)) = 0 := by
  obtain ⟨c,hc,h⟩ := hc
  have hq : q ≠ 0 := by obtain ⟨n,rfl⟩ := hp; exact pow_ne_zero _ (by decide)
  have hs := B.star_eval hp (some x) (some y)
  rw [h,scale_eval,he,zero_pow hq] at hs
  exact (mul_eq_zero.mp hs).resolve_left hc

/-- A nonquadratic root would give two different vertical lines on
which the bilinear form vanishes identically. -/
theorem quadratic_of_graph_zero (hp : ∃ n : ℕ, q = 2^n) (hc : B.Compatible q)
    (hb : B.Nonzero) {x : L} (he : B.eval (some x) (some (x^q)) = 0) :
    (x^q)^q = x := by
  have hi : Function.Injective (fun z : L => z^q) := by
    intro s t h
    have hz : (s+t)^q = 0 := by
      rw [Plane.add_pow hp,show s^q = t^q from h,CharTwo.add_self_eq_zero]
    exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  by_contra hn
  have h₁ := compatible_zero hp hc he
  have h₂ := compatible_zero hp hc h₁
  have h₃ := compatible_zero hp hc h₂
  have hv := two_zeros hn h₁ he
  have hw := two_zeros (hi.ne (hi.ne hn)) h₃ h₂
  obtain ⟨he,ht⟩ := affine_zero (hi.ne hn) hw.1 hv.1
  obtain ⟨hu,hf⟩ := affine_zero (hi.ne hn) hw.2 hv.2
  exact hb.elim (· he) (fun h => h.elim (· ht) (fun h => h.elim (· hu) (· hf)))

end BinaryCircle.Plane.Raw

namespace BinaryCircle.Weight

variable {L : Type*} [Field L] {q : ℕ} {B : Plane.Raw L}

theorem rawBar_compatible (hc : B.Compatible q) : (rawBar q B).Compatible q := by
  obtain ⟨c,hc,h⟩ := hc
  refine ⟨c^q,pow_ne_zero _ hc,?_⟩
  calc
    _ = rawBar q (B.star q) := rfl
    _ = _ := by rw [h]; ext <;> simp only [rawBar,Plane.Raw.scale,mul_pow]

theorem rawBar_nonzero (q : ℕ) (hb : B.Nonzero) : (rawBar q B).Nonzero :=
  hb.imp (pow_ne_zero q) (Or.imp (pow_ne_zero q) (Or.imp (pow_ne_zero q) (pow_ne_zero q)))

namespace DoubleCover

variable {T Γ X I R E₁ : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [AddCommGroup E₁] {D : Data T Γ X I R} {u : Rˣ}
  {emb : Γ →+ E₁} {π₁ : E₁ →+ E₁}
  (P : DoubleCover D emb π₁ L q)

theorem nonquadratic (h : D.Valid q u) (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t))
    (j : Bool) (Y : E₁) (hy : π₁ (π₁ (π₁ (π₁ Y))) ≠ Y) :
    Plane.frob q (Plane.frob q (P.proj j Y)) ≠ P.proj j Y := by
  intro he
  rw [← P.frob,← P.frob,eq_comm,P.fiber_iff] at he
  apply hy
  rcases he with he|he
  · rw [he,he]
  · rw [he,map_sub,P.branch_fixed h hfr,map_sub,P.branch_fixed h hfr,he,sub_sub_cancel]

variable [CharP L 2]

theorem graph_ne (h : D.Valid q u) (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t))
    (j : Bool) (Y : E₁) (hy : π₁ (π₁ (π₁ (π₁ Y))) ≠ Y)
    (hp : ∃ n : ℕ, q = 2^n) (hc : B.Compatible q) (hb : B.Nonzero) :
    B.eval (P.proj j Y) (Plane.frob q (P.proj j Y)) ≠ 0 := by
  intro he
  apply P.nonquadratic h hfr j Y hy
  cases hx : P.proj j Y with
  | none => rfl
  | some x =>
    rw [hx] at he
    exact congrArg some (Plane.Raw.quadratic_of_graph_zero hp hc hb he)

/-- Both functions and both coefficient conjugates are invertible
at each lift. The values lie in the ambient field. -/
theorem restrictions_ne (h : D.Valid q u) (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t))
    (j : Bool) (Y : E₁) (hy : π₁ (π₁ (π₁ (π₁ Y))) ≠ Y) (hs : π₁ Y = Y + emb D.A)
    (hp : ∃ n : ℕ, q = 2^n) (hc : B.Compatible q) (hb : B.Nonzero) :
    B.eval (P.proj j Y) (Plane.frob q (P.proj j Y)) ≠ 0 ∧
    (rawBar q B).eval (P.proj j Y) (Plane.frob q (P.proj j Y)) ≠ 0 ∧
    B.eval (P.proj j Y) (P.proj j (Y+emb D.A)) ≠ 0 ∧
    (rawBar q B).eval (P.proj j Y) (P.proj j (Y+emb D.A)) ≠ 0 := by
  have ha := P.graph_ne h hfr j Y hy hp hc hb
  have hb' := P.graph_ne h hfr j Y hy hp (rawBar_compatible hc) (rawBar_nonzero q hb)
  rw [← hs,P.frob]
  exact ⟨ha,hb',ha,hb'⟩

end DoubleCover

end BinaryCircle.Weight
