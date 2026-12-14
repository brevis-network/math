import BinaryCircle.PlaneExtract

/-!
# Extending the coefficient field of a plane section

All four homogeneous jet coefficients commute with scalar extension.
Consequently the signed minors computed from three constraints, the
vanishing orders they certify, and the projective multiplicities can
be compared directly with those over a geometric field.
-/

namespace BinaryCircle.Plane

variable {J L : Type*} [Field J] [Field L] {q : ℕ}

theorem frob_map (ρ : J →+* L) (q : ℕ) (x : Option J) :
    frob q (Option.map ρ x) = Option.map ρ (frob q x) := by
  cases x <;> simp [frob]

namespace Raw

variable (B : Raw J) (ρ : J →+* L)

def map : Raw L := ⟨ρ B.e, ρ B.t, ρ B.u, ρ B.f⟩

theorem map_nonzero : (B.map ρ).Nonzero ↔ B.Nonzero := by
  simp only [map, Nonzero, ne_eq, map_eq_zero_iff _ ρ.injective]

theorem map_eval (x y : Option J) :
    (B.map ρ).eval (Option.map ρ x) (Option.map ρ y) = ρ (B.eval x y) := by
  cases x <;> cases y <;> simp [map, eval]

theorem map_disc : (B.map ρ).disc = ρ B.disc := by
  simp [map, disc]

theorem map_star (q : ℕ) : (B.map ρ).star q = (B.star q).map ρ := by
  simp [map, star]

theorem map_scale (c : J) : (B.scale c).map ρ = (B.map ρ).scale (ρ c) := by
  simp [map, scale]

theorem map_compatible (h : B.Compatible q) : (B.map ρ).Compatible q := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨ρ c, (map_ne_zero_iff _ ρ.injective).mpr hc,
    by rw [map_star, h, map_scale]⟩

theorem map_mult [DecidableEq J] [DecidableEq L] (q : ℕ) (x : Option J) :
    (B.map ρ).mult q (Option.map ρ x) = B.mult q x := by
  simp only [mult, frob_map, map_eval, map_disc, map_eq_zero_iff _ ρ.injective]

theorem fixed_map_spec [CharP J 2] [Fintype J] [DecidableEq J] [DecidableEq L]
    (hp : ∃ n, q = 2^n) (hJ : Fintype.card J = q^2)
    (hn : B.Nonzero) (hc : B.Compatible q) :
    let T := (B.fixed q).map ρ
    T.star q = T ∧ T.Nonzero ∧ ∀ x, B.mult q x = T.mult q (Option.map ρ x) := by
  dsimp only
  obtain ⟨c,hc',he⟩ := B.fixed_scale hc
  refine ⟨by rw [map_star, fixed_star _ hp hJ], ?_, fun x => ?_⟩
  · rw [map_nonzero, he]
    exact hn.scale hc'
  · rw [map_mult, he, scale_mult _ hc']

end Raw

theorem Form.raw_map_spec [Fintype J] [DecidableEq J] [DecidableEq L]
    (B : Form q J) (ρ : J →+* L) (hJ : Fintype.card J = q^2) :
    let T := B.raw.map ρ
    T.star q = T ∧ T.Nonzero ∧ ∀ x, B.mult x = T.mult q (Option.map ρ x) := by
  dsimp only
  refine ⟨?_, ?_, fun x => by rw [Raw.map_mult, B.raw_mult]⟩
  · rw [Raw.map_star]
    simp only [raw, Raw.star, B.e_fixed, B.f_fixed, pow_twice hJ]
  · rw [Raw.map_nonzero]
    rcases B.nz with he | ht | hf
    · exact Or.inl he
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr (Or.inr hf))

variable (ρ : J →+* L)

theorem signedMinor_map (r s t : Row J) (i : Fin 4) :
    ρ (signedMinor r s t i) = signedMinor (ρ ∘ r) (ρ ∘ s) (ρ ∘ t) i := by
  rw [signedMinor, map_mul, map_pow, map_neg, map_one, RingHom.map_det, signedMinor]
  congr 2
  ext j k
  fin_cases j <;> rfl

theorem cofactors_map (r s t : Row J) :
    (cofactors r s t).map ρ = cofactors (ρ ∘ r) (ρ ∘ s) (ρ ∘ t) := by
  simp only [cofactors, Raw.map, signedMinor_map]

theorem hit_map (B : Raw J) (r : Row J) :
    hit (B.map ρ) (ρ ∘ r) = ρ (hit B r) := by
  simp [hit, Raw.map]

namespace Jet

def map (u : Jet J) (ρ : J →+* L) : Jet L :=
  ⟨Prod.map ρ ρ u.value, Prod.map ρ ρ u.first, Prod.map ρ ρ u.second, Prod.map ρ ρ u.third⟩

theorem map_row (u v : Jet J) (n : ℕ) :
    row (u.map ρ) (v.map ρ) n = ρ ∘ row u v n := by
  match n with
  | 0 | 1 | 2 | 3 =>
    funext i
    fin_cases i <;> simp [row, map, segre]
  | _+4 =>
    funext i
    simp [row]

end Jet

namespace Covers

variable {G H : Type*}

/-- The map on points is injective and carries both jets to their
coefficientwise images. -/
structure BaseChange (D : Covers G J) (E : Covers H L) (ρ : J →+* L) (f : G → H) : Prop where
  inj : Function.Injective f
  left : ∀ P, E.left.jet (f P) = (D.left.jet P).map ρ
  right : ∀ P, E.right.jet (f P) = (D.right.jet P).map ρ

namespace BaseChange

variable {D : Covers G J} {E : Covers H L} {ρ : J →+* L} {f : G → H}
    (h : D.BaseChange E ρ f)

include h in
theorem map_row (P : G) (n : ℕ) : E.row (f P) n = ρ ∘ D.row P n := by
  rw [row, h.left, h.right, Jet.map_row]
  rfl

variable [DecidableEq G] [DecidableEq H]

include h in
theorem map_through (P Q R : G) :
    (D.through P Q R).map ρ = E.through (f P) (f Q) (f R) := by
  simp only [through, constraints, h.inj.eq_iff, h.map_row]
  split_ifs <;> exact cofactors_map _ _ _ _

include h in
theorem map_vanishes (B : Raw J) (S : Multiset G) :
    E.Vanishes (B.map ρ) (S.map f) ↔ D.Vanishes B S := by
  constructor
  · intro hv P n hn
    have he := hv (f P) n (by rwa [Multiset.count_map_eq_count' f S h.inj])
    rwa [h.map_row, hit_map, map_eq_zero_iff _ ρ.injective] at he
  · intro hv P n hn
    obtain ⟨Q,_,rfl⟩ := Multiset.mem_map.mp
      (Multiset.count_pos.mp (Nat.zero_lt_of_lt hn))
    rw [Multiset.count_map_eq_count' f S h.inj] at hn
    rw [h.map_row, hit_map, hv Q n hn, map_zero]

include h in
theorem through_mult [DecidableEq J] [DecidableEq L] (P Q R : G) (q : ℕ) (x : Option J) :
    (D.through P Q R).mult q x = (E.through (f P) (f Q) (f R)).mult q (Option.map ρ x) := by
  rw [← h.map_through, Raw.map_mult]

include h in
/-- It suffices to know existence of a plane over the larger field. -/
theorem descend_vanishes (P Q R U : G)
    (hex : ∃ B : Raw L, B.Nonzero ∧ E.Vanishes B (four (f P) (f Q) (f R) (f U))) :
    D.Vanishes (D.through P Q R) (four P Q R U) := by
  rw [← h.map_vanishes, h.map_through]
  simpa only [four, Multiset.map_cons, Multiset.map_singleton] using
    E.through_vanishes (f P) (f Q) (f R) (f U) hex

end BaseChange
end Covers
end BinaryCircle.Plane
