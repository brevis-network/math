import BinaryCircle.FlagFrames

/-!
# Automorphism orders from degree-zero endomorphism spaces

For the nonsplit self-extension only two facts about the endomorphism
algebra are needed. It has dimension two and the composition of its
quotient with the inclusion is a nonzero square-zero element. This
suffices to count the units, with no commutativity assumption on the
algebra. In the other two cases the endomorphisms are the split matrix
algebra and a quadratic field, respectively.
-/

noncomputable section

namespace BinaryCircle

namespace Endomorphisms

variable {k A : Type*} [Field k] [Fintype k] [Ring A] [Algebra k A]

def coordinates (N : A) (p : k × k) : A :=
  algebraMap k A p.1 + p.2 • N

omit [Fintype k] in
theorem coordinate_injective {N : A} (hn : N ≠ 0) (hz : N^2 = 0) :
    Function.Injective (coordinates (k:=k) N) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  change algebraMap k A a + b • N = algebraMap k A c + d • N at he
  have h := congrArg (fun x => x * N) he
  simp only [add_mul,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
    ← pow_two,hz,smul_zero,add_zero] at h
  have hac : a = c := smul_left_injective k hn h
  subst c
  exact Prod.ext rfl (smul_left_injective k hn (add_left_cancel he))

omit [Fintype k] in
theorem coordinate_unit {N : A} (hn : N ≠ 0) (hz : N^2 = 0) (a b : k) :
    IsUnit (coordinates N (a,b)) ↔ IsUnit a := by
  have hi : IsNilpotent N := ⟨2,hz⟩
  let _ : Nontrivial A := ⟨N,0,hn⟩
  change IsUnit (algebraMap k A a + b • N) ↔ _
  constructor
  · intro h
    apply isUnit_iff_ne_zero.mpr
    intro ha
    rw [ha,map_zero,zero_add] at h
    exact (hi.smul b).not_isUnit h
  · intro h
    exact (hi.smul b).isUnit_add_left_of_commute (h.map (algebraMap k A))
      (Algebra.commutes a _).symm

/-- All elements of the two-dimensional space occur once. -/
theorem coordinate_bijective {N : A} (hn : N ≠ 0) (hz : N^2 = 0)
    (hd : Module.finrank k A = 2) :
    Function.Bijective (coordinates (k:=k) N) := by
  let _ := Module.finite_of_finrank_pos (show 0 < Module.finrank k A by omega)
  let _ := Module.finite_of_finite k (M:=A)
  let _ : Fintype A := Fintype.ofFinite _
  rw [Fintype.bijective_iff_injective_and_card,Fintype.card_prod,
    Module.card_eq_pow_finrank (K:=k) (V:=A),hd,pow_two]
  exact ⟨coordinate_injective hn hz,rfl⟩

def selfExtensionUnits {N : A} (hn : N ≠ 0) (hz : N^2 = 0)
    (hd : Module.finrank k A = 2) : (kˣ × k) ≃ Aˣ := by
  let f : kˣ × k → Aˣ := fun x =>
    ((coordinate_unit hn hz x.1.val x.2).mpr x.1.isUnit).unit
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro p r he
    have eq : coordinates N (p.1.val,p.2) = coordinates N (r.1.val,r.2) :=
      congrArg Units.val he
    have he' := coordinate_injective hn hz eq
    have h₂ := congrArg Prod.snd he'
    exact Prod.ext (Units.ext (congrArg Prod.fst he')) h₂
  · intro u
    obtain ⟨⟨a,b⟩,he⟩ := (coordinate_bijective hn hz hd).2 u.val
    have hu : IsUnit a := (coordinate_unit hn hz a b).mp (he.symm ▸ u.isUnit)
    exact ⟨⟨hu.unit,b⟩,Units.ext he⟩

theorem jordan_order {q : ℕ} (hk : Fintype.card k = q)
    {N : A} (hn : N ≠ 0) (hz : N^2 = 0) (hd : Module.finrank k A = 2) :
    Nat.card Aˣ = q*(q-1) := by
  rw [← Nat.card_congr (selfExtensionUnits hn hz hd),Nat.card_prod,Nat.card_units,
    Nat.card_eq_fintype_card,hk,Nat.mul_comm]

theorem split_order {q : ℕ} (hk : Fintype.card k = q) :
    Nat.card (Matrix (Fin 2) (Fin 2) k)ˣ = q*(q-1)*(q^2-1) := by
  have hq : 0 < q := hk ▸ Fintype.card_pos
  apply Nat.cast_injective (R:=ℤ)
  rw [BinaryHermite.Square.card_gl_two ℤ hk,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hq,
    Nat.cast_sub (show 1 ≤ q^2 from Nat.pow_pos hq),Nat.cast_one,Nat.cast_pow]

theorem pair_order {q : ℕ} {K : Type*} [Field K] [Algebra k K]
    (hk : Fintype.card k = q) (hd : Module.finrank k K = 2) :
    Nat.card Kˣ = q^2-1 := by
  let _ := Module.finite_of_finrank_pos (show 0 < Module.finrank k K by omega)
  rw [Nat.card_units,Module.natCard_eq_pow_finrank (K:=k),hd,Nat.card_eq_fintype_card,hk]

end Endomorphisms

namespace FlagFrames

open MulAction

variable {G Z X U V k : Type*} [Group G] [MulAction G Z] [MulAction G X]
  [Field k] [Fintype k] {q : ℕ} (P : FlagFrames G Z X U V) {x : X} {v : V}

/-- Stabilizers of any representative can be read off from the units
of its endomorphism algebra. -/
theorem order_of_end {A : Type*} [Monoid A] (hx : P.vertex x = v)
    (e : stabilizer G x ≃ Aˣ) : P.aut v = Nat.card Aˣ := by
  rw [← hx,P.aut_vertex,Nat.card_congr e]

theorem split_order (hk : Fintype.card k = q) (hx : P.vertex x = v)
    (e : stabilizer G x ≃ (Matrix (Fin 2) (Fin 2) k)ˣ) :
    P.aut v = q*(q-1)*(q^2-1) :=
  (P.order_of_end hx e).trans (Endomorphisms.split_order hk)

theorem jordan_order {A : Type*} [Ring A] [Algebra k A]
    (hk : Fintype.card k = q) (hx : P.vertex x = v) (e : stabilizer G x ≃ Aˣ)
    {N : A} (hn : N ≠ 0) (hz : N^2 = 0) (hd : Module.finrank k A = 2) :
    P.aut v = q*(q-1) :=
  (P.order_of_end hx e).trans (Endomorphisms.jordan_order hk hn hz hd)

theorem pair_order {K : Type*} [Field K] [Algebra k K]
    (hk : Fintype.card k = q) (hx : P.vertex x = v) (e : stabilizer G x ≃ Kˣ)
    (hd : Module.finrank k K = 2) : P.aut v = q^2-1 :=
  (P.order_of_end hx e).trans (Endomorphisms.pair_order hk hd)

end FlagFrames
end BinaryCircle
