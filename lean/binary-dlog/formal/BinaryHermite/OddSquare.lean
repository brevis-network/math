import BinaryHermite.OddRectangle
import BinaryHecke.OddCertified

/-!
# Direct comparison over the square of the composite modulus

The comparison takes place in Z/(L²), reducing once to Z/L.
Every pairing of two error terms is zero. For a self-pairing equal
to L times a unit, a vanished product of a minor and this norm gives
the original minor modulo L. No prime factorization occurs even
in the proof of this comparison.
-/

namespace BinaryHermite.OddHecke

open Matrix BinaryHecke BinaryHecke.Old BinaryLog.Linear

section Square

variable {R A V W I : Type*} [CommRing R] [CommRing A] [AddCommGroup V]
  [Module R V] [AddCommGroup W] [Module R W]

/-- The comparison works over any square-zero thickening in which
the annihilator of the chosen generator is the reduction kernel. -/
theorem square_cross {B : LinearMap.BilinForm R W} {T : I → V →ₗ[R] W}
    {h : W} {m : R} (H : OddRows.Hyp B T h m)
    (ρ : R →+* A) (hsq : m*m = 0) (hann : ∀ t, t*m = 0 ↔ ρ t = 0)
    {x y : V} {d d' : I → R} (hx : OddRows.Approx T h m x d) (hy : OddRows.Approx T h m y d') :
    OddPairing.Cross (ρ ∘ d) (ρ ∘ d') := by
  have herr (i j : I) : B (T i x - d i • h) (T j y - d' j • h) = 0 := by
    obtain ⟨a,ha⟩ := hx i
    obtain ⟨b,hb⟩ := hy j
    rw [ha,hb,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,hsq,zero_mul]
  obtain ⟨v,hv,hval⟩ := H.norm
  intro i j
  have hm := OddPairing.minor_identity (B:=B) (h:=h) (fun i => T i x)
    (fun j => T j y) d d' (fun i => H.left i x) (fun j => H.right j y)
    (fun i j => H.mixed i j x y) i j
  rw [herr,herr,sub_self,hval,← mul_assoc] at hm
  have hr := (hann _).mp (hv.mul_left_eq_zero.mp hm.symm)
  rwa [map_sub,map_mul,map_mul,sub_eq_zero] at hr

end Square

section Modulus

variable (L : ℕ)

/-- The natural reduction from the square modulus. -/
def reduce : ZMod (L^2) →+* ZMod L :=
  ZMod.castHom (dvd_pow_self L (by decide : 2 ≠ 0)) (ZMod L)

theorem reduce_surjective : Function.Surjective (reduce L) :=
  ZMod.castHom_surjective _

theorem square_zero : (L:ZMod (L^2)) * L = 0 := by
  rw [← sq,← Nat.cast_pow,ZMod.natCast_self]

variable [NeZero L]

theorem reduce_kernel (x : ZMod (L^2)) : reduce L x = 0 ↔ (L:ZMod (L^2)) ∣ x := by
  constructor
  · intro h
    rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff] at h
    obtain ⟨a,ha⟩ := h
    exact ⟨a,by rw [← ZMod.natCast_zmod_val x,ha,Nat.cast_mul]⟩
  · rintro ⟨a,rfl⟩
    rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]

theorem annihilator (x : ZMod (L^2)) : x * (L:ZMod (L^2)) = 0 ↔ reduce L x = 0 := by
  rw [← ZMod.natCast_zmod_val x,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,
    map_natCast,ZMod.natCast_eq_zero_iff]
  generalize x.val = t
  rw [sq]
  exact Nat.mul_dvd_mul_iff_right (NeZero.pos L)

omit [NeZero L] in
theorem modulus_ne (hL : 1 < L) : (L:ZMod (L^2)) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff,sq]
  have hlt : L < L*L := by nlinarith
  exact fun h => hlt.not_ge
    (Nat.le_of_dvd (by omega) h)

end Modulus

section Rows

variable {E F I : Type*} [Fintype F] {L : ℕ} [NeZero L]

/-- Comparison of any two solutions of the reduced rectangular equations. -/
theorem cross_rows {M : I → Matrix E F (ZMod (L^2))} {h : E → ZMod (L^2)}
    {B : LinearMap.BilinForm (ZMod (L^2)) (E → ZMod (L^2))}
    (H : OddRows.Hyp B (fun i => (M i).mulVecLin) h (L:ZMod (L^2)))
    {x y : F → ZMod L} {d d' : I → ZMod L}
    (hx : ∀ i, (M i).map (reduce L) *ᵥ x = d i • (reduce L ∘ h))
    (hy : ∀ i, (M i).map (reduce L) *ᵥ y = d' i • (reduce L ∘ h)) :
    OddPairing.Cross d d' := by
  obtain ⟨v,a,_,ha,hv⟩ := OddRows.lift_rows (reduce L) (reduce_surjective L) (reduce_kernel L) hx
  obtain ⟨w,b,_,hb,hw⟩ := OddRows.lift_rows (reduce L) (reduce_surjective L) (reduce_kernel L) hy
  intro i j
  rw [← ha,← hb]
  exact square_cross H (reduce L) (square_zero L) (annihilator L) hv hw i j

end Rows
section Comparison

variable {Γ X E H F I J Y : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype H] [Fintype F]
  {L q : ℕ} {u : (ZMod (L^2))ˣ}

/-- The extra precision supplied by the single Newton step. The
cardinality and small scalar hypotheses are exactly those used in
the finite norm calculation. -/
structure Precision (Γ : Type*) [Fintype Γ] (L q : ℕ) (u : (ZMod (L^2))ˣ) : Prop where
  large : 1 < L
  two : IsUnit (2 : ZMod (L^2))
  cardinal : IsUnit (q : ZMod (L^2))
  minus : IsUnit ((q : ZMod (L^2))-1)
  points : IsUnit (Fintype.card Γ : ZMod (L^2))
  fourth : IsUnit (u.val^4 - 1)
  first : ∃ v : ZMod (L^2), IsUnit v ∧ (q : ZMod (L^2))-u.val^2 = (L:ZMod (L^2))*v
  second : IsUnit ((q : ZMod (L^2)) - (u⁻¹).val^2)

/-- The old vector has norm exactly L times a unit over Z/(L²). -/
theorem Flags.square_norm (P : Flags Γ X E H q u) (S : Precision Γ L q u) :
    ∃ v : ZMod (L^2), IsUnit v ∧ weighted P.w P.old P.old = (L:ZMod (L^2))*v := by
  obtain ⟨a,ha,he⟩ := S.first
  have hB := P.data.norm_unit S.cardinal S.minus S.two S.fourth S.points
  refine ⟨2 * a * ((q:ZMod (L^2)) - (u⁻¹).val^2) * weighted P.data.b P.data.F P.data.F,
    ((S.two.mul ha).mul S.second).mul hB,?_⟩
  rw [P.self_formula,Parameters.eigen,Nat.mul_one,raising_factor,he]
  ring

/-- A positive power of L is not required as an additional input. -/
theorem Rows.square_hyp {P : Flags Γ X E H q u} {M : I → Matrix E F (ZMod (L^2))}
    (D : Rows P M) (S : Precision Γ L q u) :
    OddRows.Hyp (weighted P.w) (fun i => (M i).mulVecLin) P.old (L:ZMod (L^2)) :=
  D.hyp_of_norm (modulus_ne L S.large) (P.square_norm S)

/-- Any two columns arising from the even row equations are comparable. -/
theorem Rows.square_cross {P : Flags Γ X E H q u} {M : I → Matrix E F (ZMod (L^2))}
    (D : Rows P M) (S : Precision Γ L q u)
    {x y : F → ZMod L} {d d' : I → ZMod L}
    (hx : ∀ i, (M i).map (reduce L) *ᵥ x = d i • (reduce L ∘ P.old))
    (hy : ∀ i, (M i).map (reduce L) *ᵥ y = d' i • (reduce L ∘ P.old)) :
    OddPairing.Cross d d' := by
  let _ : NeZero L := ⟨(Nat.zero_lt_of_lt S.large).ne'⟩
  exact cross_rows (D.square_hyp S) hx hy

variable [Fintype I] [Fintype Y]

/-- The geometric bridge from the computed matrix to the odd rows.
Only existence of the flagged values x is required. The auxiliary
columns Y of the actual solver need not be indexed by bundles. -/
def RepresentsRows (M : I → Matrix E F (ZMod (L^2))) (h : E → ZMod (L^2))
    (A : J → Vec L (Y ⊕ I)) : Prop :=
  ∀ z : Vec L (Y ⊕ I), (∀ j, A j ⬝ᵥ z = 0) →
    ∃ x : F → ZMod L, ∀ i, (M i).map (reduce L) *ᵥ x = z (.inr i) • (reduce L ∘ h)

/-- The comparison interface for the projected solver. The geometric
lift, rows, and reverse rows occur only in the proof. -/
theorem Rows.square_compatible {P : Flags Γ X E H q u} {M : I → Matrix E F (ZMod (L^2))}
    (D : Rows P M) (S : Precision Γ L q u)
    {A : J → Vec L (Y ⊕ I)} (H : RepresentsRows M P.old A) :
    OddCertified.Compatible A := by
  intro z z' hz hz'
  obtain ⟨x,hx⟩ := H z hz
  obtain ⟨y,hy⟩ := H z' hz'
  exact D.square_cross S hx hy

end Comparison
end BinaryHermite.OddHecke
