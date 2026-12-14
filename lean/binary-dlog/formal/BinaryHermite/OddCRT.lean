import BinaryHermite.OddHecke
import BinaryHecke.OddCertified

/-!
# Odd operator equations over the retained composite modulus

The rectangular equations are encoded by adjoining one scalar column
per operator. At each prime power, the scalar lift is chosen by Hensel
lifting. Geometry supplies integral incidence and reverse incidence
matrices with the prescribed reductions. The resulting CRT statement
concerns the original composite row system only. Its solver does not
need the prime factorization or the lifted matrices.
-/

namespace BinaryHermite.OddHecke

open Matrix BinaryHecke BinaryHecke.Parameters BinaryLog.Linear

universe u

variable {E F I R A : Type*} [CommRing R] [CommRing A]

section Encoding

variable [DecidableEq I]

/-- The scalar coefficient in row (i,e) is −h(e) at column i. -/
def equations (M : I → Matrix E F R) (h : E → R) : I × E → (F ⊕ I) → R :=
  fun j => Sum.elim (M j.1 j.2) (Pi.single j.1 (-h j.2))

variable [Fintype F] [Fintype I]

theorem equations_dot (M : I → Matrix E F R) (h : E → R) (v : F ⊕ I → R)
    (i : I) (e : E) :
    equations M h (i,e) ⬝ᵥ v = (M i *ᵥ (v ∘ Sum.inl)) e - v (.inr i) * h e := by
  rw [dotProduct,Fintype.sum_sum_type]
  change (M i e ⬝ᵥ (v ∘ Sum.inl)) + Pi.single i (-h e) ⬝ᵥ (v ∘ Sum.inr) = _
  rw [single_dotProduct,Function.comp_apply,neg_mul,mul_comm (h e),← sub_eq_add_neg]
  rfl

theorem equations_iff (M : I → Matrix E F R) (h : E → R) (v : F ⊕ I → R) :
    (∀ j, equations M h j ⬝ᵥ v = 0) ↔
      ∀ i, M i *ᵥ (v ∘ Sum.inl) = v (.inr i) • h := by
  constructor
  · intro hv i
    funext e
    exact sub_eq_zero.mp ((equations_dot M h v i e).symm.trans (hv (i,e)))
  · rintro hv ⟨i,e⟩
    rw [equations_dot,hv,Pi.smul_apply,smul_eq_mul,sub_self]

end Encoding

/-- Reduction of rectangular equations commutes with evaluation. -/
theorem reduce_rows [Fintype F] (ρ : R →+* A) {M : I → Matrix E F R}
    {h : E → R} {x : F → R} {v : I → R}
    (hx : ∀ i, M i *ᵥ x = v i • h) :
    ∀ i, (M i).map ρ *ᵥ (ρ ∘ x) = (ρ ∘ v) i • (ρ ∘ h) := by
  intro i
  funext e
  rw [← RingHom.map_mulVec,hx,Pi.smul_apply,smul_eq_mul,map_mul]
  rfl

variable {n a q d C L p e : ℕ} [DecidableEq E] [Fintype E]

/-- A geometric model realizing the reduced rows at one prime power.
The scalar root is an argument, not part of the input to the solver. -/
structure Lift (q C : ℕ) [Fact p.Prime] (hd : p^e ∣ L) (r : ℤ_[p]ˣ)
    (M : I → Matrix E F (ZMod L)) (h : E → ZMod L) where
  Γ : Type u
  X : Type u
  H : Type u
  [addΓ : AddCommGroup Γ]
  [finΓ : Fintype Γ]
  [decΓ : DecidableEq Γ]
  [finX : Fintype X]
  [decX : DecidableEq X]
  [finH : Fintype H]
  size : Fintype.card Γ ≤ q^C
  flags : Flags Γ X E H q r
  integral : I → Matrix E F ℤ_[p]
  rows : Rows flags integral
  matrix : ∀ i, (integral i).map (PadicInt.toZModPow e) =
    (M i).map (ZMod.castHom hd (ZMod (p^e)))
  old : PadicInt.toZModPow e ∘ flags.old = ZMod.castHom hd (ZMod (p^e)) ∘ h

attribute [instance] Lift.addΓ Lift.finΓ Lift.decΓ Lift.finX Lift.decX Lift.finH

/-- The lifts need only be supplied for the exact powers in the
retained modulus. -/
def HasLifts (_s : Scalars n a q d C)
    (M : I → Matrix E F (ZMod (remaining n q C))) (h : E → ZMod (remaining n q C)) : Prop :=
  ∀ ℓ : (remaining n q C).primeFactors,
    let _ : Fact (ℓ:ℕ).Prime := ⟨CRT.prime ℓ⟩
    ∀ r : ℤ_[(ℓ:ℕ)]ˣ, r^d = 1 →
      PadicInt.toZModPow ((remaining n q C).factorization (ℓ:ℕ)) r.val =
        (2 : ZMod (CRT.modN ℓ))^a →
      Nonempty (Lift.{u} q C (Nat.ordProj_dvd (remaining n q C) (ℓ:ℕ)) r M h)

variable [Fintype F] {s : Scalars n a q d C}
  {M : I → Matrix E F (ZMod (remaining n q C))} {h : E → ZMod (remaining n q C)}

/-- Projected minor vanishing for the original composite modulus. -/
theorem HasLifts.cross (H : HasLifts s M h)
    {x y : F → ZMod (remaining n q C)} {α β : I → ZMod (remaining n q C)}
    (hx : ∀ i, M i *ᵥ x = α i • h) (hy : ∀ i, M i *ᵥ y = β i • h) :
    OddPairing.Cross α β := by
  let _ : NeZero (remaining n q C) := ⟨s.remaining_pos.ne'⟩
  apply OddPairing.crt_cross
  intro ℓ
  let _ : Fact (ℓ:ℕ).Prime := ⟨CRT.prime ℓ⟩
  have hd : CRT.modN ℓ ∣ remaining n q C := Nat.ordProj_dvd _ _
  obtain ⟨r,⟨hr,hr'⟩,_⟩ := s.padic_root (CRT.exp_pos ℓ) hd
  obtain ⟨D⟩ := H ℓ r hr hr'
  apply D.rows.cross s (CRT.exp_pos ℓ) hd (s.prime_power ℓ).2 hr hr' D.size
    (x:=CRT.red ℓ ∘ x) (y:=CRT.red ℓ ∘ y)
  · intro i
    rw [D.matrix,D.old]
    exact reduce_rows (CRT.red ℓ) hx i
  · intro i
    rw [D.matrix,D.old]
    exact reduce_rows (CRT.red ℓ) hy i

/-- The interface expected by the factorization-free projected solver. -/
theorem HasLifts.compatible [DecidableEq I] [Fintype I] (H : HasLifts s M h) :
    OddCertified.Compatible (equations M h) := by
  intro x y hx hy
  exact H.cross ((equations_iff M h x).mp hx) ((equations_iff M h y).mp hy)

end BinaryHermite.OddHecke
