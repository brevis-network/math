import BinaryHecke.Anti
import BinaryHecke.Weierstrass
import BinaryHecke.Normalize
import BinaryHecke.OrbitSelect
import BinaryHecke.Parameters
import BinaryLog.Trial
import BinaryKummer.Projection
import BinaryKummer.FamilyModel

/-!
# From a single anti-rational log table to arbitrary inputs

The plan consists of points on one affine line and the quadratic
decoder. It can be selected before the input elements and independently
of the anti-rational log table. The table may use any common unit
multiple of the projected coordinates. Its correctness witness, the
ambient logarithm, is not an argument to the solver.

The hypotheses concerning the elliptic curve and the supplied table
are explicit. This reduction does not establish them.
-/

namespace BinaryHecke.Finish

open BinaryLog BinaryKummer Parameters

variable {n a s q N C : ℕ}

/-- The factor of the input order supported on small primes. -/
def smooth (n q C : ℕ) := (2^n-1)/remaining n q C

/-- Exponent for the norm to the input field. -/
def norm (n q N : ℕ) := (q^N-1)/(2^n-1)

theorem smooth_mul (n q C : ℕ) : smooth n q C * remaining n q C = 2^n-1 :=
  Nat.div_mul_cancel (Good.remaining_dvd n q C)

theorem smooth_pos (p : Good n a s q N C) : 0 < smooth n q C :=
  Nat.pos_of_mul_pos_right ((smooth_mul n q C).symm ▸ p.M_pos)

theorem norm_mul (p : Good n a s q N C) : norm n q N * (2^n-1) = q^N-1 :=
  Nat.div_mul_cancel p.group_dvd

theorem norm_pos (p : Good n a s q N C) : 0 < norm n q N :=
  Nat.pos_of_mul_pos_right ((norm_mul p).symm ▸ p.full_order_pos)

/-- Relate the projection witness to the two independent stages. -/
theorem projection_power (p : Good n a s q N C) :
    (q^N-1)/remaining n q C = norm n q N * smooth n q C := by
  apply Nat.div_eq_of_eq_mul_left p.remaining_pos
  rw [Nat.mul_assoc,smooth_mul,norm_mul p]

def factors (p : Good n a s q N C) : PrimePower.Factors (smooth n q C) :=
  PrimePower.fromBound (q^C) (smooth_pos p) (fun _ hp => p.small_prime hp)

variable {F I E K : Type*} [Field F] [Field I] [AddCommGroup E] [Field K]

/-- Data used by the solver, fixed independently of the log coordinates. -/
structure Plan (a N : ℕ) (F I E K : Type*) [Field F] [Field I] [Field K] where
  decoder : Pipeline.Data a (8*N) F I K
  V : I → E

variable [Fintype I] {A H : K} {D : Elliptic.Data q N E K}
  {T : Plan a N F I E K}

/-- The parameter H is the square root of the constant curve coefficient. -/
structure Valid (s : ℕ) (D : Elliptic.Data q N E K) (H : K) (T : Plan a N F I E K) : Prop where
  sound : Pipeline.Sound s T.decoder
  moves : H^(s^4) ≠ H
  line : ∃ c : K, T.decoder.α = (D.alpha/Orbit.scalar s H+c)⁻¹ ∧
    ∀ i, T.V i ≠ 0 ∧ D.π (T.V i) = -T.V i ∧
      D.x (T.V i) = Orbit.scalar s H * (T.decoder.e i + c)

/-- Correctness of the supplied logarithms up to a common unit.
The zero point and points outside the anti-rational set are unconstrained. -/
def Relative (D : Elliptic.Data q N E K) {L : ℕ}
    (W : Projection K (q^N-1) L) (log : E → ZMod L) : Prop :=
  ∃ t : ZMod L, IsUnit t ∧
    ∀ v, v ≠ 0 → D.π v = -v → log v = t * W.log (D.alpha + D.x v)

variable [Fintype K] [CharP K 2] [Fintype F]

omit [CharP K 2] in
theorem projection_exists (p : Good n a s q N C) (hK : Fintype.card K = q^N) :
    Nonempty (Projection K (q^N-1) (remaining n q C)) :=
  Projection.exists_of_card (by rw [hK]) p.full_order_dvd

/-- The affine shift, sample points and decoder are selected together. -/
theorem exists_plan (p : Good n a s q N C) (D : Elliptic.Data q N E K)
    (hcurve : Anti.Curve D A H) (hA : A^q=A) (hH : H^q=H) (hmv : H^(s^4) ≠ H)
    (hF : Fintype.card F = s) (hI : Fintype.card I = s^2)
    (hK : Fintype.card K = q^N) (e : I →+* K) :
    ∃ T : Plan a N F I E K, Valid s D H T := by
  have hq := p.q_eq
  subst q
  have hsize : 256*(8*N)^2 ≤ s := by rw [p.N_eq,← Nat.mul_assoc]; exact p.lower
  have hk : Fintype.card K=s^(8*N) := by rw [pow_mul,hK]
  obtain ⟨c,hc,hc₂,ht⟩ := Orbit.choose_shift_finite p.s_eq
    (by have := p.s_large; omega) p.N_pos hk hA
  obtain ⟨V,hV⟩ := Anti.lift_line D hcurve p.s_eq hH hmv hc hc₂ ht hI e
  obtain ⟨G,hG,hα,he⟩ := Orbit.exists_sound p.s_eq p.N_even p.N_pos hsize
    hF hI e hH hmv hc D.period D.full
  refine ⟨⟨G,V⟩,hG,hmv,c,hα,?_⟩
  dsimp only
  rw [he]
  exact hV

variable [DecidableEq I] [DecidableEq K]

/-- Compute the unknown small component, join it to the given table
and apply the decoder in the ambient field. -/
noncomputable def solve (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (x y : K) : Option ℕ :=
  let _ : NeZero (remaining n q C) := ⟨p.remaining_pos.ne'⟩
  Normalize.solve T.decoder s (2^n-1) (norm n q N) p.strip_disjoint
    (Anti.large s log T.V) (factors p) Finset.univ.toList x y

variable {G : Type*} [Field G] [Fintype G]

/-- Any valid plan and any common scale yield the least nonnegative
logarithm, or certify that no logarithm exists. -/
theorem solve_correct (p : Good n a s q N C) (hT : Valid s D H T)
    (W : Projection K (q^N-1) (remaining n q C))
    (log : E → ZMod (remaining n q C)) (hlog : Relative D W log)
    (hG : Fintype.card G = 2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    Correct x y (solve p T log (f x) (f y)) := by
  have hq := p.q_eq
  subst q
  let _ : NeZero (remaining n (s^8) C) := ⟨p.remaining_pos.ne'⟩
  have hw := W.value
  rw [projection_power p] at hw
  obtain ⟨c,hα,hV⟩ := hT.line
  have hl := Anti.large_spec D p.s_eq hT.moves T.decoder.e T.V hV
    log W.γ W.order W.log hw hlog
  rw [← hα] at hl
  have hBN : norm n (s^8) N * (2^n-1) = s^(8*N)-1 := by
    rw [pow_mul,norm_mul p]
  exact Normalize.solve_embedded hT.sound (smooth_mul _ _ _) p.strip_disjoint
    (norm_pos p) hBN _ hl (factors p) Finset.univ.toList (by simp)
    (by rw [hG]) f x y hx hy

omit [DecidableEq I] [DecidableEq K] in
theorem exists_plan_auto [CharP I 2] (p : Good n a s q N C) (D : Elliptic.Data q N E K)
    (hcurve : Anti.Curve D A H) (hA : A^q=A) (hH : H^q=H) (hmv : H^(s^4) ≠ H)
    (hF : Fintype.card F = s) (hI : Fintype.card I = s^2)
    (hK : Fintype.card K = q^N) :
    ∃ T : Plan a N F I E K, Valid s D H T := by
  have hi : Fintype.card I = 2^(a*2) := by rw [hI,p.s_eq,pow_mul]
  have hk : Fintype.card K = 2^(a*8*N) := by rw [hK,p.q_power,pow_mul 2 (a*8)]
  obtain ⟨e⟩ := Family.binary_embedding (show a*2 ∣ a*8*N from ⟨4*N,by ring⟩) hi hk
  exact exists_plan p D hcurve hA hH hmv hF hI hK e

omit [DecidableEq K] in
theorem input_embedding [CharP G 2] (p : Good n a s q N C)
    (hK : Fintype.card K = q^N) (hG : Fintype.card G = 2^n) :
    Nonempty (G →+* K) :=
  Family.binary_embedding p.binary_degree_dvd hG (by rw [hK,p.q_power,pow_mul 2 (a*8)])

/-- Combined reduction with arbitrary binary presentations. In addition
to the curve primitives, the only input needed to certify the returned
answer is a relative table. The same plan works for all such tables. -/
theorem solve_family [CharP I 2] [CharP G 2] (p : Good n a s q N C)
    (D : Elliptic.Data q N E K) (hcurve : Anti.Curve D A H)
    (hA : A^q=A) (hH : H^q=H) (hmv : H^(s^4) ≠ H)
    (hF : Fintype.card F = s) (hI : Fintype.card I = s^2)
    (hK : Fintype.card K = q^N) (hG : Fintype.card G = 2^n) :
    ∃ T : Plan a N F I E K, Valid s D H T ∧
      Nonempty (Projection K (q^N-1) (remaining n q C)) ∧ Nonempty (G →+* K) ∧
      ∀ (W : Projection K (q^N-1) (remaining n q C))
        (log : E → ZMod (remaining n q C)), Relative D W log →
        ∀ (f : G →+* K) (x y : G), x ≠ 0 → y ≠ 0 →
          Correct x y (solve p T log (f x) (f y)) := by
  obtain ⟨T,hT⟩ := exists_plan_auto p D hcurve hA hH hmv hF hI hK
  exact ⟨T,hT,projection_exists p hK,input_embedding p hK hG,
    fun W log hlog => solve_correct p hT W log hlog hG⟩

/-- On an ordinary curve the lifting condition follows from the coordinate
laws. The input table hypothesis only mentions anti-rational points. -/
theorem solve_ordinary [CharP I 2] [CharP G 2] (p : Good n a s q N C)
    (D : Elliptic.Data q N E K) (model : Anti.Ordinary D A H)
    (hA : A^q=A) (hH : H^q=H) (hmv : H^(s^4) ≠ H)
    (hF : Fintype.card F = s) (hI : Fintype.card I = s^2)
    (hK : Fintype.card K = q^N) (hG : Fintype.card G = 2^n) :
    ∃ T : Plan a N F I E K, Valid s D H T ∧
      Nonempty (Projection K (q^N-1) (remaining n q C)) ∧ Nonempty (G →+* K) ∧
      ∀ (W : Projection K (q^N-1) (remaining n q C))
        (log : E → ZMod (remaining n q C)),
        (∃ t : ZMod (remaining n q C), IsUnit t ∧
          ∀ v, v ≠ 0 → D.π v = -v → log v = t * W.log (D.alpha + D.x v)) →
        ∀ (f : G →+* K) (x y : G), x ≠ 0 → y ≠ 0 →
          Correct x y (solve p T log (f x) (f y)) :=
  solve_family p D (model.curve hK p.q_power p.N_even hA hH) hA hH hmv hF hI hK hG

end BinaryHecke.Finish
