import BinaryHecke.Neighbors
import BinaryHecke.Perfect
import BinaryHecke.FirstRow

/-!
# A single integral neighbor list at every prime power

The lists of normalized modifications only carry integer weights. The
first row and the eigenvalues are computed over the composite ring.
Mapping this system to a prime power agrees with constructing it from
the integral Hecke action at that prime. In particular the same finite
boundary works for all retained primes.
-/

noncomputable section

namespace BinaryHecke.Neighbors

open Module Matrix Support Sparse Duality

variable {R A B Ω F I X : Type*} [CommRing R] [CommRing A] [CommRing B]
  [DecidableEq Ω] [DecidableEq F] (ι : F ↪ Ω) (tag : Ω → Option F)
  (sg : Ω → List (Ω × ℤ)) (op : I → Ω → List (Ω × ℤ)) (test : X → Ω)

/-- Read the integer multiplicities and signs in a given ring. -/
def castEdges (R : Type*) [CommRing R] (l : Ω → List (Ω × ℤ)) (t : Ω) :
    List (Ω × R) := (l t).map (Prod.map id (Int.castRingHom R))

omit [DecidableEq Ω] [DecidableEq F] in
theorem rows_cast (ρ : R →+* A) (l : Ω → List (Ω × ℤ)) :
    rows tag ρ (castEdges R l) = rows tag (Int.castRingHom A) l := by
  funext t
  unfold rows castEdges
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨x,n⟩ _
  exact Prod.ext rfl (RingHom.congr_fun (RingHom.ext_int
    (ρ.comp (Int.castRingHom R)) (Int.castRingHom A)) n)

/-- Reduction of the global system equals the system obtained by first
forming all operator lists over `R` and then reducing them. -/
theorem system_cast (ρ : R →+* A) (π : B →+* A) (coeff : F → B) (eig : I → B) :
    (system ι tag sg op (Int.castRingHom B) coeff eig).map π =
      system ι tag (castEdges R sg) (fun i => castEdges R (op i)) ρ
        (π ∘ coeff) (π ∘ eig) := by
  rw [system_map, RingHom.ext_int (π.comp (Int.castRingHom B)) (Int.castRingHom A)]
  simp only [system, rows_cast]

/-- The global system formed directly from the two normalization columns,
one list of modification weights, and the given old-system values. -/
def tested (s n : F) (qinv : B) (eig : I → B) : Sparse.System B F X X I :=
  (system ι tag sg op (Int.castRingHom B) (Whittaker.firstRow s n qinv) eig).restrictRows test test

theorem tested_map (ρ : R →+* A) (π : B →+* A) (s n : F) (qinv : B) (eig : I → B) :
    (tested ι tag sg op test s n qinv eig).map π =
      (system ι tag (castEdges R sg) (fun i => castEdges R (op i)) ρ
        (Whittaker.firstRow s n (π qinv)) (π ∘ eig)).restrictRows test test := by
  rw [tested, Sparse.System.restrictRows_map, system_cast ι tag sg op ρ,
    Whittaker.firstRow_map]

/-- Equivalently, the finite system can be built directly over any
smaller quotient of the global coefficient ring. -/
theorem tested_natural (π : B →+* A) (s n : F) (qinv : B) (eig : I → B) :
    (tested ι tag sg op test s n qinv eig).map π =
      tested ι tag sg op test s n (π qinv) (π ∘ eig) := by
  rw [tested, Sparse.System.restrictRows_map, system_map,
    RingHom.ext_int (π.comp (Int.castRingHom B)) (Int.castRingHom A),
    Whittaker.firstRow_map]
  rfl

/-- In particular this is the matrix tested on each component of the
composite modulus. No factorization is required to form the matrix. -/
theorem tested_prime {L : ℕ} (p : L.primeFactors) (s n : F) (qinv : ZMod L)
    (eig : I → ZMod L) :
    (tested ι tag sg op test s n qinv eig).map (CRT.red p) =
      tested ι tag sg op test s n (CRT.red p qinv) (CRT.red p ∘ eig) :=
  tested_natural ι tag sg op test (CRT.red p) s n qinv eig

variable [Fintype F] {S C T J : Type*} [AddCommGroup S] [Module A S] [Module R S]
  [AddCommGroup C] [Module R C] [CommRing T] [Algebra R T] [Algebra R A]
  [IsScalarTower R A S] [Module T S] [SMulCommClass T A S] [IsScalarTower R T S]
  {K : (Ω → R) →ₗ[R] C} {τ : End R (Ω → R)}
  [Module T (cusp K τ)] [IsScalarTower R T (cusp K τ)]

omit [DecidableEq Ω] in
/-- Once the defining first-coefficient identity holds integrally, the
same two-column row works over every compatible coefficient quotient. -/
theorem first_row {p : cusp K τ →ₗ[R] S} (hp : IsBaseChange A p)
    (π : B →+* A) (s n : F) (q : ℕ) (qinv : B)
    (hq : qinv * (q : B) = 1) (w : Dual R (cusp K τ))
    (hw : ∀ f, f.val (ι s) - f.val (ι n) = (q:R) * w f) (f : cusp K τ) :
    Whittaker.firstRow s n (π qinv) ⬝ᵥ (evaluation hp (p f) ∘ ι) =
      hp.toDual w (p f) := by
  rw [Whittaker.firstRow_apply, evaluation_apply, hp.toDual_comp_apply]
  simp only [Function.comp_apply, ← map_sub, hw, map_mul, map_natCast]
  rw [← mul_assoc, ← map_natCast π, ← map_mul, hq, map_one, one_mul]

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- The sparse system over a global coefficient ring has a perfect
realization at the chosen quotient. The hypotheses refer to integral
actions on all rows, the classes in the support and the two local scalar
computations. No eigenvector or derivative of the reduced system is input. -/
def perfect (ht : Lookup ι tag)
    (H : Boundary.Height Ω) (d : I → ℕ) (hd : ∀ i, d i ≤ 11)
    (hcols : ∀ c, H.r (ι c) ≤ 1)
    (hs : ∀ x, ∀ e ∈ sg x, x = e.1 ∨ H.neighbor 2 x e.1)
    (ho : ∀ i x, ∀ e ∈ op i x, H.neighbor (d i) x e.1)
    (hcover : ∀ x, H.tested x → x ∈ Set.range test)
    (π : B →+* A) (s n : F) (q : ℕ) (qinv : B) (eig : I → B)
    (hq : qinv * (q : B) = 1)
    {p : cusp K τ →ₗ[R] S} (hp : IsBaseChange A p)
    (hact : ∀ t : T, ∀ f, t • p f = p (t • f))
    (hred : Function.Surjective (algebraMap R A))
    (r : R) (hr : r ≠ 0) (hC : Function.Injective fun c : C => r • c)
    (hker : ∀ z, algebraMap R A z = 0 ↔ r ∣ z)
    {w : Dual R (cusp K τ)} {v : I → T} {u : J → T} (χ : T →ₐ[R] R)
    (hpair : IntegralData w u v)
    (hsupp : ∀ f : cusp K τ, ∀ t ∉ Set.range ι, f.val t = 0)
    (hw : ∀ f, f.val (ι s) - f.val (ι n) = (q:R) * w f)
    (hsg : ∀ f, operator (castEdges R sg) f = τ f + f)
    (hop : ∀ i (f : cusp K τ), (v i • f).val = operator (castEdges R (op i)) f.val)
    (heig : ∀ i, π (eig i) = algebraMap R A (χ (v i)))
    (h₂ : IsUnit (2:A)) (i j : I) (hu : IsUnit (π (eig i) - π (eig j)))
    (hτ : Function.Involutive τ)
    (hi : ∀ f, τ (operator (castEdges R (op i)) f) = operator (castEdges R (op i)) (τ f))
    (hj : ∀ f, τ (operator (castEdges R (op j)) f) = operator (castEdges R (op j)) (τ f))
    (hk : ∀ f, K (operator (castEdges R (op i)) f) = K (operator (castEdges R (op j)) f)) :
    ((tested ι tag sg op test s n qinv eig).map π).Perfect
      (hp.toDual w) ((Algebra.ofId R A).comp χ) v := by
  let E := realization ι tag (castEdges R sg) (fun l => castEdges R (op l)) ht
    (Whittaker.firstRow s n (π qinv)) (π ∘ eig) p (evaluation hp) hred hp
    (evaluation_apply hp) hsupp hsg (hp.toDual w) ((Algebra.ofId R A).comp χ) v r
    (fun _ _ h => mul_left_cancel₀ hr h) hC hker (first_row ι hp π s n q qinv hq w hw)
    heig (fun l f => ⟨v l • f,hop l f,(hact (v l) f).symm⟩) h₂ i j hu hτ hi hj hk
  obtain ⟨hfin,hfree⟩ := cusp_finite_free ι hsupp
  let P := Sparse.System.Perfect.ofIntegral hpair hp hact (hp.toDual_comp_apply w) E
  have hcov := (covers ι tag sg op H ht d hd hcols hs ho test hcover
    (Int.castRingHom B) (Whittaker.firstRow s n qinv) eig).map π
  rw [system_cast ι tag sg op (algebraMap R A), Whittaker.firstRow_map] at hcov
  exact (P.restrict hcov).ofEq (tested_map ι tag sg op test (algebraMap R A) π s n qinv eig)

end BinaryHecke.Neighbors
