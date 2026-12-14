import BinaryHecke.Change
import BinaryHecke.Old

/-!
# From the bounded operators to the whole algebra

An arbitrary good Hecke operator is a linear combination of the bounded
divisor operators. Its ordinary eigen-equation and its differentiated
equation both follow from the equations for the bounded prime operators.
The integral pairing also gives the old-line condition directly over
the original ring.
-/

namespace BinaryHecke.Duality

variable {R T S I J : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [AddCommGroup S] [Module R S] [Module T S] [IsScalarTower R T S]

section All

variable {A : Type*} [CommRing A] [Algebra R A] [Module A S] [IsScalarTower R A S]
  [SMulCommClass T A S] {w : S →ₗ[A] A} {χ : T →ₐ[R] A} {v : J → T}
  {f g : S} {a : J → A}

/-- Differentiated identities for all elements of the operator algebra. -/
theorem Tangent.equation (hg : Tangent w χ v f g a) (hf : Normalized w χ v f)
    (hp : Function.Injective (pair R T w)) (hv : Algebra.adjoin R (Set.range v) = ⊤)
    (t : T) : t • g - χ t • g = (pair R T w g t) • f := by
  apply hp
  ext z
  have hd := hg.isDerivation hf hv
  rw [map_sub, LinearMap.sub_apply, pair_action, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, hf.pair_eq hv,
    AlgHom.toLinearMap_apply, hd z t, smul_eq_mul, smul_eq_mul]
  ring

/-- A normalized eigenvector spans the simultaneous eigenspace over
any coefficient algebra, including one with nilpotents. -/
theorem Normalized.multiple (hf : Normalized w χ v f)
    (hp : Function.Injective (pair R T w)) (hv : Algebra.adjoin R (Set.range v) = ⊤)
    (x : S) (hx : ∀ i, v i • x = χ (v i) • x) : x = w x • f := by
  let y := x - w x • f
  have hy : Tangent w χ v f y 0 := by
    constructor
    · simp [y, hf.1]
    · intro i
      dsimp only [y]
      rw [smul_sub, smul_sub, hx, smul_comm (v i) (w x), hf.2, smul_comm (w x) (χ (v i)),
        sub_self, Pi.zero_apply, zero_smul]
  let δ : derivations χ := ⟨pair R T w y, hy.isDerivation hf hv⟩
  have hd : δ = 0 := derivation_eq_zero v hv δ (fun i => hy.on_generator hf i)
  have hy' : y = 0 := hp (by
    rw [map_zero]
    exact congrArg Subtype.val hd)
  exact sub_eq_zero.mp hy'

/-- Conversely every multiple satisfies the full family of eigen-equations. -/
theorem Normalized.eigen_iff (hf : Normalized w χ v f)
    (hp : Function.Injective (pair R T w)) (hv : Algebra.adjoin R (Set.range v) = ⊤)
    (x : S) : (∀ i, v i • x = χ (v i) • x) ↔ ∀ t : T, t • x = χ t • x := by
  refine ⟨fun hx t => ?_, fun hx i => hx (v i)⟩
  rw [hf.multiple hp hv x hx, smul_comm t, hf.eigen hv, smul_comm (w x) (χ t)]

/-- One can also prescribe the right-hand sides on the entire algebra.
The list of scalar derivatives on the generators determines them uniquely. -/
theorem Tangent.unique_derivation (hg : Tangent w χ v f g a) (hf : Normalized w χ v f)
    (hp : Function.Injective (pair R T w)) (hv : Algebra.adjoin R (Set.range v) = ⊤) :
    ∃! δ : derivations χ, (∀ i, δ.val (v i) = a i) ∧
      ∀ t, t • g - χ t • g = δ.val t • f := by
  let δ : derivations χ := ⟨pair R T w g, hg.isDerivation hf hv⟩
  refine ⟨δ, ⟨hg.on_generator hf, hg.equation hf hp hv⟩, ?_⟩
  intro ε hε
  exact derivation_ext v hv (fun i => (hε.1 i).trans (hg.on_generator hf i).symm)

end All

variable {w : S →ₗ[R] R} {u : I → T} {v : J → T}

/-- An explicit sum over the bounded divisor indices exists for every
operator, without a bound on the degree of the latter. -/
theorem IntegralData.combination [Fintype I] (H : IntegralData w u v) (t : T) :
    ∃ c : I → R, ∑ i, c i • u i = t := by
  apply (Submodule.mem_span_range_iff_exists_fun R).mp
  rw [H.span]
  exact Submodule.mem_top

/-- The same finite coefficients work for every linear functional,
including every character and every derivation with reduced values. -/
theorem IntegralData.evaluate [Fintype I] (H : IntegralData w u v) (t : T)
    (A : Type*) [AddCommGroup A] [Module R A] :
    ∃ c : I → R, ∑ i, c i • u i = t ∧
      ∀ L : T →ₗ[R] A, L t = ∑ i, c i • L (u i) := by
  obtain ⟨c,hc⟩ := H.combination t
  refine ⟨c,hc,fun L => ?_⟩
  rw [← hc, map_sum]
  simp only [map_smul]

/-- Integral multiplicity one via the coefficient pairing. A generic
multiplicity-one theorem is unnecessary once the integral pairing is known. -/
theorem IntegralData.oldLine (H : IntegralData w u v) (χ : T →ₐ[R] R)
    {h : S} (he : ∀ i, v i • h = χ (v i) • h) (hn : h ≠ 0) :
    Old.Eigen χ (Algebra.lsmul R R S) h ∧ Old.Line χ (Algebra.lsmul R R S) h := by
  obtain ⟨f,hf⟩ := (normalized_existsUnique w χ v H.perfect H.adjoin).exists
  have hh := hf.multiple H.perfect.injective H.adjoin h he
  have hw : w h ≠ 0 := by
    intro hz
    apply hn
    rw [hh, hz, zero_smul]
  refine ⟨(hf.eigen_iff H.perfect.injective H.adjoin h).mp he, ?_⟩
  intro x hx
  have he' : ∀ i, v i • x = χ (v i) • x := fun i => hx (v i)
  refine ⟨w x,w h,hw,?_⟩
  calc
    _ = w h • (w x • f) := congrArg (fun z => w h • z)
      (hf.multiple H.perfect.injective H.adjoin x he')
    _ = w x • (w h • f) := smul_comm _ _ _
    _ = _ := congrArg (fun z => w x • z) hh.symm

/-- A vector normalized by any functional and having the listed eigenvalues
produces an algebra character. No choice of eigenvalues on additional
operators is required. -/
theorem character_of_vector {h : S} (L : S →ₗ[R] R) (hL : L h = 1)
    (hv : Algebra.adjoin R (Set.range v) = ⊤) (e : J → R)
    (he : ∀ i, v i • h = e i • h) :
    ∃! χ : T →ₐ[R] R, ∀ i, χ (v i) = e i := by
  have ht (t : T) : t • h = L (t • h) • h := by
    have hmem : t ∈ Algebra.adjoin R (Set.range v) := by rw [hv]; trivial
    refine Algebra.adjoin_induction (p := fun x _ => x • h = L (x • h) • h)
      ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨i,rfl⟩
      rw [he, map_smul, hL, smul_eq_mul, mul_one]
    · intro r
      rw [IsScalarTower.algebraMap_smul, map_smul, hL, smul_eq_mul, mul_one]
    · intro x y _ _ hx hy
      rw [add_smul, map_add, add_smul]
      exact congrArg₂ (· + ·) hx hy
    · intro x y _ _ hx hy
      rw [mul_smul, hy, smul_comm x (L (y • h)), map_smul L (L (y • h)) (x • h),
        smul_eq_mul, mul_smul]
      exact congrArg (fun z => L (y • h) • z) hx
  let χ : T →ₐ[R] R := {
    toFun := fun t => L (t • h)
    map_one' := by rw [one_smul, hL]
    map_mul' := by
      intro x y
      conv_lhs => rw [mul_smul, ht y, smul_comm x (L (y • h)), map_smul,
        smul_eq_mul, mul_comm]
    map_zero' := by rw [zero_smul, map_zero]
    map_add' := by intro x y; rw [add_smul, map_add]
    commutes' := by
      intro r
      rw [IsScalarTower.algebraMap_smul, map_smul, hL, smul_eq_mul, mul_one,
        Algebra.algebraMap_self_apply] }
  have hχ (i : J) : χ (v i) = e i := by
    change L (v i • h) = e i
    rw [he, map_smul, hL, smul_eq_mul, mul_one]
  refine ⟨χ,hχ,?_⟩
  intro χ' hχ'
  ext t
  have hmem : t ∈ Algebra.adjoin R (Set.range v) := by rw [hv]; trivial
  refine Algebra.adjoin_induction (p := fun x _ => χ' x = χ x) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨i,rfl⟩
    rw [hχ',hχ]
  · intro r
    rw [χ'.commutes,χ.commutes]
  · intro x y _ _ hx hy
    rw [map_add,map_add,hx,hy]
  · intro x y _ _ hx hy
    rw [map_mul,map_mul,hx,hy]

/-- A primitive old vector determines its unique integral character, spans
the old line, and has unit first Whittaker coefficient. -/
theorem IntegralData.oldCharacter [Nontrivial R] (H : IntegralData w u v) {h : S}
    (L : S →ₗ[R] R) (hL : IsUnit (L h)) (e : J → R) (he : ∀ i, v i • h = e i • h) :
    IsUnit (w h) ∧ ∃! χ : T →ₐ[R] R, (∀ i, χ (v i) = e i) ∧
      Old.Eigen χ (Algebra.lsmul R R S) h ∧ Old.Line χ (Algebra.lsmul R R S) h := by
  obtain ⟨r,hr⟩ := hL.exists_left_inv
  have h₁ : (r • L) h = 1 := hr
  obtain ⟨χ,hχ,huniq⟩ := character_of_vector (r • L) h₁ H.adjoin e he
  have hh : ∀ i, v i • h = χ (v i) • h := by intro i; rw [he,hχ]
  have hn : h ≠ 0 := by
    intro hz
    exact hL.ne_zero (by rw [hz, map_zero])
  obtain ⟨f,hf⟩ := (normalized_existsUnique w χ v H.perfect H.adjoin).exists
  have hu : IsUnit (w h * L f) := by
    rw [← smul_eq_mul, ← map_smul, ← hf.multiple H.perfect.injective H.adjoin h hh]
    exact hL
  exact ⟨(IsUnit.mul_iff.mp hu).1, χ, ⟨hχ, H.oldLine χ hh hn⟩,
    fun χ' hχ' => huniq χ' hχ'.1⟩

end BinaryHecke.Duality
