import BinarySecant.DualDet
import BinarySecant.DualEval
import BinaryCircle.PlaneBaseChange

/-!
# Comparing projective representatives over the base field

The linear coordinates used to prove symmetry are taken over the
geometric field. The four matrices used for counts may independently
choose any representative over the base field. The vanishing test and
the cross-multiplied quadratic invariant survive this change of scale.
-/

namespace BinarySecant.Dual

open BinaryCircle.Plane

variable {k K : Type*} [Field k] [Field K]

theorem map_polar (ι : k →+* K) (A B : Raw k) :
    polar (A.map ι) (B.map ι) = ι (polar A B) := by
  simp [polar,Raw.map]

theorem map_singular (ι : k →+* K) (A : Raw k) :
    singular (A.map ι) = ι (singular A) := by
  simp [singular,Raw.map]

theorem scale_polar (A B : Raw K) (a b : K) :
    polar (A.scale a) (B.scale b) = a*b*polar A B := by
  simp only [Raw.scale,polar]
  ring

theorem scale_singular (A : Raw K) (a : K) :
    singular (A.scale a) = a^2*singular A := A.scale_disc a

theorem map_similar (ι : k →+* K) {A B : Raw k} {X Y : M K}
    (hx : similar (raw X) (A.map ι)) (hy : similar (raw Y) (B.map ι)) :
    ∃ a : K, a ≠ 0 ∧ pair X Y = a * ι (polar A B) ∧
      qform X * qform Y = a^2 * ι (singular A * singular B) := by
  obtain ⟨a,ha,ea⟩ := hx
  obtain ⟨b,hb,eb⟩ := hy
  refine ⟨a*b,mul_ne_zero ha hb,?_,?_⟩
  · rw [pair,ea,eb,scale_polar,map_polar]
  · rw [qform,qform,ea,eb,scale_singular,scale_singular,map_singular,map_singular,map_mul]
    ring

theorem scaled_eq (ι : k →+* K) {p p' v v' : k} {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : a * ι p = b * ι p') (hd : a^2 * ι v = b^2 * ι v') :
    (p = 0 ↔ p' = 0) ∧ v * p'^2 = v' * p^2 := by
  constructor
  · have he : a * ι p = 0 ↔ b * ι p' = 0 := by rw [hp]
    simpa only [mul_eq_zero,or_iff_right ha,or_iff_right hb,
      map_eq_zero_iff ι ι.injective] using he
  · apply ι.injective
    rw [map_mul,map_mul,map_pow,map_pow]
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero ha hb))
    calc
      _ = (a^2 * ι v) * (b * ι p')^2 := by ring
      _ = (b^2 * ι v') * (a * ι p)^2 := by rw [hd,hp]
      _ = _ := by ring

theorem raw_similar_of_matrix (ι : k →+* K) {X : M K} {A : M k}
    (h : ∃ a : K, a ≠ 0 ∧ X = a • ι.mapMatrix A) :
    similar (raw X) ((raw A).map ι) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,ha,raw_smul a _⟩

theorem matrix_of_raw_similar (ι : k →+* K) {X : M K} {A : Raw k}
    (h : similar (raw X) (A.map ι)) :
    ∃ a : K, a ≠ 0 ∧ X = a • ι.mapMatrix (rawToMat A) := by
  obtain ⟨a,ha,he⟩ := h
  refine ⟨a,ha,?_⟩
  rw [← rawToMat_raw X,he]
  rw [← rawToMat_raw (a • _),raw_smul]
  rfl

namespace Chart.Rational

variable {G : Type*} [AddCommGroup G] [CharP K 2]
    {C : Chart G K} {T : AddSubgroup G} {r s : G}
    {F J : M K →ₗ[K] M K}

/-- A single criterion on independently normalized base-field
representatives of the four matrix evaluations. -/
theorem compare (B : C.Rational T) (hA : C.A+C.A ∉ T)
    (H : C.Presents r F) (H' : C.Presents s J)
    (hr : r ∈ T) (hs : s ∈ T) (h₁ : r ≠ C.b) (h₂ : r+r ≠ 0)
    (hd : r+r ≠ s+s) (h : ∃ a ∈ T, a+a = r+s) (ι : k →+* K)
    {x y z w : Option K} {A₁ A₂ A₃ A₄ : Raw k}
    (hx : similar (raw (F (point x y))) (A₁.map ι))
    (hy : similar (raw (J (point z w))) (A₂.map ι))
    (hz : similar (raw (J (point x y))) (A₃.map ι))
    (hw : similar (raw (F (point z w))) (A₄.map ι)) :
    (polar A₁ A₂ = 0 ↔ polar A₃ A₄ = 0) ∧
    singular A₁ * singular A₂ * polar A₃ A₄ ^ 2 =
      singular A₃ * singular A₄ * polar A₁ A₂ ^ 2 := by
  obtain ⟨a,ha,ea,da⟩ := map_similar ι hx hy
  obtain ⟨b,hb,eb,db⟩ := map_similar ι hz hw
  apply scaled_eq ι ha hb
  · rw [← ea,← eb]
    exact B.mixed H H' hr hs hd h _ _
  · rw [← da,← db]
    exact B.product hA H H' hr hs h₁ h₂ _ _ _ _

end Chart.Rational

end BinarySecant.Dual

