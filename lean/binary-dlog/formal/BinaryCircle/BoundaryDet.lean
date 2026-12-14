import BinaryCircle.BoundaryArrows
import BinaryCircle.BoundaryIndex

/-!
# Rational determinants and separation in the boundary calculation

The degree-one determinant bundle has a one-dimensional space of
rational sections. Thus three determinants at the marked quadratic
fiber belong to one rational line. This forces a singular member and
an invertible member to give different flag directions. Existence of
an invertible member follows from the two geometric factors and the
dimension bound on the first kernels.
-/

noncomputable section
namespace BinaryCircle.Boundary

open PlaneSection

variable {k : Type*} [Field k]
variable {T Γ X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
    {D : Data T Γ X I R} {A : Semistable T Γ} {m : Γ → ℕ}

/-- The rational rank-one parameters are contained in at most two
projective kernels of dimension at most one. One of infinity, zero
and one is therefore regular, including over the binary field. -/
theorem Semistable.Profile.regular (P : A.Profile D m) (hs : ∀ t, A ≠ .self t true)
    (F : T → k × k →ₗ[k] k × k)
    (hF : ∀ t, Module.finrank k (F t).ker = m (D.ι t)) :
    ∃ b : Option k, ∀ t, F t (vec b) ≠ 0 := by
  by_contra! h
  choose t ht using h
  have hn (x : T) : F x ≠ 0 := by
    intro hz
    have he := P.dim_bound hs (D.ι x)
    rw [← hF,hz,LinearMap.ker_zero] at he
    simp [Module.finrank_prod] at he
  have hi : Function.Injective (D.ι ∘ t) := by
    intro b c hc
    have he : t b = t c := D.inj hc
    exact unique_direction (hn (t c)) (by rw [← he]; exact ht b) (ht c)
  have hu (b : Option k) : D.ι (t b) = (A.labels D).1 ∨ D.ι (t b) = (A.labels D).2 := by
    apply (profile_support P _).mp
    rw [← hF,ne_eq,Submodule.finrank_eq_zero,LinearMap.ker_eq_bot]
    exact fun h => Rank.vec_ne b (h ((ht b).trans (map_zero _).symm))
  have hn₀ := hi.ne (show (none : Option k) ≠ some 0 by simp)
  have hn₁ := hi.ne (show (none : Option k) ≠ some 1 by simp)
  have hn₂ := hi.ne (show (some 0 : Option k) ≠ some 1 by simp)
  simp only [Function.comp_apply] at hn₀ hn₁ hn₂
  rcases hu none with h|h <;> rcases hu (some 0) with h'|h' <;>
    rcases hu (some 1) with h''|h'' <;> solve
    | exact hn₀ (h.trans h'.symm)
    | exact hn₁ (h.trans h''.symm)
    | exact hn₂ (h'.trans h''.symm)

end BinaryCircle.Boundary

namespace BinaryCircle.Boundary.Frame

open PlaneSection Matrix

variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v w : K × K}
    {B : Frame ι v w}

theorem matrix_smul (B : Frame ι v w) (c : k) (y : k × k) :
    B.matrix (c • y)=ι c • B.matrix y := by
  simp [matrix,smul_add,mul_smul]

theorem matrix_add (B : Frame ι v w) (x y : k × k) :
    B.matrix (x+y) = B.matrix x+B.matrix y := by
  simp only [matrix,Prod.fst_add,Prod.snd_add,map_add,add_smul]
  abel

theorem matrix_sub (B : Frame ι v w) (x y : k × k) :
    B.matrix (x-y) = B.matrix x-B.matrix y := by
  rw [eq_sub_iff_add_eq,← matrix_add,sub_add_cancel]

/-- The determinant sections evaluated at the quadratic point are
rational multiples of any one nonzero section. -/
def RationalDet (B : Frame ι v w) : Prop :=
  ∀ x y, (B.matrix y).det ≠ 0 → ∃ c : k, (B.matrix x).det = ι c * (B.matrix y).det

private theorem det_mix (A C : M K) (a b : K) :
    (a • A + b • C).det = a^2*A.det + b^2*C.det + a*b*((A+C).det-A.det-C.det) := by
  simp [Matrix.det_fin_two]
  ring

/-- Only the three evaluations on a basis and its sum are needed
to put all the determinants in one rational line. -/
theorem RationalDet.of_three {u : K} {a b c : k} (ha : B.first.det = ι a * u)
    (hb : B.second.det = ι b * u) (hc : (B.first+B.second).det = ι c * u) :
    B.RationalDet := by
  have h (x : k × k) : ∃ d : k, (B.matrix x).det = ι d * u := by
    refine ⟨x.1^2*a+x.2^2*b+x.1*x.2*(c-a-b),?_⟩
    rw [matrix,det_mix,hc,ha,hb]
    simp only [map_add,map_sub,map_mul,map_pow]
    ring
  intro x y hy
  obtain ⟨s,hs⟩ := h x
  obtain ⟨t,ht⟩ := h y
  have hn : ι t ≠ 0 := fun e => hy (by rw [ht,e,zero_mul])
  exact ⟨s/t,by rw [map_div₀,hs,ht,← mul_assoc,div_mul_cancel₀ _ hn]⟩

private theorem det_sub (A C : M K) (a : K) :
    (A - a • C).det = (a+1)*A.det + a*((a+1)*C.det - (A+C).det) := by
  simp [Matrix.det_fin_two]
  ring

private theorem determinant_zero {A : M K} (hv : A *ᵥ B.flag = 0) : A.det=0 := by
  have h := congrArg (fun v => A.adjugate *ᵥ v) hv
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_zero] at h
  exact (smul_eq_zero.mp h).resolve_right B.flag_ne

private theorem no_zero (hn : ∀ b, Plane.combine ι v w b ≠ 0) {y : k × k} (hy : y ≠ 0) :
    B.matrix y *ᵥ B.flag ≠ 0 := by
  obtain ⟨b,hb⟩ := Rank.row_exists y
  obtain ⟨c,hc⟩ := Rank.row_zero b _ hb
  have hne : c ≠ 0 := fun h => hy (by rw [hc,h,zero_smul])
  intro h
  rw [hc,matrix_smul,smul_mulVec] at h
  have hz := (smul_eq_zero.mp h).resolve_left (fun e =>
    hne (ι.injective (e.trans (map_zero _).symm)))
  apply hn b
  rw [← B.combine,hz]
  rfl

/-- When one member of the pencil is singular, a further projective
zero of its determinant is rational. Therefore a singular and a
regular member cannot send the flag to the same direction. -/
theorem RationalDet.different (hd : B.RationalDet)
    (hn : ∀ b, Plane.combine ι v w b ≠ 0) {x y : k × k} (hx : x ≠ 0)
    (hs : (B.matrix x).det=0) (hr : (B.matrix y).det ≠ 0)
    (a : K) : B.matrix x *ᵥ B.flag ≠ a • (B.matrix y *ᵥ B.flag) := by
  intro h
  have ha : a ≠ 0 := fun e => no_zero hn hx (B:=B) (by rw [h,e,zero_smul])
  have hz : (B.matrix x-a • B.matrix y).det = 0 := by
    apply determinant_zero (B:=B)
    rw [sub_mulVec,smul_mulVec,h,sub_self]
  obtain ⟨c,hc⟩ := hd (x+y) y hr
  rw [matrix_add] at hc
  rw [det_sub,hs,mul_zero,zero_add,hc] at hz
  have he := mul_right_cancel₀ hr (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ha))
  have he' : ι (c-1)=a := by rw [map_sub,map_one,← he,add_sub_cancel_right]
  have hne : x-(c-1) • y ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e,matrix_smul,he',det_smul] at hs
    exact mul_ne_zero (pow_ne_zero _ ha) hr hs
  apply no_zero (B:=B) hn hne
  rw [matrix_sub,matrix_smul,he',sub_mulVec,smul_mulVec,h,sub_self]

variable [DecidableEq K] {x : Option K} {F G : k × k →ₗ[k] k × k}

/-- A zero of the first arrow forces singularity of the map. -/
theorem Arrows.singular (A : B.Arrows x F G) {y : k × k} (h : F y = 0) :
    (B.matrix y).det=0 := by
  have he := A.eval y
  rw [h,map_zero] at he
  have hm := congrArg (fun z => B.matrix y *ᵥ z) he
  rw [mulVec_zero,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec] at hm
  exact (smul_eq_zero.mp hm.symm).resolve_right A.line_ne

include B in
theorem Arrows.composite_of_determinants (A : B.Arrows x F G) (hd : B.RationalDet)
    (hn : ∀ b, Plane.combine ι v w b ≠ 0)
    {y : k × k} (hy : (B.matrix y).det ≠ 0)
    (hs : ¬ Function.Injective F) : G.comp F ≠ 0 := by
  intro hz
  obtain ⟨u,hu,hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt LinearMap.ker_eq_bot.mp hs)
  have he (z : k × k) : ∃ a : K, B.matrix z *ᵥ B.flag = a • A.line := by
    have h : G (F z)=0 := DFunLike.congr_fun hz z
    rw [A.quotient,A.eval,← wedge_adjugate] at h
    exact (wedge_zero A.line_ne _).mp h
  obtain ⟨a,ha⟩ := he u
  obtain ⟨b,hb⟩ := he y
  have hb₀ : b ≠ 0 := fun h => hy (determinant_zero (B:=B) (by rw [hb,h,zero_smul]))
  apply hd.different hn hu₀ (A.singular (LinearMap.mem_ker.mp hu)) hy (a/b)
  rw [ha,hb,smul_smul,div_mul_cancel₀ _ hb₀]

include B in
theorem Arrows.separate (A : B.Arrows x F G) (hd : B.RationalDet)
    (hnv : ∀ b, Plane.combine ι v w b ≠ 0)
    {y : k × k} (hy : (B.matrix y).det ≠ 0)
    (hs : ¬ Function.Injective F) : Disjoint F.range G.ker := by
  have hn : Module.finrank k F.ker ≠ 0 := by
    rwa [ne_eq,Submodule.finrank_eq_zero,LinearMap.ker_eq_bot]
  have hp : Module.finrank k (G.comp F).range ≠ 0 := by
    rw [ne_eq,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
    exact A.composite_of_determinants hd hnv hy hs
  have hr := LinearMap.finrank_range_add_finrank_ker (G.comp F)
  rw [Module.finrank_prod,Module.finrank_self] at hr
  have he := Submodule.eq_of_le_of_finrank_le (LinearMap.ker_le_ker_comp F G) (by omega)
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨y,rfl⟩ hy
  exact LinearMap.mem_ker.mp (show y ∈ F.ker by rw [he]; exact hy)

end BinaryCircle.Boundary.Frame
