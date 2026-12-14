import BinarySecant.Dual

/-!
# Nonsingularity at every interior point

Pull a rational ruling of the rank-one quadric back by the evaluation
map. Its two points coming from the pencil have distinct coordinates
on both rulings of the original quadric. Their secant meets that
quadric only at its two endpoints. This uses the rational pencil
without any geometric closure or tangency calculation.
-/

namespace BinarySecant.Dual

open Matrix

variable {k K : Type*} [Field k] [Field K]

/-- Projective equality of two chosen Segre lifts identifies each
of their two labels. -/
theorem point_ratio {x y u v : Option K} {a : K}
    (h : point x y = a • point u v) : u = x ∧ v = y := by
  have h₀ := congrFun (congrFun h 0) 0
  have h₁ := congrFun (congrFun h 0) 1
  have h₂ := congrFun (congrFun h 1) 0
  have h₃ := congrFun (congrFun h 1) 1
  clear h
  cases x <;> cases y <;> cases u <;> cases v <;>
    simp [point,seg,vector] at h₀ h₁ h₂ h₃ ⊢ <;> grind

/-- A singular rational matrix lies on a rational ruling. The zero
matrix is allowed here and excluded by the secant argument itself. -/
theorem row_factor [CharP k 2] {A : M k} (h : qform A = 0) :
    ∃ (z : Option k) (w : V k), A = seg (vector z).swap w := by
  change A 0 0 * A 1 1 + A 0 1 * A 1 0 = 0 at h
  rw [CharTwo.add_eq_zero] at h
  by_cases he : A 0 0 = 0
  · by_cases ht : A 0 1 = 0
    · refine ⟨none,(A 1 0,A 1 1),?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [seg,vector,he,ht]
    · refine ⟨some (A 1 1 / A 0 1),(A 0 0,A 0 1),?_⟩
      have hu : A 1 0 = 0 := (mul_eq_zero.mp (by rw [← h,he,zero_mul])).resolve_left ht
      ext i j
      fin_cases i <;> fin_cases j <;> simp [seg,vector,he,hu,ht]
  · refine ⟨some (A 1 0 / A 0 0),(A 0 0,A 0 1),?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [seg,vector,he]
    field_simp
    linear_combination h

theorem map_row (ι : k →+* K) (z : Option k) (w : V k) :
    ι.mapMatrix (seg (vector z).swap w) =
      seg (vector (z.map ι)).swap (ι w.1,ι w.2) := by
  ext i j
  cases z <;> fin_cases i <;> fin_cases j <;> simp [seg,vector]

variable [CharP K 2]

/-- Coordinates along a ruling of the split quadric. -/
theorem ruling_span {v w : V K} (h : wed v w ≠ 0) (u z : V K) :
    ∃ a b : K, seg u z = a • seg u v + b • seg u w := by
  have he : v.1*w.2-v.2*w.1 ≠ 0 := by rwa [CharTwo.sub_eq_add]
  let a := (z.1*w.2-z.2*w.1)/(v.1*w.2-v.2*w.1)
  let b := (v.1*z.2-v.2*z.1)/(v.1*w.2-v.2*w.1)
  have hh : z = a • v + b • w := by
    ext <;> simp only [a,b,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff he] <;> ring
  exact ⟨a,b,by rw [hh,← fixedLeft_apply,map_add,map_smul,map_smul]; rfl⟩

omit [CharP K 2] in
/-- On a secant with a nonzero polar pairing the determinant has
exactly two projective zeros. -/
theorem secant_zero {u v x : M K} (hu : qform u = 0) (hv : qform v = 0)
    (h : pair u v ≠ 0) (hx : qform x = 0) {a b : K} (he : x = a • u + b • v) :
    (∃ c : K, x = c • u) ∨ ∃ c : K, x = c • v := by
  rw [he,qform_comb,hu,hv,mul_zero,mul_zero,add_zero,zero_add] at hx
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right h) with ha|hb
  · exact Or.inr ⟨b,by rw [he,ha,zero_smul,zero_add]⟩
  · exact Or.inl ⟨a,by rw [he,hb,zero_smul,add_zero]⟩

/-- Pulling back a ruling places the point on the secant of the
two specified preimages. -/
theorem preimage_ruling {F : M K →ₗ[K] M K} (hi : Function.Injective F)
    {u v x : M K} {t p q : Option K} (hpq : p ≠ q)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : F u = a • splitForm t p) (hv : F v = b • splitForm t q)
    {w : V K} (hx : F x = seg (vector t).swap w) :
    ∃ c e : K, x = c • u + e • v := by
  obtain ⟨c,e,h⟩ := ruling_span (mt (vector_wed_swap p q).mp hpq) (vector t).swap w
  refine ⟨c/a,e/b,hi ?_⟩
  rw [map_add,map_smul,map_smul,hu,hv,smul_smul,smul_smul,div_mul_cancel₀ _ ha,
    div_mul_cancel₀ _ hb,hx]
  exact h

namespace Chart

variable {G : Type*} [AddCommGroup G] (C : Chart G K)
    {r : G} {F : M K →ₗ[K] M K}

omit [CharP K 2] in
private theorem coordinate_ne (hr : (4:ℕ) • r ≠ 0) {t w : G}
    (hne : t ≠ w) (hs : t+w = C.b) :
    C.h (t-r-r) ≠ C.h (w-r-r) := by
  rw [Ne,C.middle]
  rintro (he|he)
  · exact hne (sub_left_inj.mp (sub_left_inj.mp he))
  · apply hr
    calc
      (4:ℕ) • r = (t+w) - (t-r-r+(w-r-r)) := by abel
      _ = 0 := by rw [hs,he,sub_self]

theorem secant_pair {t w : G} (hne : t ≠ w) (hs : t+w=C.b)
    (hp : C.b-(2:ℕ)•r ≠ C.b+C.A) (hm : C.b-(2:ℕ)•r ≠ C.b-C.A) :
    pair (C.j (t-r)) (C.j (w-r)) ≠ 0 := by
  have h : t-r+(w-r) = C.b-(2:ℕ)•r := by rw [← hs]; abel
  rw [j,j,point,point,pair_seg]
  apply mul_ne_zero
  · rw [Ne,vector_wed,C.plus,sub_left_inj,h]
    exact not_or.mpr ⟨hne,hp⟩
  · rw [Ne,vector_wed,C.minus,sub_left_inj,h]
    exact not_or.mpr ⟨hne,hm⟩

/-- Interior points avoid all rank-one rulings labelled by an
unramified member of the middle pencil. -/
theorem not_on_ruling (H : C.Presents r F) (hi : Function.Injective F)
    (hr : (4:ℕ)•r ≠ 0) (hp : C.b-(2:ℕ)•r ≠ C.b+C.A) (hm : C.b-(2:ℕ)•r ≠ C.b-C.A)
    {t w : G} (hne : t ≠ w) (hs : t+w=C.b)
    {x y : Option K} (hx : ∀ t, C.u t = x → C.v t ≠ y) (z : V K) :
    F (point x y) ≠ seg (vector (C.h t)).swap z := by
  intro he
  obtain ⟨a,ha,hu⟩ := H (t-r)
  obtain ⟨b,hb,hv⟩ := H (w-r)
  have hmid : C.h w = C.h t := ((C.middle t w).mpr (Or.inr hs)).symm
  rw [sub_add_cancel] at hu hv
  rw [hmid] at hv
  obtain ⟨c,e,h⟩ := preimage_ruling hi (C.coordinate_ne hr hne hs) ha hb hu hv he
  rcases secant_zero (qform_seg _ _) (qform_seg _ _) (C.secant_pair hne hs hp hm)
    (qform_seg _ _) h with ⟨a',ha'⟩|⟨a',ha'⟩
  · obtain ⟨hu,hv⟩ := point_ratio ha'
    exact hx _ hu hv
  · obtain ⟨hu,hv⟩ := point_ratio ha'
    exact hx _ hu hv

/-- On the rational grid every first direction is represented by a
distinct pair. A singular coefficient matrix would give a ruling
through the image of an interior point, which has just been excluded. -/
theorem nonsingular (H : C.Presents r F) (hi : Function.Injective F)
    (hr : (4:ℕ)•r ≠ 0) (hp : C.b-(2:ℕ)•r ≠ C.b+C.A) (hm : C.b-(2:ℕ)•r ≠ C.b-C.A)
    [CharP k 2] (ι : k →+* K)
    (hc : ∀ z : Option k, ∃ t w : G, t ≠ w ∧ t+w=C.b ∧ C.h t = z.map ι)
    (x y : Option K) (hx : ∀ t, C.u t = x → C.v t ≠ y)
    (M₀ : M k) (e : ∃ a : K, F (point x y) = a • ι.mapMatrix M₀) :
    qform M₀ ≠ 0 := by
  intro h
  obtain ⟨z,w,he⟩ := row_factor h
  obtain ⟨t,t',hne,hs,ht⟩ := hc z
  obtain ⟨a,ha⟩ := e
  rw [he,map_row,← ht,← fixedLeft_apply,← map_smul,fixedLeft_apply] at ha
  exact C.not_on_ruling H hi hr hp hm hne hs hx _ ha

end Chart

end BinarySecant.Dual
