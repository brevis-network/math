import BinaryCircle.FourFifthAlgebra
import BinaryCircle.FourNormJets
import BinaryCircle.QuarticMap

/-!
# Every nonzero plane section has order at most four at every point

This direct calculation also handles the case in which the entire
degree-four divisor is supported at one point. Vanishing of the first
five homogeneous coefficients would force the two fiber involutions to
agree there.
-/

namespace BinaryCircle.Plane.Local

open PowerSeries BinaryHecke.Model

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A c : k}

theorem horizontal_finite {P : Point K A c} (hp : P ≠ 0) :
    horizontal P = (translatedX (algebraMap k K A) (algebraMap k K c) (x P) (y P),1) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some => rfl

private theorem ext_point {P Q : Point K A c} (hp : P ≠ 0) (hq : Q ≠ 0)
    (hx : x P = x Q) (hy : y P = y Q) : P=Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some =>
      simp only [x] at hx
      simp only [y] at hy
      cases hx
      cases hy
      rfl

theorem section_project (M : Mobius K) (B : Raw K) (X Y : PowerSeries K × PowerSeries K) :
    Covers.section B (project M X) (project M Y) = Covers.section (Segre.pull M B) X Y := by
  ext n
  simp only [Covers.coeff_sum,Segre.pull_hit,Jet.pairCoeff,project,Mobius.apply,
    map_add,coeff_C_mul]

theorem pull_nonzero (M : Mobius K) {B : Raw K} (hB : B.Nonzero) :
    (Segre.pull M B).Nonzero := by
  have h := Segre.pull_adjoint_ne (Segre.adj M) hB
  have he : Segre.adj (Segre.adj M) = M := by
    cases M
    simp [Segre.adj]
  rwa [he] at h

variable [DecidableEq K] [CharP K 2]

private theorem different_eq {U V : Point K A c} (hd : 2 • U ≠ 2 • V) (hu : x U = 0) :
    x V ≠ 0 := by
  intro hv
  exact hd ((x_eq_zero_iff U).mp hu |>.trans ((x_eq_zero_iff V).mp hv).symm)

private theorem finite_case (hc : algebraMap k K c ≠ 0) {B : Raw K} (hB : B.Nonzero)
    {U V : Point K A c} (hd : 2 • U ≠ 2 • V) (hu : U ≠ 0) (hv : V ≠ 0)
    (h : ∀ i ≤ 4, coeff i (Covers.section B (horizontal U) (horizontal V)) = 0) :
    False := by
  rw [horizontal_finite hu,horizontal_finite hv] at h
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := finite_five _ _ _ _ _ _ B (affine U hu) (affine V hv) h
  have hz : x U ≠ 0 := by
    intro he
    have hr := different_eq hd he
    have hw := Quartic.y_nonzero hc hu he
    unfold Raw.Nonzero at hB
    clear * - h₀ h₁ h₂ h₃ hB he hr hw
    grind
  have hr : x V ≠ 0 := by
    intro he
    have hw := Quartic.y_nonzero hc hv he
    unfold Raw.Nonzero at hB
    clear * - h₀ h₁ h₂ h₃ hB he hz hw
    grind
  obtain ⟨H,hH,hx,hy⟩ := tangent_data hz
  obtain ⟨J,hJ,hx',hy'⟩ := tangent_data hr
  rw [hH,hJ] at h₂ h₃ h₄
  obtain ⟨hX,hY⟩ := fifth_algebra (a:=algebraMap k K A) (z:=x U) (r:=x V) (H:=H) (J:=J)
    (e:=B.e*x U*x V) (t:=B.t*x U) (u:=B.u*x V) (f:=B.f)
    (by simpa [Raw.Nonzero,hz,hr] using hB) h₀ h₁
    (by clear * - h₂; grind)
    (by clear * - h₃; grind)
    (by clear * - h₄; grind)
  exact hd (ext_point (mt (x_eq_zero_iff U).mpr hz) (mt (x_eq_zero_iff V).mpr hr)
    (by rw [hx,hx',hX]) (by rw [hy,hy',hx,hx',hY]))

theorem no_fifth (hc : algebraMap k K c ≠ 0) {B : Raw K} (hB : B.Nonzero)
    {U V : Point K A c} (hd : 2 • U ≠ 2 • V) :
    ∃ n, n ≤ 4 ∧ coeff n (Covers.section B (horizontal U) (horizontal V)) ≠ 0 := by
  by_contra! h
  by_cases hu : U=0
  · subst U
    have hx := different_eq hd (show x (0 : Point K A c) = 0 from rfl)
    have hv : V ≠ 0 := by intro he; subst V; exact hx rfl
    rw [horizontal_finite hv] at h
    exact infinite_four _ _ _ _ B hB hx h
  by_cases hv : V=0
  · subst V
    have hx := different_eq hd.symm (show x (0 : Point K A c) = 0 from rfl)
    rw [horizontal_finite hu] at h
    have hn : (Segre.swap B).Nonzero := by
      simp only [Raw.Nonzero,Segre.swap] at hB ⊢
      tauto
    refine infinite_four (algebraMap k K A) (algebraMap k K c) _ (y U)
      (Segre.swap B) hn hx ?_
    intro i hi
    have hswap (X Y : PowerSeries K × PowerSeries K) :
        Covers.section (Segre.swap B) X Y = Covers.section B Y X := by
      simp only [Covers.section,Segre.swap]
      ring
    rw [hswap]
    exact h i hi
  exact finite_case hc hB hd hu hv h

theorem no_fifth_project (hc : algebraMap k K c ≠ 0) (M : Mobius K)
    {B : Raw K} (hB : B.Nonzero) {U V : Point K A c} (hd : 2 • U ≠ 2 • V) :
    ∃ n, n ≤ 4 ∧ coeff n (Covers.section B
      (project M (horizontal U)) (project M (horizontal V))) ≠ 0 := by
  rw [section_project]
  exact no_fifth hc (pull_nonzero M hB) hd

end BinaryCircle.Plane.Local
