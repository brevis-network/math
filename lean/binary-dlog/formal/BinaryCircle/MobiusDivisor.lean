import BinaryCircle.ChartRep
import BinaryCircle.ShiftDescent
import BinaryCircle.JetOrder
import BinaryCircle.JetRing

/-!
# Divisors of the translated projections

Postcomposing the horizontal projection by a projective linear
transformation acts on the two power series of its local chart. The
fraction in the geometric function field is the ratio of these
transformed series. The fiber and plane divisor results apply with
the exact multiplicities of the two concrete translated charts.
-/

noncomputable section

namespace BinaryCircle.Plane.Local

open BinaryHecke.Model Weight Weight.Divisors Weierstrass FreeAbelianGroup
open scoped WeierstrassCurve.Affine

variable {k K : Type*} [Field k] [Field K]

section Algebra

variable {J L : Type*} [Field J] [Field L]
    {ι : K →+* J} {φ : J →+* L} {η : PowerSeries K →+* L}

theorem mobius_ratio (hc : ∀ a, φ (ι a) = η (PowerSeries.C a))
    (M : Mobius K) (x : J) (v : PowerSeries K × PowerSeries K)
    (hx : φ x = η v.1 / η v.2) (hn : η v.2 ≠ 0) :
    φ (mobius ι M x) = η (project M v).1 / η (project M v).2 := by
  simp only [mobius,project,map_div₀,map_add,map_mul,hc,hx]
  rw [← mul_div_assoc,← mul_div_assoc,div_add' _ _ _ hn,div_add' _ _ _ hn,
    div_div_div_cancel_right₀ hn]

end Algebra

variable [Algebra k K] [CharP K 2] {A c : k}

omit [CharP K 2] in
theorem horizontal_snd_ne (P : Point K A c) : (horizontal P).2 ≠ 0 := by
  cases P with
  | zero => exact inverseX_ne _ _
  | some => exact one_ne_zero

variable [DecidableEq K]


variable [CharP k 2]

def coordChart (hc : c ≠ 0) (M : Mobius K) (H : Point K A c) :
    ChartFunction (fun P hP => parameter hc P hP)
      (centered ((map_ne_zero_iff _ (algebraMap k K).injective).mpr hc) M H)
      (coordFunction M H) where
  lift P := project M (horizontal (P-H))
  coord P := project_coord M (coord (P-H))
  constants P hP a := by rw [parameter_constant]; exact (map_const (inclusion K) a).symm
  ratio P hP := by
    have h₀ (a : K) : (parameter hc P hP).field (coefficient ((curve A c)⁄K) a) =
        (algebraMap (PowerSeries K) (FractionRing (PowerSeries K))) (PowerSeries.C a) := by
      rw [parameter_constant]
      exact (map_const (inclusion K) a).symm
    exact mobius_ratio (ι := coefficient ((curve A c)⁄K)) (φ := (parameter hc P hP).field)
      (η := (algebraMap (PowerSeries K) (FractionRing (PowerSeries K))))
      h₀ M (shiftedX H) (horizontal (P-H)) (parameter_shiftedX hc P hP H)
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (horizontal_snd_ne _))

omit [CharP k 2] in
theorem centered_value (hc : algebraMap k K c ≠ 0) (M : Mobius K) (H P : Point K A c) :
    direction ((centered hc M H).jet P).value = cover M H P := by
  simp only [centered,Jet.move,Jet.horizontal_value,cover]

variable [IsAlgClosed K]

theorem coord_divisor (h : c ≠ 0) (M : Mobius K) (H U V P : Point K A c)
    (hp : P ≠ 0) (a : K) (hu : cover M H U = some a) (hv : cover M H V = none) :
    Principal Rep (coordFunction M H - coefficient ((curve A c)⁄K) a)
      (of U + of (2 • H-U) - (of V + of (2 • H-V))) := by
  let _ := elliptic_extension (L := K) A h
  have hc := (map_ne_zero_iff _ (algebraMap k K).injective).mpr h
  rw [two_nsmul]
  exact (coordChart h M H).fiber P hp a U V
    ((centered_value hc M H U).trans hu) ((centered_value hc M H V).trans hv)

theorem plane_divisor (h : c ≠ 0) (M : Mobius K) (H R L : Point K A c)
    (hr : R ≠ -R) (hl : 2 • L = R) (P Q U V : Point K A c) (B : Raw K) (hn : B.Nonzero)
    (hv : (translated ((map_ne_zero_iff _ (algebraMap k K).injective).mpr h) M H 0 R hr).Vanishes
      B (four P Q U V))
    (Z : Point K A c) (hz : cover M H Z = none)
    (f : ((curve A c)⁄K).FunctionFieldˣ)
    (hf : f.val = form (coefficient ((curve A c)⁄K)) B (coordFunction M H) (coordFunction M (H-R))) :
    Rep f (finiteDiv (four P Q U V) - (of Z + of (2 • H-Z)) -
      (of (Z-R) + of (2 • H-Z-R))) := by
  let _ := elliptic_extension (L := K) A h
  have hc := (map_ne_zero_iff _ (algebraMap k K).injective).mpr h
  have ho (T : Point K A c) : (Covers.section B
      ((coordChart h M H).lift T)
      ((coordChart h M (H-R)).lift T)).order = (four P Q U V).count T := by
    change (Covers.section B (project M (horizontal (T-H)))
      (project M (horizontal (T-(H-R))))).order = _
    rw [show T-(H-R) = T+R-H by abel]
    exact plane_order hc M H R L hr hl P Q U V B hn hv T
  have h₂ : direction ((centered hc M (H-R)).jet (Z-R)).value = none := by
    rw [centered_value,cover,sub_sub_sub_cancel_right]
    exact hz
  have h := (coordChart h M H).plane (coordChart h M (H-R))
    B (four P Q U V) (by simp [four]) ho Z (Z-R) ((centered_value hc M H Z).trans hz) h₂ f hf
  change Rep f (_ - (of Z + of (H+H-Z)) - (of (Z-R) + of (H-R+(H-R)-(Z-R)))) at h
  rw [two_nsmul,show H+H-Z-R = H-R+(H-R)-(Z-R) by abel]
  exact h

end BinaryCircle.Plane.Local
