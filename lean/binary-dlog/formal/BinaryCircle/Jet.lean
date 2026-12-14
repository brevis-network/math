import BinaryCircle.Projective
import BinaryHecke.KummerLaw
import Mathlib.Tactic.Abel

/-!
# Projective jets of the two double covers

The coefficients use the parameter x/y at infinity, translated to the
point in question. Four entries cover every multiplicity in a degree-four
section. At the point at infinity the coordinates are [1 : 1/x].
-/

namespace BinaryCircle.Plane

open BinaryHecke.Model

variable {k K G : Type*} [Field k] [Field K]

/-- Homogeneous coefficient vectors of orders zero through three. -/
structure Jet (K : Type*) where
  value : K × K
  first : K × K
  second : K × K
  third : K × K

/-- A double cover with the point over each complementary sheet and
its ramification criterion. At a ramification point the chosen first
coefficient vanishes and the second is transverse to the value. -/
structure Chart (G K : Type*) [Field K] where
  jet : G → Jet K
  mate : G → G
  nz : ∀ P, (jet P).value ≠ 0
  pair : ∀ P Q, detPair (jet P).value (jet Q).value = 0 ↔ Q = P ∨ Q = mate P
  ram : ∀ P, detPair (jet P).value (jet P).first = 0 ↔ P = mate P
  branch : ∀ P, P = mate P →
    (jet P).first = 0 ∧ detPair (jet P).value (jet P).second ≠ 0

/-- The two projections of the Segre model have distinct involutions. -/
structure Covers (G K : Type*) [Field K] where
  left : Chart G K
  right : Chart G K
  distinct : ∀ P, left.mate P ≠ right.mate P

variable [Algebra k K] {A c : k}

namespace Jet

def horizontal : Point K A c → Jet K
  | .zero => ⟨(1,0),0,(0,1),(0,1)⟩
  | .some z w _ =>
    ⟨(z,1),(z,0),(z^2+z+w,0),(z^2+z+w+algebraMap k K A*z,0)⟩

def move (M : Mobius K) (J : Jet K) : Jet K :=
  ⟨M.apply J.value,M.apply J.first,M.apply J.second,M.apply J.third⟩

@[simp] theorem horizontal_value (P : Point K A c) :
    (horizontal P).value = abscissa P := by cases P <;> rfl

@[simp] theorem horizontal_first (P : Point K A c) :
    (horizontal P).first = (x P,0) := by cases P <;> rfl

theorem horizontal_det (P : Point K A c) :
    detPair (horizontal P).value (horizontal P).first = -x P := by
  cases P <;> simp [horizontal,detPair,x]

theorem horizontal_second (hc : algebraMap k K c ≠ 0) (P : Point K A c) (hx : x P = 0) :
    detPair (horizontal P).value (horizontal P).second ≠ 0 := by
  cases P with
  | zero => simp [horizontal,detPair]
  | some z w h =>
    change z = 0 at hx
    subst z
    have hw := (equation_ext A c 0 w).mp h.1
    have hn : w ≠ 0 := by
      intro he
      simp [BinaryHecke.Kloosterman.eqn,he] at hw
      exact pow_ne_zero 2 hc hw.symm
    simp [horizontal,detPair,hn]

end Jet

variable [DecidableEq K] [CharP K 2]

omit [CharP K 2] in
private theorem center_pair (P Q S : Point K A c) :
    P-S = Q-S ∨ P-S = -(Q-S) ↔ Q = P ∨ Q = S+S-P := by
  rw [sub_left_inj,neg_sub,sub_eq_sub_iff_add_eq_add,eq_sub_iff_add_eq,
    add_comm Q,eq_comm (a:=P) (b:=Q)]

private theorem center_ram (P S : Point K A c) : x (P-S) = 0 ↔ P = S+S-P := by
  rw [x_eq_zero_iff,two_nsmul,eq_sub_iff_add_eq]
  rw [show P-S+(P-S) = (P+P)-(S+S) by abel,sub_eq_zero]

/-- Translate the horizontal projection and postcompose with a
projectivity. All values and jets have concrete coordinate formulas. -/
def centered (hc : algebraMap k K c ≠ 0) (M : Mobius K) (S : Point K A c) :
    Chart (Point K A c) K where
  jet P := (Jet.horizontal (P-S)).move M
  mate P := S+S-P
  nz P := M.apply_ne_zero (by rw [Jet.horizontal_value]; exact abscissa_ne_zero _)
  pair P Q := by
    simp only [Jet.move,Jet.horizontal_value,M.det_apply,mul_eq_zero,or_iff_right M.nz]
    rw [← direction_eq_iff (abscissa_ne_zero _) (abscissa_ne_zero _),abscissa_eq_iff]
    exact center_pair P Q S
  ram P := by
    simp only [Jet.move,M.det_apply,mul_eq_zero,or_iff_right M.nz,Jet.horizontal_det,
      neg_eq_zero,center_ram]
  branch P he := by
    have hx := (center_ram P S).mpr he
    refine ⟨?_,?_⟩
    · simp only [Jet.move,Jet.horizontal_first,hx]
      exact M.apply_zero
    · exact (M.det_apply _ _).symm ▸ mul_ne_zero M.nz (Jet.horizontal_second hc _ hx)

/-- At label P the coordinates are F(P-ω) and F(P-ω+R).
The only required separation is R ≠ -R. -/
def translated (hc : algebraMap k K c ≠ 0) (M : Mobius K)
    (H ω R : Point K A c) (hr : R ≠ -R) : Covers (Point K A c) K where
  left := centered hc M (ω+H)
  right := centered hc M (ω+H-R)
  distinct P := by
    simp only [centered]
    intro he
    have h : R+R = 0 := by
      rw [← sub_eq_zero] at he
      convert he using 1
      abel
    exact hr (add_eq_zero_iff_eq_neg.mp h)

end BinaryCircle.Plane
