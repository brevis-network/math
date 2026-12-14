import BinaryHecke.Weak
import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# Explicit test functions for the four marked places

Only a subgroup of the functions on the ordinary model is needed. Use
the free abelian group on the translates of low-degree polynomials
g(X)+Yh(X) that are units at the marks. Any relation among rational
functions is respected by their divisors and their values at the marks.
Keeping formal products avoids assuming a presentation of that subgroup.

All the translates are proved to be units at the same four places.
No evaluation away from these places enters the residue character.
-/

noncomputable section

namespace BinaryHecke.Weak.Model

open Residues Polynomial

variable {E K : Type*} [AddCommGroup E] [Field K] {a c : K}
  {q d k : ℕ} {D : Elliptic.Data q d E K} (W : Anti.Ordinary D a c)

/-- Allowed polynomial pairs. -/
structure Allowed (g h : K[X]) : Prop where
  gx : g.degree < (d : WithBot ℕ)
  hx : h.degree < (d : WithBot ℕ)
  gq : Quadratic q g
  hq : Quadratic q h
  regular : Regular (four D (affine W g h))

/-- A polynomial pulled back by translation by -jQ. -/
structure Atom where
  g : K[X]
  h : K[X]
  j : ℕ
  good : Allowed W g h

/-- Formal products and inverses of the translated polynomials. -/
abbrev Functions := Multiplicative (FreeAbelianGroup (Atom W))

variable {W}

def atom (u : Atom W) : Functions W := Multiplicative.ofAdd (FreeAbelianGroup.of u)

def shift (u : Atom W) : Atom W := {u with j := u.j+1}

def pull (W : Anti.Ordinary D a c) : Functions W →* Functions W :=
  AddMonoidHom.toMultiplicative (FreeAbelianGroup.map shift)

theorem pull_atom (u : Atom W) : pull W (atom u) = atom (shift u) :=
  congrArg Multiplicative.ofAdd (FreeAbelianGroup.map_of_apply u)

theorem ext {H : Type*} [CommGroup H] {f g : Functions W →* H}
    (h : ∀ u : Atom W, f (atom u) = g (atom u)) : f = g := by
  apply MonoidHom.toAdditiveRight.injective
  apply FreeAbelianGroup.lift_ext
  intro u
  exact congrArg Additive.ofMul (h u)

section Values

private def base (u : Atom W) (Z : E) : K := by
  classical
  exact if Z=0 then 0 else affine W u.g u.h Z

/-- At a pole the raw value is set to zero. -/
def value (u : Atom W) (Z : E) : K := base u (Z-u.j • D.Q)

private theorem base_marks (u : Atom W) : four D (base u) = four D (affine W u.g u.h) := by
  have hp : D.P ≠ 0 := by simpa using D.orbit_nonzero 0
  have ht : D.P + D.Q ≠ 0 := by simpa using D.orbit_nonzero 1
  have hm : -D.P + D.Q ≠ 0 := by
    intro hr
    have he := pi2_neg D
    rw [hr,map_zero,map_zero,eq_comm,neg_eq_zero] at he
    exact ht he
  simp [base,four,hp,ht,hm]

theorem value_marks (u : Atom W) (hj : u.j=0) :
    four D (value u) = four D (affine W u.g u.h) := by
  simpa only [value,hj,zero_smul,sub_zero,four] using base_marks u

theorem value_shift (u : Atom W) (Z : E) :
    value (shift u) Z = value u (Z-D.Q) := by
  change base u (Z-(u.j+1) • D.Q) = base u (Z-D.Q-u.j • D.Q)
  rw [succ_nsmul,add_comm,sub_add_eq_sub_sub]

variable [CharP K 2]

private theorem base_frob (hq : q=2^k) (u : Atom W) (Z : E) :
    base u (D.π (D.π Z)) = (base u Z)^(q^2) := by
  by_cases hz : Z=0
  · simp [base,hz,zero_pow (show q^2≠0 by rw [hq]; positivity)]
  · rw [base,base,if_neg hz,if_neg (D.frob_ne _ (D.frob_ne _ hz))]
    exact affine_frob W hq u.good.gq u.good.hq hz

theorem value_frob (hq : q=2^k) (u : Atom W) (Z : E) :
    value u (D.π (D.π Z)) = (value u Z)^(q^2) := by
  rw [value,value,← base_frob hq,map_sub,map_sub,map_nsmul,D.fixed,map_nsmul,D.fixed]

private theorem regular_step (hq : q=2^k) (u : Atom W)
    (hu : Regular (four D (value u))) : Regular (four D (value (shift u))) := by
  simp only [Regular,four,value_shift,add_sub_cancel_right] at hu ⊢
  have he₀ := value_frob hq u (D.P-D.Q)
  have he₁ := value_frob hq u (-D.P+D.Q)
  rw [pi2_pos] at he₀
  rw [pi2_neg,neg_add,← sub_eq_add_neg] at he₁
  refine ⟨?_,hu.1,?_,hu.2.2.1⟩
  · intro h
    rw [h,zero_pow (show q^2 ≠ 0 by rw [hq]; positivity)] at he₀
    exact hu.2.1 he₀
  · rw [he₁]
    exact pow_ne_zero _ hu.2.2.2

/-- Every translation is regular, by induction using the two wrapped
Frobenius laws in opposite directions. -/
theorem value_regular (hq : q=2^k) (u : Atom W) : Regular (four D (value u)) := by
  obtain ⟨g,h,j,hgood⟩ := u
  induction j with
  | zero => rw [value_marks _ rfl]; exact hgood.regular
  | succ j ih => exact regular_step hq _ ih

end Values

section Extension

/-- An arbitrary unit at zeros and poles away from the marks makes
evaluation a homomorphism on all formal products. -/
private def unit (x : K) : Kˣ := by
  classical
  exact if h : x=0 then 1 else Units.mk0 x h

private theorem unit_val {x : K} (hx : x≠0) : (unit x).val=x := by
  rw [unit,dif_neg hx]
  rfl

private theorem unit_pow (x : K) (n : ℕ) (hn : n ≠ 0) :
    unit (x^n) = unit x ^ n := by
  by_cases h : x=0
  · simp [h,zero_pow hn,unit]
  · exact Units.ext (by rw [unit_val (pow_ne_zero n h),Units.val_pow_eq_pow_val,unit_val h])

def ev (W : Anti.Ordinary D a c) (Z : E) : Functions W →* Kˣ :=
  AddMonoidHom.toMultiplicativeLeft (FreeAbelianGroup.lift
    (fun u : Atom W => Additive.ofMul (unit (value u Z))))

private theorem ev_atom (u : Atom W) (Z : E) : ev W Z (atom u) = unit (value u Z) :=
  congrArg Additive.toMul (FreeAbelianGroup.lift_apply_of
    (fun t : Atom W => Additive.ofMul (unit (value t Z))) u)

def residue (W : Anti.Ordinary D a c) : Functions W →* Four Kˣ :=
  (ev W D.P).prod ((ev W (D.P+D.Q)).prod ((ev W (-D.P)).prod (ev W (-D.P+D.Q))))

theorem ev_translate (f : Functions W) (Z : E) : ev W Z (pull W f) = ev W (Z-D.Q) f := by
  have h : (ev W Z).comp (pull W) = ev W (Z-D.Q) := by
    apply ext
    intro u
    rw [MonoidHom.comp_apply,pull_atom,ev_atom,ev_atom,value_shift]
  exact DFunLike.congr_fun h f

private def poly (W : Anti.Ordinary D a c) (g h : K[X]) : Functions W := by
  classical
  exact if he : Allowed W g h then atom ⟨g,h,0,he⟩ else 1

private theorem poly_allowed {g h : K[X]} (ha : Allowed W g h) :
    poly W g h = atom ⟨g,h,0,ha⟩ := by
  rw [poly,dif_pos ha]

variable [CharP K 2]

theorem ev_frob (hq : q=2^k) (f : Functions W) (Z : E) :
    ev W (D.π (D.π Z)) f = (ev W Z f)^(q^2) := by
  have h : ev W (D.π (D.π Z)) = (powMonoidHom (q^2)).comp (ev W Z) := by
    apply ext
    intro u
    change ev W (D.π (D.π Z)) (atom u) = (ev W Z (atom u))^(q^2)
    rw [ev_atom,ev_atom,value_frob hq,unit_pow _ _ (by rw [hq]; positivity)]
  exact DFunLike.congr_fun h f

theorem residue_atom (hq : q=2^k) (u : Atom W) :
    forget (residue W (atom u)) = four D (value u) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := value_regular hq u
  simp only [four] at h₀ h₁ h₂ h₃
  simp only [forget,residue,MonoidHom.prod_apply,ev_atom,unit_val h₀,unit_val h₁,
    unit_val h₂,unit_val h₃,four]

/-- The evaluation structure is determined by the Weierstrass data. -/
def evaluation (W : Anti.Ordinary D a c) (hq : q=2^k) :
    Evaluation W (residue W) (pull W) where
  ev f Z := (ev W Z f).val
  res _ := rfl
  constants f Z := by rw [ev_frob hq,Units.val_pow_eq_pow_val]
  translate f Z := by rw [ev_translate]
  poly := poly W
  poly_res g h hg hh hgq hhq hr := by
    have ha : Allowed W g h := ⟨hg,hh,hgq,hhq,hr⟩
    rw [poly_allowed ha,residue_atom hq,value_marks _ rfl]

end Extension

section Divisors

variable {Y : Type*} [AddCommGroup Y]

/-- Divisors need only be supplied on the individual translated
polynomials. -/
def divisor (d₀ : Atom W → Y) (f : Functions W) : Y :=
  FreeAbelianGroup.lift d₀ (Multiplicative.toAdd f)

theorem divisor_atom (d₀ : Atom W → Y) (u : Atom W) :
    divisor d₀ (atom u) = d₀ u :=
  FreeAbelianGroup.lift_apply_of _ _

theorem divisor_mul (d₀ : Atom W → Y) (f g : Functions W) :
    divisor d₀ (f*g) = divisor d₀ f + divisor d₀ g :=
  map_add (FreeAbelianGroup.lift d₀) (Multiplicative.toAdd f) (Multiplicative.toAdd g)

variable [CharP K 2]

/-- The unshifted polynomial x+z as a generator. -/
def horizontal (W : Anti.Ordinary D a c) (hq : q=2^k) {z : K} (hz : z^q=z) : Atom W where
  g := X + Polynomial.C z
  h := 0
  j := 0
  good := by
    obtain ⟨h₁,h₂⟩ := Evaluation.fixed_linear hq hz
    refine ⟨?_,by simp,h₁,h₂,?_⟩
    · rw [degree_X_add_C]
      exact_mod_cast (show 1 < d from lt_trans (by decide) D.large)
    · simpa [affine,four] using Evaluation.linear_regular (D:=D) hq hz

theorem divisor_poly (d₀ : Atom W → Y) (hq : q=2^k) {z : K} (hz : z^q=z) :
    divisor d₀ ((evaluation W hq).poly (X + Polynomial.C z) 0) =
      d₀ (horizontal W hq hz) := by
  have ha : Allowed W (X + Polynomial.C z) 0 := (horizontal W hq hz).good
  change divisor d₀ (poly W _ _) = _
  rw [poly_allowed ha,divisor_atom]
  rfl

end Divisors

end BinaryHecke.Weak.Model
