import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Order.Filter.Cofinite

/-!
# Cofinite images over algebraically closed fields

A rational coordinate map with finite fibres has cofinite image. On a
group with a coordinate separating points up to sign, this suffices to
prove surjectivity of an endomorphism with finite kernel.
-/

namespace BinaryHecke.CofiniteRatio

open Polynomial Filter

variable {F : Type*} [Field F]

theorem eventually_ne_zero {p : F[X]} (hp : p ≠ 0) :
    ∀ᶠ x in cofinite, p.eval x ≠ 0 :=
  (finite_setOfPred_isRoot hp).eventually_cofinite_notMem

variable [IsAlgClosed F]

private theorem reduced (p q : F[X]) (hcop : IsCoprime p q)
    (R : F → F → Prop) (h : ∀ᶠ x in cofinite, R x (p.eval x / q.eval x))
    (hfin : ∀ t, {x | R x t}.Finite) :
    ∀ᶠ t in cofinite, ∃ x, R x t := by
  have hex : ∃ n : ℕ, n ≠ 0 ∧ (p.coeff n ≠ 0 ∨ q.coeff n ≠ 0) := by
    by_cases hp : p.natDegree = 0
    · by_cases hq : q.natDegree = 0
      · have hh : ∀ᶠ x in cofinite, R x (p.coeff 0 / q.coeff 0) := by
          filter_upwards [h] with x hx
          rw [eq_C_of_natDegree_eq_zero hp,eq_C_of_natDegree_eq_zero hq,eval_C,eval_C] at hx
          exact hx
        obtain ⟨x,hx,hn⟩ := (hh.and (hfin _).eventually_cofinite_notMem).exists
        exact (hn hx).elim
      · exact ⟨q.natDegree,hq,Or.inr (leadingCoeff_ne_zero.mpr
          (show q ≠ 0 by rintro rfl; simp at hq))⟩
    · exact ⟨p.natDegree,hp,Or.inl (leadingCoeff_ne_zero.mpr
        (show p ≠ 0 by rintro rfl; simp at hp))⟩
  obtain ⟨n,hn,hcoef⟩ := hex
  have hbad := (eventually_cofinite.mp h).image (fun x => p.eval x / q.eval x)
  filter_upwards [hbad.eventually_cofinite_notMem,
    eventually_cofinite_ne (p.coeff n / q.coeff n)] with t ht hne
  have hdeg : (p - C t * q).degree ≠ 0 := by
    intro hzero
    have he := congrArg (fun a : F[X] => a.coeff n) (eq_C_of_degree_le_zero hzero.le)
    simp only [coeff_sub,coeff_C_mul,coeff_C_of_ne_zero hn,sub_eq_zero] at he
    by_cases hq : q.coeff n = 0
    · apply hcoef.resolve_right (not_not.mpr hq)
      rw [he,hq,mul_zero]
    exact hne ((eq_div_iff hq).mpr he.symm)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hdeg
  rw [IsRoot,eval_sub,eval_mul,eval_C,sub_eq_zero] at hx
  have hq : q.eval x ≠ 0 := by
    intro hz
    obtain ⟨a,b,hab⟩ := hcop
    have hu := congrArg (eval x) hab
    simp [hx,hz] at hu
  have he := (div_eq_iff hq).mpr hx
  refine ⟨x,?_⟩
  by_contra hno
  exact ht ⟨x,by change ¬ R x _; rwa [he],he⟩

/-- The graph need only contain the rational expression outside a finite
set. Removing the polynomial gcd discards at most a finite set of inputs. -/
theorem image (p q : F[X]) (hq : q ≠ 0) (R : F → F → Prop)
    (h : ∀ᶠ x in cofinite, R x (p.eval x / q.eval x))
    (hfin : ∀ t, {x | R x t}.Finite) :
    ∀ᶠ t in cofinite, ∃ x, R x t := by
  classical
  let g := GCDMonoid.gcd p q
  have hg : g ≠ 0 := gcd_ne_zero_of_right hq
  apply reduced (p / g) (q / g) (isCoprime_div_gcd_div_gcd hq) R _ hfin
  have hp' : g * (p / g) = p :=
    EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_left _ _)
  have hq' : g * (q / g) = q :=
    EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_right _ _)
  filter_upwards [h,eventually_ne_zero hg] with x hx hne
  have he := mul_div_mul_left (eval x (p/g)) (eval x (q/g)) hne
  rw [← eval_mul,← eval_mul,hp',hq'] at he
  rwa [← he]

variable {E : Type*} [AddCommGroup E]

omit [Field F] [IsAlgClosed F] in
private theorem coordinate (x : E → F)
    (pair : ∀ P Q, P ≠ 0 → Q ≠ 0 → x P = x Q → P = Q ∨ P = -Q) :
    Tendsto x cofinite cofinite := by
  apply le_cofinite_iff_eventually_ne.mpr
  intro t
  rw [eventually_map]
  by_cases h : ∃ P, P ≠ 0 ∧ x P = t
  · obtain ⟨P,hp,rfl⟩ := h
    filter_upwards [eventually_cofinite_ne 0,eventually_cofinite_ne P,
      eventually_cofinite_ne (-P)] with Q hq h1 h2
    exact fun he => (pair Q P hq hp he).elim h1 h2
  · filter_upwards [eventually_cofinite_ne (0:E)] with P hp
    exact fun he => h ⟨P,hp,he⟩

private theorem hom (φ : E →+ E) (hker : {P | φ P = 0}.Finite) :
    Tendsto φ cofinite cofinite := by
  apply le_cofinite_iff_eventually_ne.mpr
  intro Q
  rw [eventually_map]
  by_cases h : ∃ P, φ P = Q
  · obtain ⟨P,rfl⟩ := h
    filter_upwards [(hker.image fun X => X + P).eventually_cofinite_notMem] with Z hz
    intro he
    exact hz ⟨Z-P,by change φ (Z-P) = 0; rw [map_sub,he,sub_self],sub_add_cancel Z P⟩
  · exact Eventually.of_forall fun P he => h ⟨P,he⟩

/-- A cofinite set of abscissae in the image implies surjectivity.
The sign ambiguity disappears since the image is a subgroup. -/
theorem surjective (x : E → F) (φ : E →+ E)
    (pair : ∀ P Q, P ≠ 0 → Q ≠ 0 → x P = x Q → P = Q ∨ P = -Q)
    (hker : {P | φ P = 0}.Finite) (p q : F[X]) (hq : q ≠ 0)
    (h : ∀ᶠ t in cofinite, ∃ P, x P = t ∧ φ P ≠ 0 ∧ x (φ P) = p.eval t / q.eval t) :
    Function.Surjective φ := by
  let R := fun t u => ∃ P, x P = t ∧ φ P ≠ 0 ∧ x (φ P) = u
  have hx := coordinate x pair
  have hfin (u) : {t | R t u}.Finite := by
    have hs := (hx.comp (hom φ hker)).eventually (eventually_cofinite_ne u)
    apply ((eventually_cofinite.mp hs).image x).subset
    rintro t ⟨P,hP,_,hu⟩
    exact ⟨P,not_not.mpr hu,hP⟩
  have hco := image p q hq R h hfin
  have hall : ∀ᶠ Z in cofinite, ∃ P, φ P = Z := by
    filter_upwards [hx.eventually hco,eventually_cofinite_ne (0:E)] with Z hz hne
    obtain ⟨_,P,_,hp,he⟩ := hz
    rcases pair _ _ hp hne he with h1|h1
    · exact ⟨P,h1⟩
    exact ⟨-P,by rw [map_neg,h1,neg_neg]⟩
  intro Z
  have hb := eventually_cofinite.mp hall
  have ht := (hb.image (fun T => x (T-Z))).eventually_cofinite_notMem
  obtain ⟨t,⟨P,hp,_⟩,h1,h2⟩ := (h.and (((hb.image x).eventually_cofinite_notMem).and ht)).exists
  have ht1 : ∃ Q, φ Q = P := by
    by_contra hc
    exact h1 ⟨P,hc,hp⟩
  have ht2 : ∃ Q, φ Q = P+Z := by
    by_contra hc
    exact h2 ⟨P+Z,hc,by simp only [add_sub_cancel_right,hp]⟩
  obtain ⟨Q,hQ⟩ := ht1
  obtain ⟨V,hV⟩ := ht2
  exact ⟨V-Q,by rw [map_sub,hV,hQ,add_sub_cancel_left]⟩

end BinaryHecke.CofiniteRatio
