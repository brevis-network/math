import BinaryHecke.Ordinary
import BinaryHecke.Residues
import Mathlib.LinearAlgebra.Lagrange

/-!
# Weak approximation on the four places above the marked point

The field K has cardinality q^d, where d is even and greater than two.
The x-coordinate α of P has a full q-Frobenius orbit of length d. This
allows interpolation at α and α^q independently over the quadratic
constant field. A linear polynomial in y then separates the two signs
above each x-coordinate. The resulting polynomial has degree below d
in x and at most one in y.
-/

noncomputable section

namespace BinaryHecke.Weak

open Finset Polynomial Residues

variable {K : Type*} [Field K] [CharP K 2] {k q d : ℕ}

private def σ (K : Type*) [Field K] [CharP K 2] (k j : ℕ) : K →+* K :=
  iterateFrobenius K 2 (k*j)

private theorem σ_apply (hq : q = 2^k) (j : ℕ) (x : K) :
    σ K k j x = x^(q^j) := by
  rw [σ,iterateFrobenius_def,hq,pow_mul]

private def conjugate (k : ℕ) (p : K[X]) (j : ℕ) := p.map (σ K k (2*j))

private def descend (k d : ℕ) (p : K[X]) := ∑ j ∈ range (d/2), conjugate k p j

private theorem conjugate_zero (k : ℕ) (p : K[X]) : conjugate k p 0 = p := by
  ext n
  rw [conjugate,coeff_map,σ,iterateFrobenius_def]
  simp

private theorem conjugate_succ (k : ℕ) (p : K[X]) (j : ℕ) :
    (conjugate k p j).map (σ K k 2) = conjugate k p (j+1) := by
  ext n
  simp only [conjugate,coeff_map,σ,iterateFrobenius_def,← pow_mul,← pow_add]
  ring_nf

private theorem descend_fixed [Fintype K] (hq : q=2^k) (hd : Even d)
    (hK : Fintype.card K=q^d) (p : K[X]) :
    (descend k d p).map (σ K k 2) = descend k d p := by
  have hlast : conjugate k p (d/2) = conjugate k p 0 := by
    rw [conjugate_zero,conjugate,Nat.mul_div_cancel' (even_iff_two_dvd.mp hd)]
    ext n
    rw [coeff_map,σ_apply hq,← hK,FiniteField.pow_card]
  rw [descend,Polynomial.map_sum]
  simp only [conjugate_succ]
  apply add_right_cancel (b := conjugate k p 0)
  rw [← sum_range_succ',sum_range_succ,hlast]

private theorem descend_degree (k : ℕ) {p : K[X]} (hp : p.degree < d) :
    (descend k d p).degree < d := by
  apply mem_degreeLT.mp
  exact Submodule.sum_mem _ (fun _ _ => mem_degreeLT.mpr (degree_map_le.trans_lt hp))

private theorem descend_value [Fintype K] (hq : q=2^k) (hd : Even d) (hgt : 2<d)
    (hK : Fintype.card K=q^d) (p : K[X]) (α : K)
    (hz : ∀ j : ℕ, 2 ≤ j → j < d → p.eval (α^(q^j)) = 0)
    (i : ℕ) (hi : i<2) :
    (descend k d p).eval (α^(q^i)) = p.eval (α^(q^i)) := by
  obtain ⟨m,hm⟩ := hd
  rw [descend,eval_finsetSum,sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),conjugate_zero]
  intro j hj hj₀
  have hj' := mem_range.mp hj
  have he : σ K k (2*j) (α^(q^(d+i-2*j))) = α^(q^i) := by
    rw [σ_apply hq,← pow_mul,← pow_add,Nat.sub_add_cancel (by omega),pow_add,pow_mul,
      ← hK,FiniteField.pow_card]
  rw [conjugate, ← he,eval_map_apply,hz _ (by omega) (by omega), map_zero]

/-- Coefficients defined over the quadratic constant field. -/
def Quadratic (q : ℕ) (p : K[X]) : Prop := ∀ n, (p.coeff n)^(q^2) = p.coeff n

theorem Quadratic.map_eq {p : K[X]} (hp : Quadratic q p) (hq : q=2^k) :
    p.map (iterateFrobenius K 2 (k*2)) = p := by
  ext n
  rw [coeff_map,iterateFrobenius_def,pow_mul,← hq,hp]

theorem Quadratic.eval {p : K[X]} (hp : Quadratic q p) (hq : q=2^k) (x : K) :
    p.eval (x^(q^2)) = (p.eval x)^(q^2) := by
  have h := eval_map_apply (p:=p) (iterateFrobenius K 2 (k*2)) x
  rwa [hp.map_eq hq,iterateFrobenius_def,iterateFrobenius_def,pow_mul,← hq] at h

omit [CharP K 2] in
private theorem sample (α : K)
    (hinj : Function.Injective (fun i : Fin d => α^(q^i.val))) (u v : K) :
    ∃ p : K[X], p.degree < d ∧ ∀ i : ℕ, i < d →
      p.eval (α^(q^i)) = (if i=0 then u else if i=1 then v else 0) := by
  let node (i : ℕ) := α^(q^i)
  let vals (i : ℕ) := if i=0 then u else if i=1 then v else 0
  have hi : Set.InjOn node (range d) := by
    intro i hi j hj he
    exact congrArg Fin.val (hinj (a₁ := ⟨i,mem_range.mp hi⟩) (a₂ := ⟨j,mem_range.mp hj⟩) he)
  refine ⟨Lagrange.interpolate (range d) node vals, ?_, ?_⟩
  · simpa only [card_range] using Lagrange.degree_interpolate_lt vals hi
  · intro i hi'
    have hn := Lagrange.eval_interpolate_at_node (i:=i) (s:=range d) (v:=node) vals hi (mem_range.mpr hi')
    exact hn

/-- Prescribe the two independent residues in the x-line. Descent of
the Lagrange polynomial is a trace on coefficients, without dividing
by the extension degree. -/
theorem interpolate_pair [Fintype K] (hq : q=2^k) (hd : Even d) (hgt : 2<d)
    (hK : Fintype.card K=q^d) (α : K)
    (hinj : Function.Injective (fun i : Fin d => α^(q^i.val))) (u v : K) :
    ∃ p : K[X], p.degree < d ∧ Quadratic q p ∧ p.eval α = u ∧ p.eval (α^q) = v := by
  obtain ⟨p,hp,hev⟩ := sample α hinj u v
  have hz (j : ℕ) (hj : 2 ≤ j) (hjd : j < d) : p.eval (α^(q^j)) = 0 := by
    rw [hev _ hjd, if_neg (by omega), if_neg (by omega)]
  have he (i : ℕ) (hi' : i<2) :
      (descend k d p).eval (α^(q^i)) = (if i=0 then u else if i=1 then v else 0) :=
    (descend_value hq hd hgt hK p α hz i hi').trans (hev i (by omega))
  refine ⟨descend k d p,descend_degree k hp,?_,?_,?_⟩
  · intro n
    have h := congrArg (fun P => coeff P n) (descend_fixed hq hd hK p)
    simpa only [coeff_map,σ_apply hq] using h
  · simpa using he 0 (by decide)
  · simpa using he 1 (by decide)

variable {E : Type*} [AddCommGroup E] {A C : K}
  {D : Elliptic.Data q d E K} (W : Anti.Ordinary D A C)

/-- The four representatives ordered as in `Residues.Ray`. -/
def four (D : Elliptic.Data q d E K) (v : E → K) : Four K :=
  (v D.P, v (D.P+D.Q), v (-D.P), v (-D.P+D.Q))

/-- A polynomial on the affine Weierstrass equation, reduced in y. -/
def affine (g h : K[X]) (T : E) := g.eval (D.x T) + W.y T * h.eval (D.x T)

theorem affine_frob (hq : q=2^k) {g h : K[X]} (hg : Quadratic q g)
    (hh : Quadratic q h) {T : E} (ht : T ≠ 0) :
    affine W g h (D.π (D.π T)) = (affine W g h T)^(q^2) := by
  have hs : q^2 = 2^(k*2) := by rw [hq,pow_mul]
  have ht' := D.frob_ne T ht
  simp only [affine,D.coord _ ht',D.coord _ ht,W.coord _ ht',W.coord _ ht,
    ← pow_mul,← sq,hg.eval hq,hh.eval hq]
  rw [hs,add_pow_char_pow,mul_pow]

omit [CharP K 2] in
private theorem solve_pair (T : E) (ht : T ≠ 0) (hx : D.x T ≠ 0) (u v : K) :
    ∃ a b : K, ∀ g h : K[X], g.eval (D.x T)=a → h.eval (D.x T)=b →
      affine W g h T = u ∧ affine W g h (-T) = v := by
  let b := (v-u) / D.x T
  have he : D.x T * b = v-u := mul_div_cancel₀ _ hx
  refine ⟨u-W.y T*b,b,?_⟩
  intro g h hg hh
  simp only [affine,W.neg T ht,D.neg T ht, hg,hh,add_mul,he]
  constructor <;> ring

omit [CharP K 2] in
theorem pi2_neg (D : Elliptic.Data q d E K) :
    D.π (D.π (-D.P+D.Q)) = -(D.P+D.Q) := by
  rw [map_add,map_neg,D.lang,D.fixed,neg_add D.P D.Q,add_assoc,neg_add_cancel,add_zero,
      map_neg,D.lang,neg_add]

omit [CharP K 2] in
theorem pi2_pos (D : Elliptic.Data q d E K) :
    D.π (D.π (D.P-D.Q)) = D.P+D.Q := by
  rw [map_sub,D.lang,D.fixed,add_sub_cancel_right,D.lang]

/-- Weak approximation by affine polynomials. The fourth value, prescribed
at -P+Q, is moved by squared Frobenius to the point -(P+Q). -/
theorem interpolate [Fintype K] (hq : q=2^k) (hd : Even d)
    (hK : Fintype.card K=q^d) (v : Four K) :
    ∃ g h : K[X], g.degree < d ∧ h.degree < d ∧ Quadratic q g ∧ Quadratic q h ∧
      four D (affine W g h) = v := by
  have hn : D.P ≠ 0 := by simpa using D.orbit_nonzero 0
  have hm : D.P + D.Q ≠ 0 := by simpa using D.orbit_nonzero 1
  have hx : D.x D.P ≠ 0 := by
    intro he
    apply D.alpha_moves
    rw [Elliptic.Data.alpha,he,zero_pow (by rw [hq]; positivity)]
  have he : D.x (D.P+D.Q) = D.alpha^q := by rw [← D.lang,D.coord _ hn]; rfl
  have hy : D.x (D.P+D.Q) ≠ 0 := by rw [he]; exact pow_ne_zero q hx
  obtain ⟨a,b,h₀⟩ := solve_pair W _ hn hx v.1 v.2.2.1
  obtain ⟨c,e,h₁⟩ := solve_pair W _ hm hy v.2.1 (v.2.2.2^(q^2))
  obtain ⟨g,hg,hqg,hga,hgc⟩ := interpolate_pair hq hd D.large hK _ D.full a c
  obtain ⟨h,hh,hqh,hhb,hhe⟩ := interpolate_pair hq hd D.large hK _ D.full b e
  rw [← he] at hgc hhe
  obtain ⟨h₀₁,h₀₂⟩ := h₀ g h hga hhb
  obtain ⟨h₁₁,h₁₂⟩ := h₁ g h hgc hhe
  have hz : -D.P+D.Q ≠ 0 := by
    intro hr
    have ht := pi2_neg D
    rw [hr,map_zero,map_zero,eq_comm,neg_eq_zero] at ht
    exact hm ht
  have h₁₃ : affine W g h (-D.P+D.Q) = v.2.2.2 := by
    apply (σ K k 2).injective
    rw [σ_apply hq,σ_apply hq,← affine_frob W hq hqg hqh hz,pi2_neg,h₁₂]
  exact ⟨g,h,hg,hh,hqg,hqh,by rw [four,h₀₁,h₁₁,h₀₂,h₁₃]⟩

/-- The underlying four field values of a unit tuple. -/
def forget (v : Four Kˣ) : Four K :=
  (v.1.val,v.2.1.val,v.2.2.1.val,v.2.2.2.val)

omit [CharP K 2] in
theorem forget_injective : Function.Injective (forget (K:=K)) := by
  rintro ⟨a,b,c,e⟩ ⟨f,g,h,i⟩ he
  simp only [forget,Prod.mk.injEq] at he
  rw [Units.ext he.1,Units.ext he.2.1,Units.ext he.2.2.1,Units.ext he.2.2.2]

/-- Nonvanishing at the four representatives. -/
def Regular (v : Four K) : Prop := v.1≠0 ∧ v.2.1≠0 ∧ v.2.2.1≠0 ∧ v.2.2.2≠0

omit [CharP K 2] in
theorem regular_forget (v : Four Kˣ) : Regular (forget v) :=
  ⟨v.1.ne_zero,v.2.1.ne_zero,v.2.2.1.ne_zero,v.2.2.2.ne_zero⟩

variable {F : Type*} [CommGroup F]

/-- Local evaluation laws for functions over the quadratic constants.
The function group consists of units at the four marks. Evaluations
at poles may be extended by zero. The polynomial inclusion is only
needed for functions that are nonvanishing at the marks. -/
structure Evaluation (r : F →* Four Kˣ) (pull : F → F) where
  ev : F → E → K
  res : ∀ f, four D (ev f) = forget (r f)
  constants : ∀ f Z, ev f (D.π (D.π Z)) = (ev f Z)^(q^2)
  translate : ∀ f Z, ev (pull f) Z = ev f (Z-D.Q)
  poly : K[X] → K[X] → F
  poly_res : ∀ g h : K[X], g.degree < d → h.degree < d → Quadratic q g → Quadratic q h →
    Regular (four D (affine W g h)) → forget (r (poly g h)) = four D (affine W g h)

namespace Evaluation

variable {W} {r : F →* Four Kˣ} {pull : F → F} (V : Evaluation W r pull)

include V

theorem weak [Fintype K] (hq : q=2^k) (hd : Even d) (hK : Fintype.card K=q^d) :
    Function.Surjective r := by
  intro v
  obtain ⟨g,h,hg,hh,hgq,hhq,he⟩ := interpolate W hq hd hK (forget v)
  have hn : Regular (four D (affine W g h)) := he.symm ▸ regular_forget v
  exact ⟨V.poly g h,forget_injective ((V.poly_res g h hg hh hgq hhq hn).trans he)⟩

omit [CharP K 2] in
theorem translated (f : F) :
    (r (pull f)).1^(q^2) = (r f).2.1 ∧ (r (pull f)).2.1 = (r f).1 ∧
    (r (pull f)).2.2.1 = (r f).2.2.2^(q^2) ∧ (r (pull f)).2.2.2 = (r f).2.2.1 := by
  have h := V.res f
  have h' := V.res (pull f)
  simp only [four,forget,Prod.mk.injEq,V.translate] at h h'
  refine ⟨Units.ext ?_,Units.ext ?_,Units.ext ?_,Units.ext ?_⟩
  · rw [Units.val_pow_eq_pow_val,← h'.1,← h.2.1,← V.constants,pi2_pos]
  · rw [← h'.2.1,← h.1,add_sub_cancel_right]
  · rw [Units.val_pow_eq_pow_val,← h'.2.2.1,← h.2.2.2,← V.constants,pi2_neg,neg_add,sub_eq_add_neg]
  · rw [← h'.2.2.2,← h.2.2.1,add_sub_cancel_right]

/-- The remaining inputs to the ray calculation are the ordinary
logarithm laws, the ray property, and the deck eigenvalue. -/
theorem ray [Fintype K] (hq : q=2^k) (hd : Even d) (hK : Fintype.card K=q^d)
    {R : Type*} [CommRing R] (u : Rˣ) (hu : (q:R)=u.val)
    (L : Kˣ → R) (log_mul : ∀ x y, L (x*y)=L x+L y)
    (log_onto : Function.Surjective L) (B : F → R) (add : ∀ x y, B (x*y)=B x+B y)
    (factor : ∀ f g, r f=r g → B f=B g)
    (deck : ∀ f, B (pull f)=(u⁻¹).val * B f) : Ray r pull q u L B :=
  ⟨V.weak hq hd hK,log_mul,log_onto,add,factor,hu,deck,fun f => (V.translated f).1,
    fun f => (V.translated f).2.1,fun f => (V.translated f).2.2.1,fun f => (V.translated f).2.2.2⟩

omit V in
theorem fixed_linear (hq : q=2^k) {z : K} (hz : z^q=z) :
    Quadratic q (X + Polynomial.C z) ∧ Quadratic q (0 : K[X]) := by
  have he : σ K k 2 z=z := by rw [σ_apply hq,sq,pow_mul,hz,hz]
  have h₁ : (X + Polynomial.C z).map (σ K k 2) = X + Polynomial.C z := by
    rw [Polynomial.map_add,map_X,map_C,he]
  have h₂ : (0 : K[X]).map (σ K k 2) = 0 := Polynomial.map_zero _
  constructor <;> intro n
  · rw [← σ_apply hq,← coeff_map,h₁]
  · rw [← σ_apply hq,← coeff_map,h₂]

omit V in
private theorem frob_add (hq : q=2^k) (x y : K) : (x+y)^q=x^q+y^q := by
  rw [hq,add_pow_char_pow]

omit V in
theorem linear_regular (hq : q=2^k) {z : K} (hz : z^q=z) :
    Regular (four D (fun Z => D.x Z + z)) := by
  have hp : D.P ≠ 0 := by simpa using D.orbit_nonzero 0
  have ht : D.P + D.Q ≠ 0 := by simpa using D.orbit_nonzero 1
  have hm : -D.P + D.Q ≠ 0 := by
    intro hr
    have he := pi2_neg D
    rw [hr,map_zero,map_zero,eq_comm,neg_eq_zero] at he
    exact ht he
  have h₀ : D.x D.P + z ≠ 0 := D.alpha_shift_ne hz
  have h₁ : D.x (D.P+D.Q)+z ≠ 0 := by
    rw [← D.lang, D.coord _ hp]
    have he := pow_ne_zero q h₀
    rwa [frob_add hq,hz] at he
  simp only [Regular,four]
  refine ⟨h₀,h₁,by rw [D.neg _ hp]; exact h₀,?_⟩
  intro he
  have hx : (D.x (-D.P+D.Q))^(q^2) = D.x (D.P+D.Q) := by
    rw [sq,pow_mul,← D.coord _ hm,← D.coord _ (D.frob_ne _ hm),pi2_neg,D.neg _ ht]
  apply h₁
  have hs : q^2 = 2^(k*2) := by rw [hq,pow_mul]
  have hpow := congrArg (fun x : K => x^(q^2)) he
  have hz₂ : z^(q^2) = z := by rw [sq,pow_mul,hz,hz]
  simpa only [frob_add hs,hx,hz₂,zero_pow (show q^2 ≠ 0 by rw [hq]; positivity)] using hpow

/-- The horizontal test function x+z, with z rational, is a unit at
every marked place. The second positive residue is the q-th power
of the first. -/
theorem horizontal (hq : q=2^k) {z : K} (hz : z^q=z) :
    let f := V.poly (X + Polynomial.C z) 0
    (r f).1.val = D.alpha+z ∧ (r f).2.1 = (r f).1^q := by
  have hp : D.P ≠ 0 := by simpa using D.orbit_nonzero 0
  have hdeg : (X + Polynomial.C z).degree < (d : WithBot ℕ) := by
    rw [degree_X_add_C]
    exact_mod_cast (show 1 < d from lt_trans (by decide) D.large)
  have hdeg₀ : (0 : K[X]).degree < d := by simp
  obtain ⟨hq₁,hq₂⟩ := fixed_linear hq hz
  have hr : Regular (four D (affine W (X + Polynomial.C z) 0)) := by
    simpa [four,affine] using linear_regular (D:=D) hq hz
  have h := V.poly_res _ _ hdeg hdeg₀ hq₁ hq₂ hr
  simp only [forget,four,affine,eval_add,eval_X,eval_C,eval_zero,mul_zero,add_zero,
    Prod.mk.injEq] at h
  refine ⟨h.1, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val,h.1,h.2.1,← D.lang,D.coord _ hp,frob_add hq,hz]

end Evaluation

end BinaryHecke.Weak
