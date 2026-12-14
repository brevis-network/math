import BinaryHecke.Spherical
import BinaryHecke.FirstRow

/-!
# From the degree-zero classes to the spherical norm table

A split double line and a nonsplit self-extension have a single rational
label. A conjugate pair has two geometric labels, even if the associated
bundle admits an extra self-twist. All degree-zero twists are retained.
We verify the support multiplicity and derive the table equations from
the split Hecke row and the Fourier coefficient of the self-extensions.
-/

namespace BinaryHecke.Spherical

variable {Γ X R : Type*} [Fintype Γ] [DecidableEq Γ] [DecidableEq X] [CommRing R]

/-- Classification data only on the support of F. No classification of
the unstable tail or of bundles of odd degree is needed here. -/
structure Classified (T : Finset Γ) (s j c : Γ → X) (τ : Γ → Γ) (F : X → R) : Prop where
  fixed : ∀ x, x ∈ T ↔ τ x = x
  square : Function.Involutive τ
  split : Set.InjOn s T
  jordan : Set.InjOn j T
  pair : ∀ x ∉ T, ∀ y ∉ T, c y = c x ↔ y = x ∨ y = τ x
  distinct : ∀ x ∈ T, ∀ y ∈ T, s x ≠ j y
  separate : ∀ x ∈ T, ∀ y ∉ T, s x ≠ c y ∧ j x ≠ c y
  cover : ∀ v, F v ≠ 0 → (∃ x ∈ T, s x = v) ∨
    (∃ x ∈ T, j x = v) ∨ (∃ x ∉ T, c x = v)

omit [Fintype Γ] [DecidableEq Γ] in
private theorem none_count {T : Finset Γ} {f : Γ → X} {v : X}
    (h : ∀ x ∈ T, f x ≠ v) : (T.filter fun x => f x = v).card = 0 := by
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  exact h

omit [Fintype Γ] [DecidableEq Γ] in
private theorem one_count {T : Finset Γ} {f : Γ → X}
    (h : Set.InjOn f T) {x : Γ} (hx : x ∈ T) :
    (T.filter fun y => f y = f x).card = 1 := by
  have he : T.filter (fun y => f y = f x) = {x} := by
    ext y
    rw [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun ⟨hy,hf⟩ => h hy hx hf, by rintro rfl; exact ⟨hx,rfl⟩⟩
  rw [he,Finset.card_singleton]

namespace Classified

variable {T : Finset Γ} {s j c : Γ → X} {τ : Γ → Γ} {F : X → R}
  (H : Classified T s j c τ F)

include H

/-- Both conjugate labels occur, and there are no others. -/
theorem two_count {x : Γ} (hx : x ∉ T) :
    (Tᶜ.filter fun y => c y = c x).card = 2 := by
  have ht : τ x ≠ x := fun h => hx ((H.fixed x).mpr h)
  have ht' : τ x ∉ T := by
    rw [H.fixed,H.square]
    exact ht.symm
  have he : Tᶜ.filter (fun y => c y = c x) = {x,τ x} := by
    ext y
    rw [Finset.mem_filter,Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · exact fun ⟨hy,hc⟩ => (H.pair x hx y hy).mp hc
    · intro hy
      have hy' : y ∉ T := by rcases hy with rfl|rfl; exact hx; exact ht'
      exact ⟨hy',(H.pair x hx y hy').mpr hy⟩
  rw [he,Finset.card_pair ht.symm]

/-- These labels give precisely the count required by Table.norm. -/
theorem counted : Counted T s j c F := by
  intro v hv
  rcases H.cover v hv with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · rw [one_count H.split hx,none_count (fun y hy => (H.distinct x hx y hy).symm),
      none_count (fun y hy => (H.separate x hx y (Finset.mem_compl.mp hy)).1.symm)]
  · rw [none_count (fun y hy => H.distinct y hy x hx),one_count H.jordan hx,
      none_count (fun y hy => (H.separate x hx y (Finset.mem_compl.mp hy)).2.symm)]
  · rw [none_count (fun y hy => (H.separate y hy x hx).1),
      none_count (fun y hy => (H.separate y hy x hx).2),H.two_count hx]

end Classified

/-- Of the q²+1 lines over a quadratic point, the q+1 rational
directions give unstable targets. The other directions have the same
value with a minus sign from twisting back to degree zero. -/
theorem degree_two_equation {D : Type*} [Fintype D] [DecidableEq D]
    (q : ℕ) (L : Finset D) (hL : L.card = q + 1) (hD : Fintype.card D = q^2 + 1)
    (g : D → R) {a b t : R}
    (hzero : ∀ d ∈ L, g d = 0) (hconst : ∀ d ∉ L, g d = -b)
    (heigen : ∑ d, g d = (q:R) * t * a) :
    -((q:R)^2 - q) * b = (q:R) * t * a := by
  have hc : (Lᶜ.card:R) = (q:R)^2 - q := by
    have h := congrArg (Nat.cast : ℕ → R) (Finset.card_add_card_compl L)
    simp only [hL,hD,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at h
    apply eq_sub_iff_add_eq.mpr
    exact add_left_cancel (a:= (1:R)) (by
      calc
        _ = ((q:R) + 1) + (Lᶜ.card:R) := by ring
        _ = _ := by rw [h,add_comm])
  rw [← heigen,← Finset.sum_add_sum_compl L,Finset.sum_eq_zero hzero,zero_add]
  have he : ∑ d ∈ Lᶜ, g d = ∑ _d ∈ Lᶜ, -b :=
    Finset.sum_congr rfl (fun d hd => hconst d (Finset.mem_compl.mp hd))
  rw [he,Finset.sum_const,nsmul_eq_mul,hc]
  ring

/-- Constant term and normalization on the one-dimensional chart of
self-extensions, with the common nonsplit value J. -/
theorem self_extension_equations {k U : Type*} [Field k] [Fintype k] [CharP k 2]
    [AddCommGroup U] [Module k U] [Fintype U]
    (h₂ : IsUnit (2:R)) (e : U ≃ₗ[k] k) (g : U → R) {S J a : R}
    (hs : g 0 = S) (hj : ∀ x, x ≠ 0 → g x = J)
    (hc : ∑ x, g x = 0)
    (hn : ∑ x, Fourier.traceSign R (e x) * g x = (Fintype.card U:R) * a) :
    S + ((Fintype.card k:R) - 1) * J = 0 ∧ S - J = (Fintype.card k:R) * a := by
  have he := Fintype.card_congr e.toEquiv
  constructor
  · have h : ∑ x, (g x - J) = S - J := by
      rw [Fintype.sum_eq_single 0]
      · rw [hs]
      · intro x hx
        rw [hj x hx,sub_self]
    rw [Finset.sum_sub_distrib,hc,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,he] at h
    calc
      _ = S - J - (0 - (Fintype.card k:R) * J) := by ring
      _ = _ := by rw [h,sub_self]
  · rw [← Whittaker.split_sum h₂ (Fourier.sign_trace k R) e g hs hj,hn,he]

end BinaryHecke.Spherical
