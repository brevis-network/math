import BinaryCircle.JetRows

/-!
# Independence of three conditions on the Segre image

Products of two linear forms separate three distinct points, a point
and a tangent, or the first three conditions at a single point. This
covers all repetitions in the first three entries of a plane divisor.
-/

namespace BinaryCircle.Plane

variable {G K : Type*} [Field K]

private theorem diagonal (v : K × K) : detPair v v = 0 := by
  rw [detPair,mul_comm,sub_self]

private theorem swapped (u v : K × K) : detPair u v = 0 ↔ detPair v u = 0 := by
  rw [detPair,detPair,sub_eq_zero,sub_eq_zero,mul_comm u.1,mul_comm u.2,eq_comm]

private theorem off {u : K × K} (hu : u ≠ 0) : ∃ w, detPair w u ≠ 0 := by
  by_cases h : u.1 = 0
  · have h' : u.2 ≠ 0 := fun he => hu (Prod.ext h he)
    exact ⟨(1,0),by simp [detPair,h']⟩
  exact ⟨(0,1),by simp [detPair,h]⟩

private def Relation (a b c : K) (r s t : Row K) : Prop :=
  ∀ B : Raw K, a*hit B r+b*hit B s+c*hit B t=0

private theorem relation {a b c : K} {r s t : Row K}
    (h : ∀ i, a*r i+b*s i+c*t i=0) : Relation a b c r s t := by
  intro B
  calc
    _ = B.e*(a*r 0+b*s 0+c*t 0) + B.t*(a*r 1+b*s 1+c*t 1) +
        B.u*(a*r 2+b*s 2+c*t 2) + B.f*(a*r 3+b*s 3+c*t 3) := by unfold hit; ring
    _ = 0 := by simp [h]

private theorem Relation.rotate {a b c : K} {r s t : Row K} (h : Relation a b c r s t) :
    Relation b c a s t r := by
  intro B
  rw [add_comm,← add_assoc,h]

namespace Covers

variable (D : Covers G K) {a b c : K} {P Q R : G}

private theorem value_test (P : G) : ∃ B, hit B (D.row P 0) ≠ 0 := by
  obtain ⟨u,hu⟩ := off (D.left.nz P)
  obtain ⟨v,hv⟩ := off (D.right.nz P)
  exact ⟨probe u v,by rw [probe_zero]; exact mul_ne_zero hu hv⟩

private theorem first_test (P : G) :
    ∃ B, hit B (D.row P 0) = 0 ∧ hit B (D.row P 1) ≠ 0 := by
  by_cases h : P = D.left.mate P
  · have hr : P ≠ D.right.mate P := fun he => D.distinct P (h.symm.trans he)
    obtain ⟨u,hu⟩ := off (D.left.nz P)
    refine ⟨probe u (D.right.jet P).value,by simp [probe_zero,diagonal],?_⟩
    simp [probe_first,diagonal,hu,D.right.ram,hr]
  obtain ⟨v,hv⟩ := off (D.right.nz P)
  refine ⟨probe (D.left.jet P).value v,by simp [probe_zero,diagonal],?_⟩
  simp [probe_first,diagonal,hv,D.left.ram,h]

private theorem second_test (P : G) :
    ∃ B, hit B (D.row P 0) = 0 ∧ hit B (D.row P 1) = 0 ∧ hit B (D.row P 2) ≠ 0 := by
  by_cases hl : P = D.left.mate P
  · obtain ⟨v,hv⟩ := off (D.right.nz P)
    have h := (D.left.ram P).mpr hl
    have hn := (D.left.branch P hl).2
    refine ⟨probe (D.left.jet P).value v,?_,?_,?_⟩ <;>
      simp [probe_zero,probe_first,probe_second,diagonal,h,hv,hn]
  by_cases hr : P = D.right.mate P
  · obtain ⟨u,hu⟩ := off (D.left.nz P)
    have h := (D.right.ram P).mpr hr
    have hn := (D.right.branch P hr).2
    refine ⟨probe u (D.right.jet P).value,?_,?_,?_⟩ <;>
      simp [probe_zero,probe_first,probe_second,diagonal,h,hu,hn]
  refine ⟨probe (D.left.jet P).value (D.right.jet P).value,?_,?_,?_⟩ <;>
    simp [probe_zero,probe_first,probe_second,diagonal,D.left.ram,D.right.ram,hl,hr]

private theorem eliminate_last {r : Row K} (h : Relation a b c (D.row P 0) (D.row P 1) r)
    (hc : c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨B,h0,h1⟩ := D.first_test P
  have hb : b = 0 := by simpa [hc,h0,h1] using h B
  obtain ⟨U,hu⟩ := D.value_test P
  exact ⟨by simpa [hb,hc,hu] using h U,hb,hc⟩

theorem free_triple (P : G) : Free (D.row P 0) (D.row P 1) (D.row P 2) := by
  intro a b c h
  have hr := relation h
  obtain ⟨B,h0,h1,h2⟩ := D.second_test P
  exact D.eliminate_last hr (by simpa [h0,h1,h2] using hr B)

theorem free_double (hne : P ≠ Q) : Free (D.row P 0) (D.row P 1) (D.row Q 0) := by
  intro a b c h
  have hr := relation h
  apply D.eliminate_last hr
  by_cases hl : detPair (D.left.jet P).value (D.left.jet Q).value = 0
  · have hm := ((D.left.pair P Q).mp hl).resolve_left hne.symm
    have h₁ : P ≠ D.left.mate P := fun he => hne (he.trans hm.symm)
    have h₂ : detPair (D.right.jet P).value (D.right.jet Q).value ≠ 0 := by
      intro he
      exact D.distinct P (hm.symm.trans (((D.right.pair P Q).mp he).resolve_left hne.symm))
    obtain ⟨v,hv⟩ := off (D.right.nz P)
    have hb : b = 0 := by
      simpa [probe_zero,probe_first,diagonal,hl,D.left.ram,h₁,hv] using
        hr (probe (D.left.jet P).value v)
    obtain ⟨u,hu⟩ := off (D.left.nz Q)
    simpa [probe_zero,diagonal,hb,h₂,hu] using hr (probe u (D.right.jet P).value)
  by_cases hv : detPair (D.right.jet P).value (D.right.jet Q).value = 0
  · have hm := ((D.right.pair P Q).mp hv).resolve_left hne.symm
    have h₁ : P ≠ D.right.mate P := fun he => hne (he.trans hm.symm)
    obtain ⟨u,hu⟩ := off (D.left.nz P)
    have hb : b = 0 := by
      simpa [probe_zero,probe_first,diagonal,hv,D.right.ram,h₁,hu] using
        hr (probe u (D.right.jet P).value)
    obtain ⟨v,hw⟩ := off (D.right.nz Q)
    simpa [probe_zero,diagonal,hb,hl,hw] using hr (probe (D.left.jet P).value v)
  simpa [probe_zero,probe_first,diagonal,hl,hv] using
    hr (probe (D.left.jet P).value (D.right.jet P).value)

private theorem first_distinct (hpq : P ≠ Q) (hpr : P ≠ R) (hqr : Q ≠ R)
    (h : Relation a b c (D.row P 0) (D.row Q 0) (D.row R 0)) : a = 0 := by
  by_contra ha
  have he := h (probe (D.left.jet Q).value (D.right.jet R).value)
  have he' := h (probe (D.left.jet R).value (D.right.jet Q).value)
  simp only [probe_zero,diagonal,mul_zero,zero_mul,add_zero,mul_eq_zero,or_iff_right ha] at he he'
  rw [swapped,D.left.pair,swapped,D.right.pair] at he he'
  have := D.distinct P
  grind

theorem free_distinct (hpq : P ≠ Q) (hpr : P ≠ R) (hqr : Q ≠ R) :
    Free (D.row P 0) (D.row Q 0) (D.row R 0) := by
  intro a b c h
  have hr := relation h
  exact ⟨D.first_distinct hpq hpr hqr hr,D.first_distinct hqr hpq.symm hpr.symm hr.rotate,
    D.first_distinct hpr.symm hqr.symm hpq hr.rotate.rotate⟩

end Covers

end BinaryCircle.Plane
