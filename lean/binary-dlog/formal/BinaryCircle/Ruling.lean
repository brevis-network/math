import BinaryCircle.ChartOrder
import BinaryCircle.PlaneExtract

/-!
# Tangent planes and the two rulings

A rank-one plane equation is the product of two linear equations,
one for each ruling. Its four zeros on the curve form precisely
the sum of the two fibers, with multiplicities. This criterion works
directly with the finite jets, including at infinity and at branch points.
-/

noncomputable section

namespace BinaryCircle.Plane

open PowerSeries

variable {G K : Type*} [Field K]

namespace Jet

private def entry (J : Jet K) : ℕ → K × K
  | 0 => J.value
  | 1 => J.first
  | 2 => J.second
  | 3 => J.third
  | _ => 0

/-- A power series lift for a finite jet, with no terms of degree above three. -/
def toSeries (J : Jet K) : PowerSeries K × PowerSeries K :=
  (PowerSeries.mk fun n => (J.entry n).1, PowerSeries.mk fun n => (J.entry n).2)

theorem coord_toSeries (J : Jet K) : J.Coord J.toSeries := by
  constructor <;> simp only [pairCoeff,toSeries,coeff_mk,entry,Prod.mk.eta]

end Jet

namespace Raw

/-- The two rulings through a point of the product of projective lines. -/
def rulings : Option K → Option K → Raw K
  | none, none => ⟨0,0,0,1⟩
  | none, some y => ⟨0,0,1,-y⟩
  | some x, none => ⟨0,1,0,-x⟩
  | some x, some y => ⟨1,-y,-x,x*y⟩

theorem rulings_ne (a b : Option K) : (rulings a b).Nonzero := by
  cases a <;> cases b <;> simp [rulings,Nonzero]

theorem rulings_disc [CharP K 2] (a b : Option K) : (rulings a b).disc = 0 := by
  cases a <;> cases b <;> simp [rulings,disc,CharTwo.add_self_eq_zero,mul_comm]

theorem rulings_section (a b : Option K) (U V : PowerSeries K × PowerSeries K) :
    Covers.section (rulings a b) U V = cutSeries a U * cutSeries b V := by
  cases a <;> cases b <;>
    simp only [Covers.section,rulings,cutSeries,map_zero,map_one,map_mul,map_neg] <;> ring

private def equation : Option K → Option K → K
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some a, some u => u-a

private theorem equation_zero (a u : Option K) : equation a u = 0 ↔ u = a := by
  cases a <;> cases u <;> simp [equation,sub_eq_zero]

theorem rulings_eval (a b u v : Option K) :
    (rulings a b).eval u v = 0 ↔ u = a ∨ v = b := by
  have h : (rulings a b).eval u v = equation a u * equation b v := by
    cases a <;> cases b <;> cases u <;> cases v <;>
      simp only [rulings,eval,equation] <;> ring
  rw [h,mul_eq_zero,equation_zero,equation_zero]

theorem exists_rulings [CharP K 2] {B : Raw K} (hb : B.Nonzero) (hd : B.disc = 0) :
    ∃ a b : Option K, ∃ t : K, t ≠ 0 ∧ B = (rulings a b).scale t := by
  rw [disc,CharTwo.add_eq_zero] at hd
  by_cases he : B.e = 0
  · rw [he,zero_mul,eq_comm,mul_eq_zero] at hd
    by_cases ht : B.t = 0
    · by_cases hu : B.u = 0
      · have hf : B.f ≠ 0 := by simpa [Nonzero,he,ht,hu] using hb
        refine ⟨none,none,B.f,hf,?_⟩
        ext <;> simp [rulings,scale,he,ht,hu]
      refine ⟨none,some (-(B.f/B.u)),B.u,hu,?_⟩
      ext <;> simp [rulings,scale,he,ht]
      field_simp
    have hu := hd.resolve_left ht
    refine ⟨some (-(B.f/B.t)),none,B.t,ht,?_⟩
    ext <;> simp [rulings,scale,he,hu]
    field_simp
  refine ⟨some (-(B.u/B.e)),some (-(B.t/B.e)),B.e,he,?_⟩
  ext <;> simp [rulings,scale] <;> field_simp
  grind

end Raw

variable [DecidableEq K] [DecidableEq G]

namespace Chart

theorem count_mates (D : Chart G K) (U T : G) :
    D.multiplicity T (direction (D.jet U).value) = ({U,D.mate U} : Multiset G).count T := by
  have h := D.multiplicity_pair T U _ rfl
  change _ = (U ::ₘ {D.mate U} : Multiset G).count T
  rw [Multiset.count_cons,Multiset.count_singleton]
  split_ifs at h ⊢ <;> grind

end Chart

namespace Covers

variable (D : Covers G K) {s : Multiset G}

theorem rulings_iff (hs : s.card ≤ 4) (a b : Option K) :
    D.Vanishes (Raw.rulings a b) s ↔
    ∀ P, s.count P ≤ D.left.multiplicity P a + D.right.multiplicity P b := by
  have h (P : G) :
      (Covers.section (Raw.rulings a b) (D.left.jet P).toSeries
        (D.right.jet P).toSeries).order =
        ↑(D.left.multiplicity P a + D.right.multiplicity P b) := by
    rw [Raw.rulings_section,order_mul,
      D.left.order_cut P a (Jet.coord_toSeries _),
      D.right.order_cut P b (Jet.coord_toSeries _),Nat.cast_add]
  constructor
  · intro hv P
    rw [← ENat.natCast_le_natCast,← h]
    apply nat_le_order
    intro n hn
    have hn' := hn.trans_le ((Multiset.count_le_card P s).trans hs)
    rw [D.coeff_section _ _ (Jet.coord_toSeries _) (Jet.coord_toSeries _) hn']
    exact hv P n hn
  intro hv P n hn
  have hn' := hn.trans_le ((Multiset.count_le_card P s).trans hs)
  rw [← D.coeff_section _ _ (Jet.coord_toSeries _) (Jet.coord_toSeries _) hn']
  apply coeff_of_lt_order
  rw [h,ENat.natCast_lt_natCast]
  exact hn.trans_le (hv P)

theorem rulings_four (A B : G) :
    D.Vanishes (Raw.rulings (direction (D.left.jet A).value)
      (direction (D.right.jet B).value)) (four A (D.left.mate A) B (D.right.mate B)) := by
  rw [D.rulings_iff (by simp [four])]
  intro P
  rw [four_eq,Multiset.count_add,D.left.count_mates,D.right.count_mates]

private theorem small_of_one_fiber (U : Chart G K) (x : Option K)
    (h : ∀ P, s.count P ≤ U.multiplicity P x) : s.card ≤ 2 := by
  by_cases hx : ∃ Q, direction (U.jet Q).value = x
  · obtain ⟨Q,rfl⟩ := hx
    have he : s ≤ ({Q,U.mate Q} : Multiset G) := by
      apply Multiset.le_iff_count.mpr
      intro P
      rw [← U.count_mates]
      exact h P
    simpa using Multiset.card_le_card he
  push Not at hx
  have he : s ≤ (0 : Multiset G) := by
    apply Multiset.le_iff_count.mpr
    intro P
    simpa [Chart.multiplicity,hx] using h P
  exact (Multiset.card_le_card he).trans (by simp)

theorem rulings_pair_iff (hs : s.card = 4) (a b : Option K) :
    D.Vanishes (Raw.rulings a b) s ↔
      ∃ U V, s = four U (D.left.mate U) V (D.right.mate V) ∧
        direction (D.left.jet U).value = a ∧ direction (D.right.jet V).value = b := by
  constructor
  · intro hv
    have h := (D.rulings_iff hs.le a b).mp hv
    have ha : ∃ U, direction (D.left.jet U).value = a := by
      by_contra! hn
      have ht := small_of_one_fiber (s:=s) D.right b (fun P => by
        simpa only [Chart.multiplicity,if_neg (hn P),zero_add] using h P)
      omega
    have hb : ∃ V, direction (D.right.jet V).value = b := by
      by_contra! hn
      have ht := small_of_one_fiber (s:=s) D.left a (fun P => by
        simpa only [Chart.multiplicity,if_neg (hn P),add_zero] using h P)
      omega
    obtain ⟨U,rfl⟩ := ha
    obtain ⟨V,rfl⟩ := hb
    refine ⟨U,V,Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr ?_) ?_,rfl,rfl⟩
    · intro P
      rw [four_eq,Multiset.count_add,← D.left.count_mates,← D.right.count_mates]
      exact h P
    simp [four,hs]
  rintro ⟨U,V,rfl,rfl,rfl⟩
  exact D.rulings_four U V

variable {D} {P Q R S U V : G} {B : Raw K}

theorem scale_rulings (hb : B.Nonzero) (hv : D.Vanishes B (four P Q R S))
    (h : four P Q R S = four U (D.left.mate U) V (D.right.mate V)) :
    ∃ t : K, t ≠ 0 ∧ B = (Raw.rulings (direction (D.left.jet U).value)
      (direction (D.right.jet V).value)).scale t := by
  have h' := D.rulings_four U V
  rw [← h] at h'
  obtain ⟨t,ht,he⟩ := D.through_scale P Q R S hb hv
  obtain ⟨u,hu,hf⟩ := D.through_scale P Q R S (Raw.rulings_ne _ _) h'
  refine ⟨t⁻¹*u,mul_ne_zero (inv_ne_zero ht) hu,?_⟩
  have hg := congrArg (fun W : Raw K => W.scale t⁻¹) (he.symm.trans hf)
  rwa [Raw.scale_scale,Raw.scale_scale,inv_mul_cancel₀ ht,Raw.scale_one] at hg

theorem eval_rulings (hb : B.Nonzero) (hv : D.Vanishes B (four P Q R S))
    (h : four P Q R S = four U (D.left.mate U) V (D.right.mate V)) (x y : Option K) :
    B.eval x y = 0 ↔
      x = direction (D.left.jet U).value ∨ y = direction (D.right.jet V).value := by
  obtain ⟨t,ht,rfl⟩ := scale_rulings hb hv h
  rw [Raw.scale_eval,mul_eq_zero,or_iff_right ht,Raw.rulings_eval]

/-- Intrinsic tangency criterion for the plane of a degree-four divisor.
No choice of an algebraic closure or representatives for directions is needed. -/
theorem zero_disc_iff [CharP K 2] (hb : B.Nonzero) (hv : D.Vanishes B (four P Q R S)) :
    B.disc = 0 ↔ ∃ U V, four P Q R S = four U (D.left.mate U) V (D.right.mate V) := by
  constructor
  · intro hd
    obtain ⟨a,b,t,ht,rfl⟩ := Raw.exists_rulings hb hd
    have h := hv.scale t⁻¹
    rw [Raw.scale_scale,inv_mul_cancel₀ ht,Raw.scale_one] at h
    obtain ⟨U,V,he,_⟩ := (D.rulings_pair_iff (by simp [four]) a b).mp h
    exact ⟨U,V,he⟩
  rintro ⟨U,V,h⟩
  obtain ⟨t,_,rfl⟩ := scale_rulings hb hv h
  rw [Raw.scale_disc,Raw.rulings_disc,mul_zero]

end Covers

end BinaryCircle.Plane

end
