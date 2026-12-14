import BinarySecant.Edges
import BinarySecant.MatchGraph

/-!
# Rank-one forms and mixed polar incidence

An incident row together with an incident column determines a nonzero
bilinear form up to scale. In characteristic two its polar pairing with
any second form is the evaluation at the crossing, up to the same scale.
All projective coordinates, including infinity, are covered.
-/

namespace BinarySecant.EdgePolar

open BinaryCircle.Plane

variable {K : Type*} [Field K]

/-- Evaluation of a line vanishing at a prescribed point. -/
def line : Option K → Option K → K
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some a, some i => i+a

/-- A normalized tensor product of two vanishing lines. -/
def rankOne : Option K → Option K → Raw K
  | none, none => ⟨0,0,0,1⟩
  | none, some b => ⟨0,0,1,b⟩
  | some a, none => ⟨0,1,0,a⟩
  | some a, some b => ⟨1,b,a,a*b⟩

theorem eval_rankOne (a b i j : Option K) :
    (rankOne a b).eval i j = line a i * line b j := by
  cases a <;> cases b <;> cases i <;> cases j <;>
    simp only [Raw.eval,rankOne,line] <;> ring

theorem polar_rankOne (a b : Option K) (G : Raw K) :
    polar (rankOne a b) G = G.eval a b := by
  cases a <;> cases b <;> simp only [polar,rankOne,Raw.eval] <;> ring

theorem polar_scale (F G : Raw K) (c : K) :
    polar (F.scale c) G = c * polar F G := by
  simp only [Raw.scale,polar]
  ring

theorem polar_comm (F G : Raw K) : polar F G = polar G F := by
  unfold polar
  ring

theorem polar_similar {F : Raw K} {a b : Option K}
    (h : similar F (rankOne a b)) (G : Raw K) :
    polar F G = 0 ↔ G.eval a b = 0 := by
  obtain ⟨c,hc,rfl⟩ := h
  rw [polar_scale,polar_rankOne,mul_eq_zero,or_iff_right hc]

variable [CharP K 2]

theorem line_zero (a i : Option K) : line a i = 0 ↔ i = a := by
  cases a <;> cases i <;> simp [line,CharTwo.add_eq_zero]

/-- A boundary form is uniquely determined up to a nonzero factor by
the union of a row with a column. -/
theorem edge_iff {F : Raw K} {a b : Option K} :
    (∀ i j, F.eval i j = 0 ↔ i = a ∨ j = b) ↔ similar F (rankOne a b) := by
  constructor
  · intro h
    have hi (j) : F.eval a j = 0 := (h _ _).mpr (.inl rfl)
    have hj (i) : F.eval i b = 0 := (h _ _).mpr (.inr rfl)
    have hn (i j) (u : i ≠ a) (v : j ≠ b) : F.eval i j ≠ 0 :=
      fun e => ((h _ _).mp e).elim u v
    cases a with
    | none =>
      have he : F.e = 0 := hi none
      have ht : F.t = 0 := by simpa [Raw.eval] using hi (some 0)
      cases b with
      | none =>
        have hu : F.u = 0 := by simpa [Raw.eval] using hj (some 0)
        have hf : F.f ≠ 0 := by simpa [Raw.eval] using hn (some 0) (some 0) (by simp) (by simp)
        refine ⟨F.f,hf,?_⟩
        ext <;> simp [Raw.scale,rankOne,he,ht,hu]
      | some b =>
        have hu : F.u ≠ 0 := by simpa [Raw.eval] using hn (some 0) none (by simp) (by simp)
        have hf : F.u*b = F.f := by simpa [Raw.eval,CharTwo.add_eq_zero] using hj (some 0)
        refine ⟨F.u,hu,?_⟩
        ext <;> simp [Raw.scale,rankOne,he,ht,hf]
    | some a =>
      have hu : F.e*a = F.u := by simpa [Raw.eval,CharTwo.add_eq_zero] using hi none
      have hf : F.t*a = F.f := by simpa [Raw.eval,CharTwo.add_eq_zero] using hi (some 0)
      cases b with
      | none =>
        have he : F.e = 0 := hj none
        have ht : F.t ≠ 0 := by simpa [Raw.eval] using hn none (some 0) (by simp) (by simp)
        refine ⟨F.t,ht,?_⟩
        ext <;> simp [Raw.scale,rankOne,← hu,he,hf]
      | some b =>
        have he : F.e ≠ 0 := hn none none (by simp) (by simp)
        have ht : F.e*b = F.t := by simpa [Raw.eval,CharTwo.add_eq_zero] using hj none
        refine ⟨F.e,he,?_⟩
        ext <;> simp only [Raw.scale,rankOne,← hu,← hf,← ht] <;> ring
  · rintro ⟨c,hc,rfl⟩ i j
    rw [Raw.scale_eval,eval_rankOne,mul_eq_zero,or_iff_right hc,mul_eq_zero,line_zero,line_zero]

theorem polar_zero {F : Raw K} {a b : Option K}
    (h : ∀ i j, F.eval i j = 0 ↔ i = a ∨ j = b) (G : Raw K) :
    polar F G = 0 ↔ G.eval a b = 0 :=
  polar_similar (edge_iff.mp h) G

variable [DecidableEq K]

theorem polar_perm {F : Raw K} {a b : Option K}
    (h : ∀ i j, F.eval i j = 0 ↔ i = a ∨ j = b)
    (G : Raw K) (hG : singular G ≠ 0) :
    polar F G = 0 ↔ Match.perm G hG a = b := by
  rw [polar_zero h G,Match.graph hG,eq_comm]
  rfl

end BinarySecant.EdgePolar
