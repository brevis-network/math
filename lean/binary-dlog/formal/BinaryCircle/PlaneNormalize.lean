import BinaryCircle.PlaneRoots

/-!
# Normalization of a bilinear plane fixed up to scale

The conjugate plane interchanges the two variables. If the given
coefficients are already fixed we retain them. Otherwise their sum
with the conjugate gives fixed coefficients differing by a nonzero
scalar. Evaluation and multiplicity tests respect this normalization.
-/

namespace BinaryCircle.Plane

open Finset

/-- A bilinear form in two projective coordinates. -/
@[ext] structure Raw (K : Type*) where
  e : K
  t : K
  u : K
  f : K
  deriving DecidableEq

variable {q : ℕ} {K : Type*} [Field K]

def frob (q : ℕ) (x : Option K) : Option K := x.map (· ^ q)

namespace Raw

def eval (A : Raw K) : Option K → Option K → K
  | some x, some y => A.e*x*y + A.t*x + A.u*y + A.f
  | none, some y => A.e*y + A.t
  | some x, none => A.e*x + A.u
  | none, none => A.e

def disc (A : Raw K) := A.e*A.f + A.t*A.u

def Nonzero (A : Raw K) : Prop := A.e ≠ 0 ∨ A.t ≠ 0 ∨ A.u ≠ 0 ∨ A.f ≠ 0

def star (A : Raw K) (q : ℕ) : Raw K := ⟨A.e^q,A.u^q,A.t^q,A.f^q⟩

def scale (A : Raw K) (c : K) : Raw K := ⟨c*A.e,c*A.t,c*A.u,c*A.f⟩

def Compatible (A : Raw K) (q : ℕ) : Prop := ∃ c : K, c ≠ 0 ∧ A.star q = A.scale c

def fixed [DecidableEq K] (A : Raw K) (q : ℕ) : Raw K :=
  if A.star q = A then A else ⟨A.e+A.e^q,A.t+A.u^q,A.u+A.t^q,A.f+A.f^q⟩

def mult [DecidableEq K] (A : Raw K) (q : ℕ) (x : Option K) : ℕ :=
  if A.eval x (frob q x) = 0 then (if A.disc = 0 then q+1 else 1) else 0

theorem scale_eval (A : Raw K) (c : K) (x y : Option K) :
    (A.scale c).eval x y = c * A.eval x y := by
  cases x <;> cases y <;> simp only [scale,eval] <;> ring

theorem scale_disc (A : Raw K) (c : K) : (A.scale c).disc = c^2 * A.disc := by
  simp only [scale,disc]
  ring

theorem Nonzero.scale {A : Raw K} (hn : A.Nonzero) {c : K} (hc : c ≠ 0) :
    (A.scale c).Nonzero := by
  simpa only [Nonzero,Raw.scale,ne_eq,mul_eq_zero,hc,false_or] using hn

theorem scale_mult [DecidableEq K] (A : Raw K) {c : K} (hc : c ≠ 0) (x : Option K) :
    (A.scale c).mult q x = A.mult q x := by
  simp [mult,scale_eval,scale_disc,hc]

theorem star_eval [CharP K 2] (A : Raw K) (hp : ∃ n : ℕ, q = 2^n)
    (x y : Option K) :
    (A.star q).eval (frob q y) (frob q x) = (A.eval x y)^q := by
  cases x <;> cases y <;>
    simp only [frob,Option.map_none,Option.map_some,star,eval,Plane.add_pow hp,mul_pow]
  ring

variable [DecidableEq K] [CharP K 2]

theorem fixed_scale (A : Raw K) (hc : A.Compatible q) :
    ∃ c : K, c ≠ 0 ∧ A.fixed q = A.scale c := by
  obtain ⟨a,_,ha⟩ := hc
  unfold fixed
  split
  · exact ⟨1,one_ne_zero,by ext <;> simp [scale]⟩
  next h =>
    have hn : 1+a ≠ 0 := by
      intro hz
      have he : a = 1 := (CharTwo.add_eq_zero.mp hz).symm
      rw [he] at ha
      exact h (ha.trans (by ext <;> simp [scale]))
    refine ⟨1+a,hn,?_⟩
    have h₁ : A.e^q = a*A.e := congrArg Raw.e ha
    have h₂ : A.u^q = a*A.t := congrArg Raw.t ha
    have h₃ : A.t^q = a*A.u := congrArg Raw.u ha
    have h₄ : A.f^q = a*A.f := congrArg Raw.f ha
    simp only [scale,h₁,h₂,h₃,h₄,add_mul,one_mul]

variable [Fintype K]

theorem fixed_star (A : Raw K) (hp : ∃ n : ℕ, q = 2^n)
    (hK : Fintype.card K = q^2) : (A.fixed q).star q = A.fixed q := by
  unfold fixed
  split
  next h => exact h
  · ext <;> simp only [star,Plane.add_pow hp,pow_twice hK] <;> apply add_comm

/-- Produce normalized coefficients using a single comparison and
componentwise additions. -/
def normalize (A : Raw K) (hp : ∃ n : ℕ, q = 2^n) (hK : Fintype.card K = q^2)
    (hn : A.Nonzero) (hc : A.Compatible q) : Form q K := by
  let D := A.fixed q
  have hf : D.star q = D := A.fixed_star hp hK
  refine ⟨D.e,D.t,D.f,congrArg Raw.e hf,congrArg Raw.f hf,?_⟩
  obtain ⟨c,hne,he⟩ := A.fixed_scale hc
  have hu : D.t^q = D.u := congrArg Raw.u hf
  have hz : D.Nonzero := by unfold D; rw [he]; exact hn.scale hne
  rcases hz with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inl (fun ht => h ?_))
    obtain ⟨n,rfl⟩ := hp
    rw [← hu,ht,zero_pow (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0))]
  · exact Or.inr (Or.inr h)

end Raw

namespace Form

def raw (B : Form q K) : Raw K := ⟨B.e,B.t,B.t^q,B.f⟩

theorem raw_eval (B : Form q K) (x : Option K) :
    B.raw.eval x (frob q x) = B.eval x := by
  cases x with
  | none => rfl
  | some x =>
    simp only [raw,Raw.eval,eval,frob,Option.map_some,pow_succ]
    ring

theorem raw_disc (B : Form q K) : B.raw.disc = B.disc := by
  simp only [raw,Raw.disc,disc,pow_succ']

theorem raw_mult [DecidableEq K] (B : Form q K) (x : Option K) :
    B.raw.mult q x = B.mult x := by
  rw [Raw.mult,raw_eval,raw_disc,mult]

end Form

namespace Raw

variable [CharP K 2] [DecidableEq K] [Fintype K]
  (A : Raw K) (hp : ∃ n : ℕ, q = 2^n) (hK : Fintype.card K = q^2)
  (hn : A.Nonzero) (hc : A.Compatible q)

theorem normalize_raw : (A.normalize hp hK hn hc).raw = A.fixed q := by
  have hu : (A.fixed q).t^q = (A.fixed q).u := congrArg Raw.u (A.fixed_star hp hK)
  ext <;> simp [normalize,Form.raw,hu]

theorem normalize_scale : ∃ c : K, c ≠ 0 ∧
    (A.normalize hp hK hn hc).raw = A.scale c := by
  rw [normalize_raw]
  exact A.fixed_scale hc

theorem normalize_mult (x : Option K) : (A.normalize hp hK hn hc).mult x = A.mult q x := by
  obtain ⟨_,hn',he⟩ := A.normalize_scale hp hK hn hc
  rw [← Form.raw_mult,he,scale_mult _ hn']

include hp hK hn hc in
theorem total (hq : 1 < q) : (∑ x, A.mult q x) = q+1 := by
  simp_rw [← A.normalize_mult hp hK hn hc]
  exact Form.total _ hq hp hK

end Raw

end BinaryCircle.Plane
