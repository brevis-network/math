import BinaryHermite.Equations
import BinaryHermite.Isolation
import BinaryHermite.Mask
import BinaryHermite.Multiply
import BinaryHermite.Product
import BinaryHermite.Projection
import BinaryHermite.Sparse
import BinaryHermite.Transfer

/-!
# Divisibility at each safe digit

Both sparse components are polynomials throughout. The complement of
the high digits clears H by a Q-th power, and the complement of Δ does
the same for the differential determinant. No condition on the degree
of a zero of Δ, or on the other digits, enters the one-root theorem.
-/

namespace BinaryHermite.Divisibility

open Polynomial

variable {K : Type*} [Field K] [CharP K 2] [DecidableEq K] {d r Q h : ℕ}
  {η c : K} {μ : Finset K} {R : K → K} {P : K[X]}

/-- The one-root assertion. An arbitrarily high digit at a different
position is allowed. -/
theorem one (p : Size d r Q h) (M : UnitsAt (r*Q) μ)
    (hη : η = 0 ∨ η = 1) (hc : c^(r*Q)=c)
    (b : Fin d → K) (hb : ∀ i, b i ≠ 0) (hi : Function.Injective b)
    (y : Fin d → ℕ) (hy : ∀ i, y i < r*Q) (u : K)
    (hR : ∀ z ∈ Mask.omega (r*Q) μ η c, R z = (actual b y u).eval z)
    (hp : Solves r b (Mask.omega (r*Q) μ η c) R P)
    (hdeg : P.natDegree ≤ (actual b y u).natDegree)
    (i : Fin d) (hsafe : y i/r ≤ Q-13*h) :
    factor (b i) ^ (r*(y i/r-1)) ∣ P := by
  apply Projection.project p b y hb hi P i hsafe
  intro v hv
  obtain ⟨A,eqn⟩ := hp
  obtain ⟨hsub,_,hon⟩ := Mask.omega_spec p M hη hc
  obtain ⟨hD,S,hS,hSdeg,hX,hvS⟩ := eqn.sparse p (fun z hz => M.fixed z (hsub hz))
    y hy u hR hdeg v hv
  obtain ⟨B,hB,hBdeg,hvB⟩ := Fold.exists_B p (c^r) S hS hSdeg
  let b' := fun j => b j ^ r
  let a := fun j => y j / r
  let H := powers b' a
  let J := powers b' (fun j => Q - a j)
  let D := F b' * block r v P
  let G := H * (U Q η (c^r) * (X*S) + X^Q*B)
  have hr : 0 < r := by have := p.hd; have := p.hr; omega
  have ha (j) : a j < Q := (Nat.div_lt_iff_lt_mul hr).mpr
    (by rw [Nat.mul_comm]; exact hy j)
  have hev := Product.G_eval M η (c^r) H S B D hvB (by
    intro T hT ht
    obtain ⟨z,hz,rfl⟩ := hon T hT ht
    exact hvS z hz)
  have hg := Product.G_degree p b' a ha η (c^r) S B hSdeg hBdeg
  have heq := Isolation.isolate p M η (c^r) G D hg hD hev
  have hw := Multiply.sparse p η (c^r) (Product.powers_mul p b' a ha) hX hB
    (show G = _ from rfl)
  obtain ⟨ht₁,ht₂⟩ := Transfer.both p hD (Product.complement_degree p b' a ha) heq hw
  exact Local.local_dvd p (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero r (hb i))))
    (Projection.j_dvd p b y hb i hsafe) ht₁ ht₂

/-- Once all high digits are below the threshold, every solution no
larger than the true polynomial is that polynomial. -/
theorem all (p : Size d r Q h) (M : UnitsAt (r*Q) μ)
    (hη : η = 0 ∨ η = 1) (hc : c^(r*Q)=c)
    (b : Fin d → K) (hb : ∀ i, b i ≠ 0) (hi : Function.Injective b)
    (y : Fin d → ℕ) (hy : ∀ i, y i < r*Q) (u : K)
    (hR : ∀ z ∈ Mask.omega (r*Q) μ η c, R z = (actual b y u).eval z)
    (hp : Solves r b (Mask.omega (r*Q) μ η c) R P)
    (hdeg : P.natDegree ≤ (actual b y u).natDegree)
    (hn : ∀ z ∈ Mask.omega (r*Q) μ η c, ∀ i, (factor (b i)).eval z ≠ 0)
    (hsafe : ∀ i, y i/r ≤ Q-13*h) : P = actual b y u := by
  have hr : 0 < r := by have := p.hd; have := p.hr; omega
  exact Projection.unique p b y hi u P _ (Mask.omega_spec p M hη hc).2.1 hn
    (fun z hz => (hp.eval_eq hr hz).trans (hR z hz)) hdeg
    (fun i => one p M hη hc b hb hi y hy u hR hp hdeg i (hsafe i))

end BinaryHermite.Divisibility
