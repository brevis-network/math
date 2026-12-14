import BinaryHecke.NeighborPair
import BinaryHecke.SphericalValues

/-!
# The bounded matrix from normalized modifications

A row of the Hecke sum is specified by its neighbor list with repetitions.
The signs of the integral weights are computed from the central twist.
At the marked point the sign equation uses the difference of the two
normalized values. The resulting matrices are natural in the modulus.
-/

namespace BinaryHecke

open Module Neighbors Spherical

universe u

/-- Normalized bundle classes and the one-step modifications needed to
form the global system. The ambient collection of classes may be infinite.
The input lists in the finite computation only use the indicated tests. -/
structure BundleRows (F X I : Type*) where
  Ω : Type u
  [dec : DecidableEq Ω]
  height : Boundary.Height Ω
  ι : F ↪ Ω
  columns : List F
  all : ∀ c, c ∈ columns
  cols : ∀ x, height.r x ≤ 1 ↔ x ∈ Set.range ι
  test : X → Ω
  cover : ∀ x, height.tested x → x ∈ Set.range test
  split : F
  nonsplit : F
  reverse : Ω → Ω
  involution : Function.Involutive reverse
  reverse_degree : ∀ x, height.j (reverse x) = height.j x
  reverse_neighbor : ∀ x, height.neighbor 2 x (reverse x)
  d : I → ℕ
  positive : ∀ i, 0 < d i
  small : ∀ i, d i ≤ 11
  neighbors : I → Ω → List Ω
  modification : ∀ i x y, y ∈ neighbors i x → height.neighbor (d i) x y
  commute : ∀ i x, (neighbors i (reverse x)).Perm ((neighbors i x).map reverse)
  shift : I → ℕ
  second : I
  third : I
  deg₂ : d second = 2
  deg₃ : d third = 2
  move₂ : shift second = 2 * 2
  move₃ : shift third = 2 * 3

attribute [instance] BundleRows.dec

namespace BundleRows

variable {F X I R : Type*} [CommRing R] (D : BundleRows F X I)

/-- The tensor power of the degree-one line used after the modification. -/
def twist (i : I) (x : D.Ω) : ℕ :=
  ((D.d i : ℤ) - D.height.j x + 1).toNat / 2

theorem twist_eq (i : I) (x y : D.Ω) (a : ℤ)
    (he : D.height.j y = D.height.j x - D.d i + 2*a) :
    (D.twist i x : ℤ) = a := by
  have h := D.height.shift he
  have hx := D.height.normal x
  unfold twist
  omega

/-- The lower modification at the marked point has twisting exponent one. -/
def signEdges (x : D.Ω) : List (D.Ω × ℤ) :=
  [(D.reverse x, -1), (x, 1)]

def opEdges (i : I) (x : D.Ω) : List (D.Ω × ℤ) :=
  (D.neighbors i x).map (fun y => (y,(-1 : ℤ) ^ D.twist i x))

theorem sign_neighbor (x : D.Ω) :
    ∀ e ∈ D.signEdges x, x = e.1 ∨ D.height.neighbor 2 x e.1 := by
  intro e he
  simp only [signEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact Or.inr (D.reverse_neighbor x)
  · exact Or.inl rfl

theorem op_neighbor (i : I) (x : D.Ω) :
    ∀ e ∈ D.opEdges i x, D.height.neighbor (D.d i) x e.1 := by
  intro e he
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
  exact D.modification i x y hy

/-- Atkin-Lehner on normalized values, including its central sign. -/
def atkin (R : Type*) [CommRing R] : End R (D.Ω → R) := -LinearMap.funLeft R R D.reverse

theorem atkin_apply (f : D.Ω → R) (x : D.Ω) : D.atkin R f x = -f (D.reverse x) := rfl

theorem atkin_involutive (R : Type*) [CommRing R] : Function.Involutive (D.atkin R) := by
  intro f
  funext x
  rw [atkin_apply,atkin_apply,D.involution,neg_neg]

theorem sign_sum (f : D.Ω → R) :
    operator (castEdges R D.signEdges) f = D.atkin R f + f := by
  funext x
  rw [operator_apply, Pi.add_apply, atkin_apply]
  simp [castEdges,signEdges]

/-- Unnormalized sum of the integer-weighted modifications. -/
abbrev hecke (R : Type*) [CommRing R] (i : I) :=
  operator (castEdges R (D.opEdges i))

theorem hecke_apply (i : I) (f : D.Ω → R) (x : D.Ω) :
    D.hecke R i f x =
      ((D.neighbors i x).map fun y => (-1 : R) ^ D.twist i x * f y).sum := by
  rw [hecke,operator_apply]
  simp [castEdges, opEdges, List.map_map, Function.comp_def]

theorem hecke_commute (i : I) (f : D.Ω → R) :
    D.atkin R (D.hecke R i f) = D.hecke R i (D.atkin R f) := by
  funext x
  have htw : D.twist i (D.reverse x) = D.twist i x := by rw [twist, twist, D.reverse_degree]
  rw [atkin_apply, hecke_apply, hecke_apply, htw,
    ((D.commute i x).map (fun y => (-1 : R) ^ D.twist i x * f y)).sum_eq]
  simp only [List.map_map, Function.comp_def, atkin_apply, mul_neg]
  induction D.neighbors i x with
  | nil => simp
  | cons y l ih => simp [ih,add_comm]

variable [DecidableEq F]

/-- Construction over the single composite modulus. Evaluating a row
uses the neighbor list only at its source. -/
def system (s q N L : ℕ) : Sparse.System (ZMod L) F X X I :=
  tested D.ι (column D.ι D.columns) D.signEdges D.opEdges D.test D.split D.nonsplit
    (q : ZMod L)⁻¹ (fun i => oldVal s N (D.d i) (D.shift i) (ZMod L))

/-- All prime-power reductions agree with building the same system at
the corresponding precision. -/
theorem system_map {s q N L m : ℕ} (π : ZMod L →+* ZMod m)
    (hq : IsUnit (q : ZMod L)) :
    (D.system s q N L).map π = D.system s q N m := by
  have he : π ((q:ZMod L)⁻¹) = (q:ZMod m)⁻¹ := by
    have hu : IsUnit (q:ZMod m) := by simpa only [map_natCast] using hq.map π
    apply hu.mul_right_cancel
    rw [ZMod.inv_mul_of_unit _ hu]
    simpa only [map_mul,map_natCast,map_one] using congrArg π (ZMod.inv_mul_of_unit _ hq)
  rw [system, tested_natural, he]
  simp only [Function.comp_def, map_oldVal]
  rfl

end BundleRows
end BinaryHecke
