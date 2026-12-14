import BinaryCircle.ShiftDescent

/-!
# Rational coordinates of the geometric double covers

The same two rational functions used for the plane equation give the
pointwise evaluations along every lift away from the fourth extension.
Their invariance under coefficient Frobenius follows from the descent
of the coordinate functions.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open FreeAbelianGroup BinaryHecke.Model Plane Plane.Local
open scoped WeierstrassCurve.Affine

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [Fintype k] [DecidableEq L]
    [CharP k 2] [CharP L 2] [IsAlgClosed L] {A C : k}

variable {E Z K F F₁ A₁ H : Type*}
    [AddCommGroup E] [AddCommGroup Z] [CommGroup K] [CommGroup A₁]
    [AddCommGroup H] [Fintype H] {π₀ : E →+ E}
    {π₁ : Point L A C →+ Point L A C} {ν : Point L A C →+ E} {Q : E}
    {pt : E → Z} {div : F → Z} {div₁ : F₁ → FreeAbelianGroup (Point L A C)}
    {eval : F → K} {q m : ℕ} {κ : H →+ Point L A C} {S : Source π₀ Q pt div eval q m}
    {C₀ : Cover S π₁ ν of (Divisors.conjugate π₁) div₁ κ A₁ Lˣ}
    {T Γ X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
    {D : Data T Γ X I R} {emb : Γ →+ Point L A C}
    (G : GeometricFunctions C₀ ((curve A C)⁄L).FunctionFieldˣ)
    (σ : L ≃+* L) (hw : ((curve A C)⁄L).map σ.toRingHom = (curve A C)⁄L) (hσ : ∀ a : L, σ a = a^q)
    (Y : H → Point L A C) (hy : ∀ i, π₁ (π₁ (π₁ (π₁ (Y i)))) ≠ Y i)
    (hb : G.bar = action σ hw)
    (hv : ∀ z i, G.value z i = At.value (ev (Y i) (ne_zero_of_away (hy i))) z)
    (B : DoubleCover D emb π₁ L q) (hc : C ≠ 0) (hk : Fintype.card k = q)
    (hπ : π₁ = π L A C) (hR : π₁ (emb D.A) = emb D.A)
    (U : Bool → Point L A C) (hU : ∀ j, π L A C (2 • U j) = 2 • U j)
    (hp : ∀ j V, B.proj j V = Plane.cover (coverMatrix (U j) hc) (U j) V)

def coordinates :
    Coordinates (evaluation G σ hw hσ Y (fun i => ne_zero_of_away (hy i)) hb hv) B Y where
  x j := coordFunction (coverMatrix (U j) hc) (U j)
  y j := coordFunction (coverMatrix (U j) hc) (U j - emb D.A)
  x_fixed j := coordFunction_fixed σ hw (by rw [hk]; exact hσ) hc _ _
    (hU j) (coverMatrix_spec (U j) hc (hU j)).2
  y_fixed j := coordFunction_shift_fixed σ hw (by rw [hk]; exact hσ) hc _ _
    (hU j) (by rw [← hπ]; exact hR)
  x_read j i a ha := coordFunction_regular
    (U := Y i) (by rw [← hπ]; exact hy i) (half_quadratic _ (hU j))
    (coverMatrix (U j) hc) ((hp j (Y i)).symm.trans ha)
  y_read j i b hb' := coordFunction_shift_regular
    (U := Y i) (R := emb D.A) (by rw [← hπ]; exact hy i) (half_quadratic _ (hU j))
    (by rw [← hπ]; exact hR) (coverMatrix (U j) hc) ((hp j (Y i+emb D.A)).symm.trans hb')

theorem coordinates_x (j : Bool) :
    (coordinates G σ hw hσ Y hy hb hv B hc hk hπ hR U hU hp).x j =
      coordFunction (coverMatrix (U j) hc) (U j) := rfl

theorem coordinates_y (j : Bool) :
    (coordinates G σ hw hσ Y hy hb hv B hc hk hπ hR U hU hp).y j =
      coordFunction (coverMatrix (U j) hc) (U j - emb D.A) := rfl

end BinaryCircle.Weight.Divisors.Weierstrass
