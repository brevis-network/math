import BinaryCircle.BoundaryProfile
import BinaryCircle.Other

/-!
# Geometric types and the right side of an upper modification equation

The two dimension functions m and m' have a common normalized
determinant. For the upper modification at a we translate the second
profile by a, so its determinant is shifted by 2a. Reduction of the
lifted character is taken with the opposite exponent convention.
-/

noncomputable section

namespace BinaryCircle.Modifications

open Boundary
open Multiset (replicate)

variable {T Γ X I R S E O : Type*} [AddCommGroup T] [AddCommGroup Γ]
    [CommRing R] [CommRing S] [AddAction T E] [AddAction T O] {q : ℕ}
    (M : Modifications q T X E O) (D : Data T Γ X I R) {u : Rˣ}

/-- Translation of the degree-zero line labels by a rational class. -/
def moved (a : T) (m : Γ → ℕ) (x : Γ) := m (x-D.ι a)

/-- A semistable profile includes the determinant. An unstable bundle
has the same Hom dimension for all degree-zero line labels. -/
def Realizes (δ : T) (m : Γ → ℕ) : Option (Semistable T Γ) → Prop
  | none => ∃ r : ℕ, ∀ t, m t=r
  | some A => A.Profile D m ∧ A.det D = D.ι δ

/-- The geometric cases at an exceptional source or a special flag.
The two optional labels describe the source and the modified bundle.
There is no spherical or circle variable in this list. -/
inductive Special (j : Bool) (a : T) : Option (Semistable T Γ) →
    Option (Semistable T Γ) → Multiset (Target T X) → Prop
  | alignedPair (t w : T) : Special j a (some (.pair t w)) none
      (replicate (q-1) (.stable (D.z j t)) + {.zero} + {.rational t})
  | alignedExtension (t : T) : Special j a (some (.self t false)) none
      (replicate q (.stable (D.z j t)) + {.zero})
  | alignedRepeated (t : T) : Special j a (some (.self t true)) none
      (replicate q (.rational t) + {.zero})
  | transverseRepeated (t : T) : Special j a (some (.self t true))
      (some (.conj (D.ι (t+a) + D.A))) (replicate (q+1) (.outside t))
  | vanishing : Special j a none none (replicate (q+1) .zero)
  | transversePair (t w : T) : Special j a none (some (.pair t w))
      (replicate (q-1) (.outside t) + {.zero} + {.rational t})
  | transverseSplit (t : T) : Special j a none (some (.self t true))
      (replicate q (.rational t) + {.zero})
  | transverseExtension (t : T) : Special j a none (some (.self t false))
      (replicate q (.outside t) + {.zero})

variable [Fintype Γ] [DecidableEq Γ]

/-- The actual right-hand side is obtained by reducing a sum of
spherical values over the larger coefficient ring. -/
def rhs (ρ : S →+* R) (χ : Γ → Sˣ) (m m' : E → Γ → ℕ) (w : E) : R :=
  ρ (phi (q:S) χ D.σ (D.ι (M.detEven w)) (m w) +
      phi (q:S) χ D.σ (D.ι (M.detEven w)) (m' w))

/-- The same spherical value written in circle coordinates. -/
def reduced (q : ℕ) (δ : T) (m : Γ → ℕ) : R :=
  phi (q:R) (fun t => (D.χ t)⁻¹) D.σ (D.ι δ) m

variable {M D} {ρ : S →+* R} {χ : Γ → Sˣ} {m m' : E → Γ → ℕ}

omit [Fintype Γ] [DecidableEq Γ] [AddCommGroup T] [AddCommGroup Γ]
    [AddAction T E] [AddAction T O] in
private theorem map_f (ρ : S →+* R) (q n : ℕ) : ρ (f (q:S) n)=f (q:R) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [f_succ,f_succ,map_sub,map_one,map_mul,map_natCast,ih]

theorem rhs_reduced (hχ : ∀ t, ρ (χ t).val = ((D.χ t)⁻¹).val)
    (M : Modifications q T X E O) (m m' : E → Γ → ℕ) (w : E) :
    M.rhs D ρ χ m m' w =
      reduced D q (M.detEven w) (m w) + reduced D q (M.detEven w) (m' w) := by
  simp only [rhs,reduced,phi,map_add,map_neg,map_sum,map_mul,hχ,map_f]

theorem reduced_twist (H : D.Valid q u) {a δ : T} {n n' : Γ → ℕ}
    (hm : ∀ x, n' (x+D.ι a) = n x) :
    reduced D q (δ+2 • a) n' = reduced D q δ n := by
  rw [reduced,reduced,two_nsmul,map_add,map_add]
  exact phi_twist _ _ _ _ _ _ _ (fun x y => by rw [H.add,mul_inv])
    ((D.fixed _).mpr ⟨a,rfl⟩) (by simp [H.trivial]) hm

omit [Fintype Γ] [DecidableEq Γ] in
private theorem shifted_det {δ b a : T} (h : δ+a=b) :
    δ=b-a ∧ δ+2 • a=b+a := by
  subst b
  rw [two_nsmul,add_assoc,add_sub_cancel_right]
  exact ⟨rfl,rfl⟩

theorem rhs_of_det (H : D.Valid q u) (hχ : ∀ t, ρ (χ t).val = ((D.χ t)⁻¹).val)
    (m m' : E → Γ → ℕ) {w : E} {j : Bool} {a : T} (hw : M.detEven w + a = D.b j) :
    M.rhs D ρ χ m m' w =
      reduced D q (D.b j-a) (m w) + reduced D q (D.b j+a) (moved D a (m' w)) := by
  have ht : reduced D q (M.detEven w+2 • a) (moved D a (m' w)) =
      reduced D q (M.detEven w) (m' w) :=
    reduced_twist H (fun t => by rw [moved,add_sub_cancel_right])
  rw [rhs_reduced hχ,← ht,(shifted_det hw).2,(shifted_det hw).1]

theorem rhs_invariant (H : D.Valid q u) (hχ : ∀ t, ρ (χ t).val = ((D.χ t)⁻¹).val)
    (hm : ∀ a w t, m (a +ᵥ w) (t+D.ι a) = m w t)
    (hm' : ∀ a w t, m' (a +ᵥ w) (t+D.ι a) = m' w t)
    (a : T) (w : E) :
    M.rhs D ρ χ m m' (a +ᵥ w) = M.rhs D ρ χ m m' w := by
  rw [rhs_reduced hχ,rhs_reduced hχ,M.twist_det,reduced_twist H (hm a w),
    reduced_twist H (hm' a w)]

/-- The numerical value associated to a geometric type. -/
def kindValue (D : Data T Γ X I R) (q : ℕ) : Option (Semistable T Γ) → R
  | none => 0
  | some W => W.phi D q

theorem Realizes.reduced_eq (H : D.Valid q u) (hu : IsUnit ((q:R)-1))
    {A : Option (Semistable T Γ)} {δ : T} {n : Γ → ℕ} (h : Realizes D δ n A) :
    reduced D q δ n = kindValue D q A := by
  cases A with
  | none =>
    obtain ⟨r,hr⟩ := h
    have hm : IsUnit (((D.χ D.A)⁻¹).val - 1) := by
      rw [H.marked,← inv_pow,inv_inv,Units.val_pow_eq_pow_val,H.square]
      exact hu
    exact phi_unstable _ _ _ _ _ (zero_sum _ (fun x y => by rw [H.add,mul_inv])
      D.σ H.anti hm _) (fun t _ => hr t)
  | some W =>
    obtain ⟨hp,hd⟩ := h
    rw [reduced,← hd,hp.phi_inv H]
    rfl

end BinaryCircle.Modifications
