import BinaryCircle.MobiusDivisor
import BinaryCircle.GeometricSection
import BinaryCircle.ShiftCoordinates

/-!
# Divisor calculations for a row of the finite plan

The half-point and projective labels determine the actual fibers,
including infinity and both copies of a ramified point. Substitution
of the normalized row equation in the translated coordinates yields
the required plane divisor, with its poles translated by −R*.
-/

noncomputable section

namespace BinaryCircle.Weight.Divisors.Weierstrass

open BinaryHecke.Model FreeAbelianGroup Plane Plane.Local
open scoped WeierstrassCurve.Affine

theorem coefficient_principal {L : Type*} [Field L] (W : WeierstrassCurve.Affine L)
    (a : L) (ha : a ≠ 0) : Principal Rep (coefficient W a) 0 := by
  classical
  let u := Units.mk0 a ha
  have h := (Represents.one (id : W.Point → W.Point)).scale u
  rw [mul_one] at h
  exact ⟨scalar W u,rfl,h,map_zero _⟩

variable {k J L T Γ I R : Type} [Field k] [Field J] [Field L]
    [Algebra k L] [Algebra J L] [Fintype k] [DecidableEq J] [DecidableEq L]
    [CharP k 2] [CharP L 2] [IsAlgClosed L]
    [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
    {A C : k} {q : ℕ} {π₁ : Point L A C →+ Point L A C}
    {emb : Γ →+ Point L A C} {D : Data T Γ (Option J) I R}
    (P : DoubleCover D emb π₁ L q) (hc : C ≠ 0) (H : Point L A C) (j : Bool)
    (hh : 2 • H = branch D emb (P.center j) j)
    (hp : ∀ U, P.proj j U = Plane.cover (coverMatrix H hc) H U)

include hh hp in
omit [DecidableEq J] in
theorem row_fiber (hl : ∀ x, P.label x = x.map (algebraMap J L))
    (V : Point L A C) (hv : V ≠ 0) (a : J) :
    Principal Rep (coordFunction (coverMatrix H hc) H -
      coefficient ((curve A C)⁄L) (algebraMap J L a))
      ((P.fibers of).fiber j (some a) - (P.fibers of).poles j) := by
  have hf (x) : Plane.cover (coverMatrix H hc) H (P.point j x) = P.label x :=
    (hp _).symm.trans (P.point_value j x)
  have h := coord_divisor hc (coverMatrix H hc) H (P.point j (some a))
    (P.point j P.infinity) V hv (algebraMap J L a)
    ((hf _).trans (hl (some a))) ((hf _).trans P.infinity_eq)
  rw [hh] at h
  exact h

include hh hp in
omit [Field J] [Algebra J L] [DecidableEq J] in
theorem row_plane (hr : emb D.A ≠ -emb D.A) (a : T) (i l : I) (B : Raw L)
    (hn : B.Nonzero)
    (hv : let p := D.pair (D.b j-a) i
          let r := D.pair (D.b j+a) l
          let f := fun z => emb z - emb (P.center j)
          (originCharts hc H (emb D.A) hr).Vanishes B (four (f p.1) (f p.2) (f r.1) (f r.2)))
    (z : ((curve A C)⁄L).FunctionFieldˣ)
    (hz : z.val = form (coefficient ((curve A C)⁄L)) B (coordFunction (coverMatrix H hc) H)
      (coordFunction (coverMatrix H hc) (H-emb D.A))) :
    Rep z ((P.fibers of).plane j a i l) := by
  have hnR : emb D.A ≠ 0 := by intro h; exact hr (by rw [h,neg_zero])
  obtain ⟨U,hU⟩ := half_point hc (emb D.A) hnR
  have hi := (hp _).symm.trans ((P.point_value j P.infinity).trans P.infinity_eq)
  let p := D.pair (D.b j-a) i
  let r := D.pair (D.b j+a) l
  let f := fun z => emb z - emb (P.center j)
  have he := plane_divisor hc (coverMatrix H hc) H (emb D.A) U hr hU
    (f p.1) (f p.2) (f r.1) (f r.2) B hn hv (P.point j P.infinity) hi z hz
  have hfour : finiteDiv (four (f p.1) (f p.2) (f r.1) (f r.2)) =
      (P.fibers of).sectionDiv j a i l := by
    simp only [finiteDiv,four,Multiset.map_cons,Multiset.map_singleton,Multiset.sum_cons,
      Multiset.sum_singleton,Fibers.sectionDiv,Fibers.pairDiv,DoubleCover.fibers,
      f,p,r,map_sub,add_assoc]
  rw [hfour,hh] at he
  exact he

variable [Fintype J] [CharP J 2]
  {E Z K F F₁ A₁ N : Type*} [AddCommGroup E] [AddCommGroup Z]
  [CommGroup K] [CommGroup A₁] [AddCommGroup N] [Fintype N] {π₀ : E →+ E}
  {ν : Point L A C →+ E} {Q : E} {pt : E → Z} {div : F → Z}
  {div₁ : F₁ → FreeAbelianGroup (Point L A C)}
  {eval : F → K} {m : ℕ} {κ : N →+ Point L A C} {S : Source π₀ Q pt div eval q m}
  {C₀ : Cover S π₁ ν of (Divisors.conjugate π₁) div₁ κ A₁ Lˣ}
  {u : Rˣ}

/-- A finite normalized row equation supplies both genuine rational
functions and all required values on the lift orbit. -/
theorem section_of_row (G : GeometricFunctions C₀ ((curve A C)⁄L).FunctionFieldˣ)
    (σ : L ≃+* L) (hw : ((curve A C)⁄L).map σ.toRingHom = (curve A C)⁄L)
    (hσ : ∀ a : L, σ a = a^q)
    (Y : N → Point L A C) (hy : ∀ i, π₁ (π₁ (π₁ (π₁ (Y i)))) ≠ Y i)
    (hbar : G.bar = action σ hw)
    (heval : ∀ z i, G.value z i = At.value (ev (Y i) (ne_zero_of_away (hy i))) z)
    (hrep : G.rep = Rep)
    (hk : Fintype.card k = q) (hJ : Fintype.card J = q^2)
    (hpow : ∃ n : ℕ, q = 2^n) (hπ : π₁ = π L A C)
    (h : D.Valid q u) (hfr : ∀ t, π₁ (emb t) = emb (-D.σ t))
    (hs : ∀ i, π₁ (Y i) = Y i + emb D.A)
    (hl : ∀ x, P.label x = x.map (algebraMap J L))
    (U : Bool → Point L A C)
    (hu : ∀ j, 2 • U j = branch D emb (P.center j) j)
    (hproj : ∀ j V, P.proj j V = Plane.cover (coverMatrix (U j) hc) (U j) V)
    (hr : emb D.A ≠ -emb D.A) (a : T) (i l : I)
    (hrow : RowForm P hc (U j) (emb D.A) hr j a i l) :
    SectionData G.quadratic P Y (fun z => z.val) j a i l := by
  have hR : π₁ (emb D.A) = emb D.A := by rw [hfr,h.anti,neg_neg]
  have hU (b : Bool) : π L A C (2 • U b) = 2 • U b := by
    rw [← hπ,hu]
    exact P.branch_fixed h hfr b
  let X := coordinates G σ hw hσ Y hy hbar heval P hc hk hπ hR U hU hproj
  obtain ⟨B,hm,hv⟩ := hrow
  have hq : 1 < q := hk ▸ Fintype.one_lt_card (α := k)
  refine X.section_of_plane h hfr hy hs hq hpow hJ (algebraMap J L) hl ?_ j a i l ?_ B hm ?_
  · intro b hb
    rw [hrep]
    exact coefficient_principal _ b hb
  · intro b
    rw [hrep]
    exact row_fiber P hc (U j) j (hu j) (hproj j) hl (Y 0) (ne_zero_of_away (hy 0)) b
  · intro z hz
    rw [hrep]
    exact row_plane P hc (U j) j (hu j) (hproj j) hr a i l _
      (B.raw_map_spec (algebraMap J L) hJ).2.1 hv z hz

end BinaryCircle.Weight.Divisors.Weierstrass
