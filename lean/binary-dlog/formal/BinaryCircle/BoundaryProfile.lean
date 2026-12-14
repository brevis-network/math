import BinaryCircle.PlaneMap
import BinaryCircle.BoundaryRank
import BinaryCircle.Spherical

/-!
# Spherical values and rational counts from geometric dimensions

The geometric input is the four possible dimension profiles of
Hom from a degree-zero line into a semistable rank-two bundle. This
module computes the spherical value and rational subline counts used
by the circle equation, including reduction of a lifted character
with the opposite convention for its exponent.
-/

namespace BinaryCircle.Boundary.Semistable

open Finset Module

variable {T Γ X I R : Type*} [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
    {D : Data T Γ X I R} {q : ℕ} {u : Rˣ} {A B : Semistable T Γ} {m m' : Γ → ℕ}

/-- Dimensions of the Hom spaces at the two geometric factors and
away from those factors. -/
def Profile (A : Semistable T Γ) (D : Data T Γ X I R) (m : Γ → ℕ) : Prop :=
  match A with
  | .pair t w => t≠w ∧ m (D.ι t)=1 ∧ m (D.ι w)=1 ∧
      ∀ x, x≠D.ι t → x≠D.ι w → m x=0
  | .self t split => m (D.ι t)=(if split then 2 else 1) ∧ ∀ x, x≠D.ι t → m x=0
  | .conj t => D.σ t≠t ∧ m t=1 ∧ m (D.σ t)=1 ∧
      ∀ x, x≠t → x≠D.σ t → m x=0

/-- Determinant class on the quadratic point group. -/
def det (A : Semistable T Γ) (D : Data T Γ X I R) : Γ :=
  (A.labels D).1 + (A.labels D).2

theorem det_eq (H : D.Valid q u) {a : T} {i : I} (h : A.matches D (D.pair a i)) :
    A.det D = D.ι a := by
  have he := H.sum a i
  rcases h with h|h
  · rw [h] at he
    exact he
  · rw [h] at he
    exact (add_comm _ _).trans he

private theorem fixed (D : Data T Γ X I R) (t : T) :
    D.σ (D.ι t) = D.ι t := (D.fixed _).mpr ⟨t,rfl⟩

namespace Profile

variable (P : A.Profile D m)

include P in
/-- Apart from the split repeated case every Hom space has dimension
at most one. -/
theorem dim_bound (hs : ∀ t, A ≠ .self t true) (x : Γ) : m x ≤ 1 := by
  cases A with
  | pair t w =>
    obtain ⟨_,ht,hw,he⟩ := P
    by_cases h : x=D.ι t
    · exact le_of_eq (h ▸ ht)
    by_cases h' : x=D.ι w
    · exact le_of_eq (h' ▸ hw)
    rw [he x h h']
    decide
  | self t b =>
    have hb : b = false := by cases b; rfl; exact (hs t rfl).elim
    subst b
    obtain ⟨ht,he⟩ := P
    by_cases h : x=D.ι t
    · rw [h,ht]; decide
    rw [he x h]
    decide
  | conj t =>
    obtain ⟨_,ht,hw,he⟩ := P
    by_cases h : x=t
    · rw [h,ht]
    by_cases h' : x=D.σ t
    · rw [h',hw]
    rw [he x h h']
    decide

include P in
/-- Count projective rational sublines from the corresponding geometric
dimension. In the conjugate case both labels are nonrational. -/
theorem count_eq (q : ℕ) (x : T) :
    A.count q x = ∑ i ∈ range (m (D.ι x)), q^i := by
  classical
  cases A with
  | pair t w =>
    obtain ⟨hne,ht,hw,he⟩ := P
    by_cases h : x=t
    · subst x
      simp [count,hne,ht]
    by_cases h' : x=w
    · subst x
      simp [count,h,hw]
    have hz := he _ (fun e => h (D.inj e)) (fun e => h' (D.inj e))
    simp [count,h,h',hz]
  | self t b =>
    obtain ⟨ht,he⟩ := P
    by_cases h : x=t
    · subst x
      cases b <;> simp [count,ht,sum_range_succ,add_comm]
    have hz := he _ (fun e => h (D.inj e))
    simp [count,h,hz]
  | conj t =>
    obtain ⟨hne,_,_,he⟩ := P
    have hx : D.ι x ≠ t := fun h => hne ((D.fixed _).mpr ⟨x,h⟩)
    have hy : D.ι x ≠ D.σ t := by
      intro h
      have hh := congrArg D.σ h
      rw [fixed,D.invol t] at hh
      exact hx hh
    simp [count,he _ hx hy]

section Spherical

variable [Fintype Γ] [DecidableEq Γ]

include P in
private theorem phi_character (q : ℕ) (χ : Γ → Rˣ)
    (ht : ∀ t, χ (D.ι t)=1) (hc : ∀ x, χ (D.σ x)=(χ x)⁻¹)
    (hχ : ∀ x, χ x=D.χ x ∨ χ x=(D.χ x)⁻¹) :
    BinaryCircle.phi (q:R) χ D.σ (A.det D) m = A.phi D q := by
  cases A with
  | pair t w =>
    obtain ⟨hne,_,_,he⟩ := P
    exact phi_distinct _ _ _ _ _ _ (fixed D t) (fixed D w) (D.inj.ne hne) he
  | self t b =>
    cases b with
    | false => exact phi_jordan _ _ _ _ _ (fixed D t) (ht t) P.1 P.2
    | true => exact phi_split _ _ _ _ _ (fixed D t) (ht t) P.1 P.2
  | conj t =>
    obtain ⟨hne,h₁,h₂,he⟩ := P
    change BinaryCircle.phi (q:R) χ D.σ (t+D.σ t) m = -_ - _
    rw [phi_pair _ _ _ _ _ D.invol hne (hc t) h₁ h₂ he]
    rcases hχ t with h|h
    · rw [h]; ring
    · rw [h,inv_inv]; ring

include P in
theorem phi_eq (H : D.Valid q u) :
    BinaryCircle.phi (q:R) D.χ D.σ (A.det D) m = A.phi D q :=
  P.phi_character q _ H.trivial H.chi_conjugate (fun _ => Or.inl rfl)

include P in
theorem phi_inv (H : D.Valid q u) :
    BinaryCircle.phi (q:R) (fun t => (D.χ t)⁻¹) D.σ (A.det D) m = A.phi D q :=
  P.phi_character q _ (by intro t; simp [H.trivial]) (by intro x; rw [H.chi_conjugate])
    (fun _ => Or.inr rfl)

variable {S : Type*} [CommRing S]

omit [AddCommGroup T] [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] in
private theorem map_f (ρ : S →+* R) (q n : ℕ) : ρ (f (q:S) n)=f (q:R) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [f_succ,f_succ,map_sub,map_one,map_mul,map_natCast,ih]

include P in
/-- The pairing uses the positive exponent while the circle uses the
negative one. Reduction of the lifted spherical function is unchanged. -/
theorem map_phi (H : D.Valid q u) (ρ : S →+* R) (χ : Γ → Sˣ)
    (hχ : ∀ x, ρ (χ x).val = ((D.χ x)⁻¹).val) :
    ρ (BinaryCircle.phi (q:S) χ D.σ (A.det D) m) = A.phi D q := by
  rw [← P.phi_inv H,BinaryCircle.phi,BinaryCircle.phi,map_neg,map_sum]
  simp only [map_mul,hχ,map_f]

end Spherical

section Kernel

variable {k U V Y : Type*} [Field k] [Finite k]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup Y]
    [Module k U] [Module k V] [Module k Y]

include P in
/-- The geometric dimension gives the projective cardinality over
the rational field. -/
theorem count_lines (hcard : Nat.card k=q) (t : T) (F : U →ₗ[k] V)
    (hF : finrank k F.ker = m (D.ι t)) :
    A.count q t = lines F := by
  rw [P.count_eq,lines,Projectivization.card_of_finrank _ _ hF,hcard]

variable [FiniteDimensional k U] [FiniteDimensional k V]

include P in
/-- A split repeated source is the only type where the first map
could vanish. In every other case the geometry of two linear maps
suffices to obtain both boundary corrections. -/
theorem counts (P' : B.Profile D m') (hs : ∀ t, A ≠ .self t true)
    (hcard : Nat.card k=q) (hU : finrank k U=2) (hV : finrank k V=2)
    (F : T → U →ₗ[k] V) (G : T → V →ₗ[k] Y)
    (hF : ∀ t, finrank k (F t).ker = m (D.ι t))
    (hG : ∀ t, finrank k (G t).ker = m' (D.ι t))
    (hsep : ∀ t, ¬ Function.Injective (F t) → Disjoint (F t).range (G t).ker)
    {z : T → X} {n : X → ℕ} (hn : ∀ t, n (z t) = lines ((G t).comp (F t))) :
    Counts z n (A.count q) (B.count q) := by
  refine Counts.of_maps hU hV F G ?_ hsep (fun t => P.count_lines hcard t _ (hF t))
    (fun t => P'.count_lines hcard t _ (hG t)) hn
  intro t hz
  have h := P.dim_bound hs (D.ι t)
  rw [← hF t,hz,LinearMap.ker_zero] at h
  simp [hU] at h

end Kernel

section Plane

variable {k K V Y : Type*} [Field k] [Field K] [CharP K 2]
    [Fintype k] [Fintype K] [DecidableEq K] [AddCommGroup V] [AddCommGroup Y]
    [Module k V] [Module k Y] [FiniteDimensional k V]
    {D : Data T Γ (Option K) I R} {ι : k →+* K} {v w : K × K}

/-- Specialization to the computed multiplicities of the rational
plane form. Only equivalence of the vanishing tests is required,
so a nonzero factor depending on the rational line is harmless. -/
theorem counts_plane (P : A.Profile D m) (P' : B.Profile D m')
    (hs : ∀ t, A ≠ .self t true) (j : Bool) (hp : ∃ i : ℕ, q=2^i)
    (hk : Fintype.card k=q) (hK : Fintype.card K=q^2)
    (hn : ∀ a, Plane.combine ι v w a ≠ 0)
    (hV : finrank k V=2)
    (F : T → k × k →ₗ[k] V) (G : T → V →ₗ[k] Y)
    (hF : ∀ t, finrank k (F t).ker = m (D.ι t))
    (hG : ∀ t, finrank k (G t).ker = m' (D.ι t))
    (hsep : ∀ t, ¬ Function.Injective (F t) → Disjoint (F t).range (G t).ker)
    (he : ∀ t a, G t (F t (vec a)) = 0 ↔ Plane.line (D.z j t) (Plane.combine ι v w a) = 0) :
    Counts (D.z j) ((Plane.plane q v w).mult q) (A.count q) (B.count q) := by
  classical
  refine P.counts P' hs ((Nat.card_eq_fintype_card).trans hk)
    (by rw [finrank_prod,finrank_self]) hV F G hF hG hsep ?_
  exact fun t => Plane.counts_comp hp hk hK hn _ (F t) (G t) (he t)

end Plane

end Profile

end BinaryCircle.Boundary.Semistable
