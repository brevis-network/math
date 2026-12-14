import BinaryCircle.Rigid
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith

/-!
# Two evaluations after removing their common kernel

The source and target have chosen geometric bases. The inverse image
of a direction is the kernel of a scalar functional. Its dimension
is one unless the whole source maps into that direction.
-/

noncomputable section

namespace BinaryCircle.Rank

open Module LinearMap

variable {F : Type*} [Field F]

abbrev Evaluation (F : Type*) [Field F] := F × F →ₗ[F] F × F

def r (E : Evaluation F) : ℕ := finrank F E.ker

def pre (E : Evaluation F) (x : Option F) : Submodule F (F × F) := ((row x).comp E).ker

def b (E D : Evaluation F) (x y : Option F) : ℕ :=
  finrank F ↥(pre E x ⊓ pre D y)

def Symmetric (q : ℕ) (E D : Evaluation F) : Prop :=
  ∀ x y, b E D x y = b E D (σ q y) (σ q x)

variable {E D : Evaluation F} {x y : Option F} {q : ℕ}

theorem b_flip (E D : Evaluation F) (x y : Option F) : b D E x y = b E D y x := by
  rw [b,b,inf_comm]

theorem Symmetric.flip (h : Symmetric q E D) : Symmetric q D E := by
  intro x y
  rw [b_flip E D x y, b_flip E D (σ q y) (σ q x), h y x]

theorem plane_dim (F : Type*) [Field F] : finrank F (F × F) = 2 := by
  rw [finrank_prod,finrank_self]

theorem rank_nullity (E : Evaluation F) : finrank F E.range + r E = 2 := by
  rw [r,finrank_range_add_finrank_ker,plane_dim]

theorem r_le (E : Evaluation F) : r E ≤ 2 := by have := rank_nullity E; omega

theorem r_zero : r E = 0 ↔ Function.Injective E := by
  rw [r,Submodule.finrank_eq_zero, ker_eq_bot]

theorem r_two : r E = 2 ↔ E = 0 := by
  have h := rank_nullity E
  rw [← range_eq_bot (f := E), ← Submodule.finrank_eq_zero]
  omega

theorem pre_mem {v : F × F} : v ∈ pre E x ↔ row x (E v) = 0 := Iff.rfl

theorem kernel_le_pre (E : Evaluation F) (x : Option F) : E.ker ≤ pre E x := by
  intro v hv
  rw [pre_mem, mem_ker.mp hv, map_zero]

theorem b_ne : b E D x y ≠ 0 ↔ ∃ v : F × F,
    (row x (E v) = 0 ∧ row y (D v) = 0) ∧ v ≠ 0 := by
  unfold b
  rw [Ne, Submodule.finrank_eq_zero]
  exact Submodule.ne_bot_iff _

theorem pre_pos (E : Evaluation F) (x : Option F) : 0 < finrank F (pre E x) := by
  have he := finrank_range_add_finrank_ker ((row x).comp E)
  have hl := ((row x).comp E).range.finrank_le
  rw [plane_dim] at he
  rw [finrank_self] at hl
  unfold pre
  omega

theorem pre_one (h : pre E x ≠ ⊤) : finrank F (pre E x) = 1 := by
  have he := Submodule.finrank_lt h
  rw [plane_dim] at he
  have := pre_pos E x
  omega

theorem pre_top_iff : pre E x = ⊤ ↔ ∀ v, row x (E v) = 0 := by
  simp only [pre,ker_eq_top]
  constructor
  · exact fun h v => DFunLike.congr_fun h v
  · exact fun h => LinearMap.ext h

theorem pre_one_of_injective (h : r E = 0) (x : Option F) :
    finrank F (pre E x) = 1 := by
  apply pre_one
  intro he
  have hs := LinearMap.injective_iff_surjective.mp (r_zero.mp h)
  have h0 (v : F × F) : row x v = 0 := by
    obtain ⟨v,rfl⟩ := hs v
    exact pre_top_iff.mp he v
  cases x with
  | none => exact one_ne_zero (h0 (0,1))
  | some a => simpa using h0 (1,0)

theorem pre_ker_of_rank_one (h : r E = 1) (hx : pre E x ≠ ⊤) : pre E x = E.ker := by
  exact (Submodule.eq_of_le_of_finrank_le (kernel_le_pre E x)
    (show finrank F (pre E x) ≤ r E by rw [pre_one hx,h])).symm

theorem image_line (h : r E = 1) : ∃ x, pre E x = ⊤ := by
  have hd : finrank F E.range = 1 := by have := rank_nullity E; omega
  have he : E.range ≠ ⊥ := by intro he; rw [Submodule.finrank_eq_zero.mpr he] at hd; omega
  obtain ⟨v,hv,hv'⟩ := (Submodule.ne_bot_iff _).mp he
  obtain ⟨x,hx⟩ := row_exists v
  have hm : E.range ⊓ (row x).ker ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨v,⟨hv,mem_ker.mpr hx⟩,hv'⟩
  have hp := mt Submodule.finrank_eq_zero.mp hm
  have heq : E.range ⊓ (row x).ker = E.range :=
    Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  exact ⟨x,ker_eq_top.mpr (range_le_ker_iff.mp (inf_eq_left.mp heq))⟩

theorem image_unique (h : r E = 1) (hx : pre E x = ⊤) (hy : pre E y = ⊤) : x = y := by
  by_contra hne
  have hz : E = 0 := by
    apply LinearMap.ext
    intro v
    by_contra he
    exact hne (row_unique he (pre_top_iff.mp hx v) (pre_top_iff.mp hy v))
  have := r_two.mpr hz
  omega

theorem rank_projectivity (he : r E = 0) (hd : r D = 0) :
    ∃ U : Projectivity F, ∀ x y, (b E D x y ≠ 0 ↔ Graph U x y) ∧ b E D x y ≤ 1 := by
  let i := LinearEquiv.ofBijective E ⟨r_zero.mp he,
    LinearMap.injective_iff_surjective.mp (r_zero.mp he)⟩
  let j := LinearEquiv.ofBijective D ⟨r_zero.mp hd,
    LinearMap.injective_iff_surjective.mp (r_zero.mp hd)⟩
  let U := i.symm.trans j
  have hu (v : F × F) : U (E v) = D v := by
    change j (i.symm (i v)) = j v
    rw [i.symm_apply_apply]
  refine ⟨U,fun x y => ⟨?_,?_⟩⟩
  · rw [b_ne]
    constructor
    · rintro ⟨v,⟨hx,hy⟩,hv⟩
      obtain ⟨t,ht⟩ := row_zero _ _ hx
      have hn : t ≠ 0 := by
        intro h
        exact hv ((r_zero.mp he) (by rw [ht,h,zero_smul,map_zero]))
      rw [← hu,ht,map_smul,map_smul,smul_eq_mul] at hy
      exact (mul_eq_zero.mp hy).resolve_left hn
    · intro hg
      have h₁ : E (i.symm (vec x)) = vec x := i.apply_symm_apply _
      refine ⟨i.symm (vec x), ⟨by rw [h₁,row_vec], ?_⟩, ?_⟩
      · rw [← hu,h₁]
        exact hg
      · intro h
        exact vec_ne x (i.symm.injective (by rw [h,map_zero]))
  · exact (Submodule.finrank_mono inf_le_left).trans (pre_one_of_injective he x).le


theorem left_full (hx : pre E x = ⊤) (D : Evaluation F) (y : Option F) :
    b E D x y ≠ 0 := by
  rw [b,hx,top_inf_eq]
  exact (pre_pos _ _).ne'

theorem right_full (hy : pre D y = ⊤) (E : Evaluation F) (x : Option F) :
    b E D x y ≠ 0 := by
  rw [b,hy,inf_top_eq]
  exact (pre_pos _ _).ne'

theorem zero_side (hk : E.ker ⊓ D.ker = ⊥) (he : r E = 2) :
    r D = 0 ∧ ∀ x y, b E D x y = 1 := by
  have h0 : r D = 0 := by
    rw [ker_eq_top.mpr (r_two.mp he),top_inf_eq] at hk
    exact Submodule.finrank_eq_zero.mpr hk
  refine ⟨h0, fun x y => ?_⟩
  have hx : pre E x = ⊤ := pre_top_iff.mpr fun v => by rw [r_two.mp he,LinearMap.zero_apply,map_zero]
  rw [b,hx,top_inf_eq,pre_one_of_injective h0]

/-- If E has a one-dimensional kernel, the support is a union of two
coordinate lines. This handles both ranks of the other evaluation. -/
theorem rank_one (hk : E.ker ⊓ D.ker = ⊥) (he : r E = 1) :
    ∃ x y, (∀ u v, b E D u v ≠ 0 ↔ u=x ∨ v=y) ∧ b E D x y = 1 + r D ∧ r D ≤ 1 := by
  obtain ⟨x,hx⟩ := image_line he
  have hkE : E.ker ≠ ⊥ := by
    intro h
    exact one_ne_zero (he.symm.trans (Submodule.finrank_eq_zero.mpr h))
  obtain ⟨z,hz,hz'⟩ := (Submodule.ne_bot_iff _).mp hkE
  have hDz : D z ≠ 0 := by
    intro hd
    have h : z ∈ E.ker ⊓ D.ker := ⟨hz,mem_ker.mpr hd⟩
    rw [hk] at h
    exact hz' h
  obtain ⟨y,hy⟩ := row_exists (D z)
  have hb (u v : Option F) : b E D u v ≠ 0 ↔ u=x ∨ v=y := by
    by_cases hux : u=x
    · subst u
      exact iff_of_true (left_full hx _ _) (Or.inl rfl)
    have hu : pre E u = E.ker := pre_ker_of_rank_one he
      (fun h => hux (image_unique he h hx))
    rw [or_iff_right hux]
    constructor
    · intro h
      have hpos : 0 < finrank F ↥(E.ker ⊓ pre D v) := by
        rw [b,hu] at h
        exact Nat.pos_of_ne_zero h
      have heq : E.ker ⊓ pre D v = E.ker :=
        Submodule.eq_of_le_of_finrank_le inf_le_left (by change r E ≤ _; omega)
      exact row_unique hDz (pre_mem.mp (inf_eq_left.mp heq hz)) hy
    · intro hv
      subst v
      exact b_ne.mpr ⟨z,⟨pre_mem.mp (kernel_le_pre E u hz),hy⟩,hz'⟩
  have hd : r D ≤ 1 := by
    have := r_le D
    by_contra hn
    have h0 := r_two.mp (show r D = 2 by omega)
    exact hDz (by rw [h0,LinearMap.zero_apply])
  refine ⟨x,y,hb,?_,hd⟩
  rw [b,hx,top_inf_eq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h|h
  · rw [h,add_zero,pre_one_of_injective h]
  obtain ⟨v,hv⟩ := image_line h
  obtain ⟨u,hu⟩ := exists_ne x
  have hvy := ((hb u v).mp (right_full hv _ _)).resolve_left hu
  rw [← hvy,hv,h]
  simp

private theorem constant_impossible (hi : Function.Injective (σ (F := F) q)) (a : Option F)
    (h : ∀ t : Option F, σ q t = a) : False := by
  have he := hi ((h none).trans (h (some 0)).symm)
  contradiction

/-- The conjugate-transpose symmetry forces the two exceptional lines
to be conjugate. In particular they have one common rational pair. -/
theorem rank_one_symmetric (hk : E.ker ⊓ D.ker = ⊥) (he : r E = 1)
    (hs : Symmetric q E D) (hi : Function.Injective (σ (F := F) q)) :
    ∃ x, σ q (σ q x) = x ∧ (∀ u, b E D u (σ q u) ≠ 0 ↔ u=x) ∧
      b E D x (σ q x) = 1+r D ∧ r D ≤ 1 := by
  obtain ⟨x,y,hb,hxy,hd⟩ := rank_one hk he
  have h₁ : σ q x = y := by
    by_contra hne
    apply constant_impossible hi x
    intro t
    have h := (hb x t).mpr (Or.inl rfl)
    rw [hs] at h
    exact ((hb _ _).mp h).resolve_right hne
  have h₂ : σ q y = x := by
    by_contra hne
    apply constant_impossible hi y
    intro t
    have h := (hb t y).mpr (Or.inr rfl)
    rw [hs] at h
    exact ((hb _ _).mp h).resolve_left hne
  refine ⟨x,by rw [h₁,h₂], fun u => ?_,by rw [h₁,hxy],hd⟩
  rw [hb,← h₁,hi.eq_iff,or_self]

end BinaryCircle.Rank
