import BinarySecant.Pencil
import BinaryCircle.Double
import BinaryCircle.RankFields

/-!
# Projective coordinates for the rational pencil

For a geometric double cover with sum b, the unordered pairs in the
finite enumeration give exactly the q+1 directions defined over k.
The geometric cover on the twist is obtained by correcting the defect
of a half-point under negative Frobenius by a projectivity.
-/

noncomputable section

namespace BinarySecant

open BinaryCircle BinaryCircle.Plane BinaryHecke BinaryHecke.Model

variable {T Γ X I R G k L : Type*}
  [AddCommGroup T] [AddCommGroup Γ] [CommRing R]
  [AddCommGroup G] [Field k] [Field L] [Algebra k L] [Fintype k]

/-- The geometric degree-two pencil and its rational direction indices. -/
structure Direction (D : Data T Γ X I R) (k G L : Type*) [Field k] [AddCommGroup G]
    [Field L] [Algebra k L] [Fintype k] (ed : Γ →+ G) (φ : G →+ G) where
  ν : G → Option L
  e : I ≃ Option k
  frob : ∀ t, ν (φ t) = Plane.frob (Fintype.card k) (ν t)
  fiber : ∀ t w, ν t = ν w ↔ w = t ∨ w = ed (D.ι (D.b true)) - t
  pair : ∀ i, let p := D.pair (D.b true) i
    ν (ed p.1) = (e i).map (algebraMap k L) ∧ ν (ed p.2) = (e i).map (algebraMap k L)

namespace Direction

variable {D : Data T Γ X I R} {ed : Γ →+ G} {φ : G →+ G} (W : Direction D k G L ed φ)

theorem v (P : Pencil D) (t : T) :
    W.ν (ed (D.ι t)) = (W.e (P.v t)).map (algebraMap k L) := by
  have h := W.pair (P.v t)
  rcases P.v_pair t with hp|hp
  · simpa only [hp] using h.1
  · simpa only [hp] using h.2

theorem k_label (P : Pencil D) (t : Trace D) :
    W.ν (ed t.val) = (W.e (P.k t)).map (algebraMap k L) := by
  have h := W.pair (P.k t)
  rcases P.k_pair t with hp|hp
  · simpa only [hp] using h.1
  · simpa only [hp] using h.2

theorem mem (P : Pencil D) (hi : Function.Injective ed) (t : Γ) (i : I) :
    W.ν (ed t) = (W.e i).map (algebraMap k L) ↔
      t = (D.pair (D.b true) i).1 ∨ t = (D.pair (D.b true) i).2 := by
  rw [← (W.pair i).1, eq_comm, W.fiber, ← map_sub, hi.eq_iff, hi.eq_iff]
  rw [← P.sum (D.b true) i, add_sub_cancel_left]

/-- Descent and bijectivity for an arbitrary geometric realization of
the two-element fibers. No choice of a rational label is supplied. -/
theorem descend [Fintype I] [CharP k 2] [CharP L 2] [IsAlgClosed L]
    (P : Pencil D) (hi : Function.Injective ed) (hs : ∀ t, ed (D.σ t) = φ (ed t))
    (hI : Fintype.card I = Fintype.card k + 1) (ν : G → Option L)
    (hf : ∀ t, ν (φ t) = Plane.frob (Fintype.card k) (ν t))
    (hv : ∀ t w, ν t = ν w ↔ w = t ∨ w = ed (D.ι (D.b true)) - t) :
    ∃ W : Direction D k G L ed φ, W.ν = ν := by
  obtain ⟨n,_,hn⟩ := FiniteField.card k 2
  have fix := (Rank.lift_fixed (algebraMap k L) Fintype.one_lt_card ⟨n,hn⟩ rfl).2
  have he (i : I) :
      ν (ed (D.pair (D.b true) i).1) = ν (ed (D.pair (D.b true) i).2) := by
    rw [hv, ← P.sum (D.b true) i, map_add, add_sub_cancel_left]
    exact Or.inr rfl
  have he' (i : I) : ∃ x : Option k, x.map (algebraMap k L) =
      ν (ed (D.pair (D.b true) i).1) := by
    apply (fix _).mpr
    change Plane.frob _ _ = _
    rw [← hf, ← hs]
    rcases P.types (D.b true) i with h|h
    · rw [h.1]
    · rw [h.1, he]
  choose f h using he'
  have hfi : Function.Injective f := by
    intro i j hij
    have ht := congrArg (Option.map (algebraMap k L)) hij
    rw [h, h, hv, ← map_sub, hi.eq_iff, hi.eq_iff, ← P.sum (D.b true) i,
      add_sub_cancel_left] at ht
    have hp := P.complete _ _ _ (P.sum (D.b true) i) (P.types (D.b true) i)
    refine hp.unique (Or.inl rfl) ?_
    rcases ht with ht|ht
    · left
      apply Prod.ext ht
      apply add_left_cancel
      exact (P.sum (D.b true) j).trans (by rw [ht, P.sum])
    · right
      apply Prod.ext ht
      apply add_left_cancel
      exact (P.sum (D.b true) j).trans (by rw [ht, add_comm, P.sum])
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hfi,hI.trans Fintype.card_option.symm⟩)
  exact ⟨⟨ν,e,hf,hv,fun i => ⟨(h i).symm,(he i).symm.trans (h i).symm⟩⟩,rfl⟩

end Direction
end BinarySecant

