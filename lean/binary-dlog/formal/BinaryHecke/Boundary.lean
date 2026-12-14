import BinaryHecke.SparseRows

/-!
# The boundary for degree-eleven Hecke rows

When an index-`b` lower modification is normalized by twisting by `a`,
a maximal subline of the source gives a subline of degree at least
`r - b + a` in the normalized neighbor. The resulting bound gives two
different cutoffs for the two normalized degrees. It covers the sign
operator as well as every good operator in the list.
-/

namespace BinaryHecke.Boundary

variable {Ω : Type*}

/-- The normalized degree and the maximal degree of a rational subline. -/
structure Height (Ω : Type*) where
  j : Ω → ℤ
  r : Ω → ℤ
  normal : ∀ x, j x = 0 ∨ j x = 1

namespace Height

variable (H : Height Ω)

/-- The precise range of rows required for modifications of degree at most 11. -/
def tested (x : Ω) : Prop :=
  (H.j x = 0 ∧ H.r x ≤ 6) ∨ (H.j x = 1 ∧ H.r x ≤ 7)

/-- The degree of a lower modification and the inequality from the
injection of the twisted old subline into the normalized neighbor. -/
def neighbor (b : ℕ) (x y : Ω) : Prop :=
  ∃ a : ℤ, H.j y = H.j x - b + 2*a ∧ H.r x - b + a ≤ H.r y

theorem support_tested {x : Ω} (hx : H.r x ≤ 1) : H.tested x := by
  have h := H.normal x
  unfold tested
  omega

theorem shift {b : ℕ} {x y : Ω} {a : ℤ}
    (h : H.j y = H.j x - b + 2*a) : a = ((b:ℤ) - H.j x + 1)/2 := by
  have hy := H.normal y
  omega

/-- Uniform form of the source bound, before the degree cutoff is imposed. -/
theorem source_bound {b : ℕ} {x y : Ω} (he : H.neighbor b x y)
    (hy : H.r y ≤ 1) : H.r x ≤ 1 + ((b:ℤ) + H.j x)/2 := by
  obtain ⟨a,ha,hr⟩ := he
  have h := H.shift ha
  omega

theorem neighbor_tested {b : ℕ} {x y : Ω} (hb : b ≤ 11) (he : H.neighbor b x y)
    (hy : H.r y ≤ 1) : H.tested x := by
  have h := H.source_bound he hy
  have hx := H.normal x
  unfold tested
  omega

/-- For a sign row, the identity contributes a loop, and the other
term is the modification at the marked degree-two point. -/
theorem sign_tested {x y : Ω} (he : x = y ∨ H.neighbor 2 x y) (hy : H.r y ≤ 1) :
    H.tested x := by
  rcases he with rfl | h
  · exact H.support_tested hy
  · exact H.neighbor_tested (by decide) h hy

variable {A F I X : Type*} [CommRing A] [DecidableEq F] [DecidableEq Ω]
  (ι : F ↪ Ω) (sg : Ω → List (Option F × A)) (op : I → Ω → List (Option F × A))
  (w : F → A) (eig : I → A)

/-- Every list containing the displayed boundary tests all the necessary
rows. Zero columns may be discarded, and repeated neighbors are allowed. -/
theorem covers (d : I → ℕ) (hd : ∀ i, d i ≤ 11)
    (hsupp : ∀ c, H.r (ι c) ≤ 1)
    (hs : ∀ x c a, (some c,a) ∈ sg x → x = ι c ∨ H.neighbor 2 x (ι c))
    (ho : ∀ i x c a, (some c,a) ∈ op i x → H.neighbor (d i) x (ι c))
    (test : X → Ω) (ht : ∀ x, H.tested x → x ∈ Set.range test) :
    (Sparse.System.ofNeighbors ι sg op w eig).Covers test test := by
  apply Sparse.System.covers_of_neighbors
  · exact fun c => ht _ (H.support_tested (hsupp c))
  · rintro x ⟨_|c,a⟩ he hn
    · exact (hn rfl).elim
    · exact ht x (H.sign_tested (hs x c a he) (hsupp c))
  · rintro i x ⟨_|c,a⟩ he hn
    · exact (hn rfl).elim
    · exact ht x (H.neighbor_tested (hd i) (ho i x c a he) (hsupp c))

end Height
end BinaryHecke.Boundary
