import BinaryCircle.RationalFrames

/-!
# Two successive rational modifications in a common frame

After taking a lower direction, use a change of generic frame to
interpret every upper direction at the actual intermediate lattice.
A path is counted once whenever its endpoint determines this lattice.
An injection on these endpoints into the opposite order then gives a
permutation of the two finite sets of directions.
-/

noncomputable section
namespace BinaryCircle.RationalFrames

open BinaryHermite.OddHecke

variable {T U W O J : Type*} [AddCommGroup T] [AddAction T O]
  {q : ℕ} {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]
  {ι : J ↪ O} {source : U → W} {upper : T → W → Fin (q+1) → O}
  {lower : T → Twist.Seen T ι → Fin (q+1) → U}
  (P : RationalFrames q G X Y ι source upper lower)

abbrev Pair (q : ℕ) := Fin (q+1) × Fin (q+1)

variable (a b : T) (z : Twist.Seen T ι)

theorem move_exists (i : Fin (q+1)) :
    ∃ g : G, g • P.repE (lower a z i) = (P.down a z i).val :=
  (P.orbitE _ _).mp ((P.down_label a z i).trans (P.labelE _).symm)

def move (i : Fin (q+1)) : G := (P.move_exists a z i).choose

theorem move_spec (i : Fin (q+1)) :
    P.move a z i • P.repE (lower a z i) = (P.down a z i).val :=
  (P.move_exists a z i).choose_spec

/-- The endpoint retains the frame of the initial odd object. -/
def finish (i : Pair q) : Y :=
  P.move a z i.1 • (P.up b (lower a z i.1) i.2).val

theorem label_finish (i : Pair q) :
    P.odd (P.finish a b z i) = upper b (source (lower a z i.1)) i.2 := by
  rw [finish,P.same_odd,P.up_label]

theorem second (i : Pair q) :
    P.adjacent b (P.down a z i.1).val (P.finish a b z i) := by
  unfold finish
  rw [← P.move_spec]
  exact P.preserve _ _ _ (P.up _ _ _).property _

def Path (w : Y) : Prop :=
  ∃ x, P.adjacent a x (P.repO z) ∧ P.adjacent b x w

theorem path_finish (i : Pair q) : P.Path a b z (P.finish a b z i) :=
  ⟨_,(P.down a z i.1).property,P.second a b z i⟩

theorem reachable (w : Y) : P.Path a b z w ↔ ∃ i, P.finish a b z i = w := by
  constructor
  · rintro ⟨x,hx,hw⟩
    obtain ⟨i,hi⟩ := (P.down a z).surjective ⟨x,hx⟩
    have he : P.move a z i • P.repE (lower a z i) = x :=
      (P.move_spec a z i).trans (congrArg Subtype.val hi)
    have h : P.adjacent b (P.repE (lower a z i)) ((P.move a z i)⁻¹ • w) := by
      have ht := P.preserve b _ _ hw ((P.move a z i)⁻¹)
      rw [← he,inv_smul_smul] at ht
      exact ht
    obtain ⟨j,hj⟩ := (P.up b (lower a z i)).surjective ⟨_,h⟩
    refine ⟨(i,j),?_⟩
    change P.move a z i • (P.up b (lower a z i) j).val = _
    rw [hj]
    exact smul_inv_smul _ _
  · rintro ⟨i,rfl⟩
    exact P.path_finish a b z i

def UniqueMiddle : Prop :=
  ∀ w x x', P.adjacent a x (P.repO z) → P.adjacent b x w →
    P.adjacent a x' (P.repO z) → P.adjacent b x' w → x = x'

theorem finish_injective (h : P.UniqueMiddle a b z) :
    Function.Injective (P.finish a b z) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  have hb := P.second a b z (i',j')
  rw [← he] at hb
  have hii : i = i' := (P.down a z).injective (Subtype.ext
    (h _ _ _ (P.down a z i).property (P.second a b z (i,j)) (P.down a z i').property hb))
  subst i'
  have hj : j = j' := (P.up b (lower a z i)).injective (Subtype.ext
    (MulAction.injective (P.move a z i) he))
  exact Prod.ext rfl hj

/-- Surjectivity of the map on endpoints is unnecessary. -/
theorem exchange (hm : P.UniqueMiddle a b z) (τ : Y → Y) (hτ : Function.Injective τ)
    (hpath : ∀ w, P.Path a b z w → P.Path b a z (τ w))
    (ht : ∀ w, P.odd w = (b-a) +ᵥ P.odd (τ w)) :
    ∃ π : Equiv.Perm (Pair q), ∀ i, ∃ t : T,
      upper b (source (lower a z i.1)) i.2 =
        t +ᵥ upper a (source (lower b z (π i).1)) (π i).2 := by
  have hall (i : Pair q) : ∃ j, P.finish b a z j = τ (P.finish a b z i) :=
    (P.reachable b a z _).mp (hpath _ (P.path_finish _ _ _ i))
  choose f hf using hall
  have hi : Function.Injective f := by
    intro i j he
    exact P.finish_injective a b z hm (hτ
      ((hf i).symm.trans ((congrArg (P.finish b a z) he).trans (hf j))))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),fun i => ⟨b-a,?_⟩⟩
  change _ = (b-a) +ᵥ upper a (source (lower b z (f i).1)) (f i).2
  rw [← P.label_finish a b z i,← P.label_finish b a z (f i),hf]
  exact ht _

end BinaryCircle.RationalFrames
