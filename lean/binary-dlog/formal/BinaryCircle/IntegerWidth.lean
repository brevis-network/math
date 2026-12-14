import BinaryCircle.CachedWork

/-!
# Linear bit widths for extended Euclid in the cached solver

For Euclidean arguments x and y, track one coefficient column s and t
by x |t| + y |s|. Dividing y by x gives a quotient and a remainder.
The new bound follows from the division identity and the triangle
inequality, and also bounds the intermediate product of the quotient
by s. This applies separately to both signed columns.
-/

namespace BinaryLog.Linear.Cost

variable {m x y : ℕ}

/-- An invariant covering every intermediate in one coefficient
column of `Nat.xgcdAux`, including a product before subtraction. -/
theorem peak_invariant {s t : ℤ} (hs : s.natAbs ≤ m) (ht : t.natAbs ≤ m)
    (hw : x*t.natAbs + y*s.natAbs ≤ m) :
    peak x y s t ≤ m := by
  induction x, y using Nat.gcd.induction generalizing s t with
  | H0 =>
    rw [peak,dif_neg (by decide : ¬0 < (0:ℕ))]
    exact max_le hs ht
  | H1 x y hx ih =>
    let z := (y:ℤ)/x * s
    have hz : z.natAbs = (y/x)*s.natAbs := by
      rw [show z = (y:ℤ)/x*s from rfl,Int.natAbs_mul,← Int.natCast_ediv,Int.natAbs_natCast]
    have hb : x*(t.natAbs + z.natAbs) + (y%x)*s.natAbs ≤ m := by
      rw [hz,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc,← Nat.add_mul,
        Nat.add_comm (x*(y/x)),Nat.mod_add_div]
      exact hw
    have hsum : t.natAbs + z.natAbs ≤ m :=
      (Nat.le_mul_of_pos_left _ hx).trans ((Nat.le_add_right _ _).trans hb)
    have hn : (t-z).natAbs ≤ t.natAbs + z.natAbs := Int.natAbs_sub_le _ _
    have hnext : (y%x)*s.natAbs + x*(t-z).natAbs ≤ m := by
      rw [Nat.add_comm]
      exact (Nat.add_le_add (Nat.mul_le_mul_left x hn) le_rfl).trans hb
    rw [peak,dif_pos hx]
    exact max_le (max_le hs ht)
      (max_le ((Nat.le_add_left _ _).trans hsum) (ih (hn.trans hsum) hs hnext))

/-- All signed intermediates have absolute value at most the modulus
if the two arguments do. The statement includes the pair (0, 0). -/
theorem peak_le_modulus (hm : 0 < m) (hx : x ≤ m) (hy : y ≤ m) :
    peak x y 1 0 ≤ m ∧ peak x y 0 1 ≤ m := by
  constructor
  · exact peak_invariant hm (by simp) (by simpa using hy)
  · exact peak_invariant (by simp) hm (by simpa using hx)

theorem bezout_le_modulus (hm : 0 < m) (hx : x ≤ m) (hy : y ≤ m) :
    (x.gcdA y).natAbs ≤ m ∧ (x.gcdB y).natAbs ≤ m := by
  have h := xgcd_le_peak x y 1 0 0 1
  rw [Nat.xgcdAux_val,Nat.xgcd_val] at h
  have hp := peak_le_modulus hm hx hy
  exact ⟨h.1.trans hp.1,h.2.trans hp.2⟩

end BinaryLog.Linear.Cost

namespace BinaryCircle.Stream

open BinaryLog.Linear BinaryLog.Linear.Cost

/-- Uniform bounds on the two gcd arguments, the division count and
both signed coefficient columns. -/
structure EuclidBound (m x y : ℕ) : Prop where
  left : x ≤ m
  right : y ≤ m
  divisions : steps x y ≤ 2*(m.log2+1)
  first : peak x y 1 0 ≤ m
  second : peak x y 0 1 ≤ m

variable {m x y k : ℕ} [NeZero m]

theorem euclid_bound (hx : x ≤ m) (hy : y ≤ m) : EuclidBound m x y := by
  obtain ⟨hp,hq⟩ := peak_le_modulus (NeZero.pos m) hx hy
  exact ⟨hx,hy,steps_le (hx.trans_lt Nat.lt_log2_self) y,hp,hq⟩

omit [NeZero m] in
theorem EuclidBound.bits (H : EuclidBound m x y) {n : ℕ} (hm : m < 2^n) :
    steps x y ≤ 2*n ∧ peak x y 1 0 < 2^n ∧ peak x y 0 1 < 2^n :=
  ⟨steps_le (H.left.trans_lt hm) y,H.first.trans_lt hm,H.second.trans_lt hm⟩

/-- The full integer transformation used by each two-column pivot. -/
theorem mix_width (a b : ZMod m) :
    let M := mix a.val b.val
    EuclidBound m a.val b.val ∧
      M.a.natAbs ≤ m ∧ M.b.natAbs ≤ m ∧ M.c.natAbs ≤ m ∧ M.d.natAbs ≤ m := by
  have ha := a.val_lt.le
  have hb := b.val_lt.le
  refine ⟨euclid_bound ha hb,?_⟩
  dsimp only [mix]
  split
  · have h := NeZero.pos m
    simp [show 1 ≤ m from h]
  · obtain ⟨h₁,h₂⟩ := bezout_le_modulus (NeZero.pos m) ha hb
    simp only [Int.natAbs_neg,Int.natAbs_natCast]
    exact ⟨h₁,h₂,(Nat.div_le_self _ _).trans hb,(Nat.div_le_self _ _).trans ha⟩

/-- The last scale of a cleared row. -/
theorem stride_width (a : ZMod m) :
    EuclidBound m m a.val ∧ m / m.gcd a.val ≤ m :=
  ⟨euclid_bound le_rfl a.val_lt.le,Nat.div_le_self _ _⟩

/-- Both arguments of the projector inverse fit in the same width. -/
theorem projector_width (h : Split m k) :
    EuclidBound m (m/k) k ∧ ((m/k).gcdA k).natAbs ≤ m := by
  have hk := Nat.le_of_dvd (NeZero.pos m) h.dvd
  have hd := Nat.div_le_self m k
  exact ⟨euclid_bound hd hk,(bezout_le_modulus (NeZero.pos m) hd hk).1⟩

/-- A candidate incurs a gcd with a reduced modular power, then at
most two calls for the projector of the discarded factor. -/
theorem cut_width (h : Split m k) (a : ZMod m) :
    let u := remain k a
    let d := k/u
    EuclidBound m k (a^(m.log2+1)).val ∧ u ≤ m ∧
      EuclidBound m (m/d) d ∧ ((m/d).gcdA d).natAbs ≤ m := by
  obtain ⟨hu,hd⟩ := h.cut a
  exact ⟨euclid_bound (Nat.le_of_dvd (NeZero.pos m) h.dvd) (ZMod.val_lt _).le,
    Nat.le_of_dvd (NeZero.pos m) hu.dvd,projector_width hd⟩

variable {I F : Type*} [DecidableEq I] [DecidableEq F]

/-- Every suffix of the projection scan supplies a valid split,
regardless of the rank of the input matrix. -/
theorem pick_split (cs : List (F ⊕ I)) (xs : List (Column m (F ⊕ I) × I)) :
    Split m (pick cs xs).1 := by
  induction xs with
  | nil => exact Split.initial m
  | cons x xs ih =>
    rcases x with ⟨v,i⟩
    exact (ih.cut (v.read (.inr i))).1

theorem pick_width (cs : List (F ⊕ I)) (xs : List (Column m (F ⊕ I) × I))
    (v : Column m (F ⊕ I)) (i : I) :
    let k := (pick cs xs).1
    let a := v.read (.inr i)
    let d := k / remain k a
    EuclidBound m k (a^(m.log2+1)).val ∧ remain k a ≤ m ∧
      EuclidBound m (m/d) d ∧ ((m/d).gcdA d).natAbs ≤ m :=
  cut_width (pick_split cs xs) (v.read (.inr i))

end BinaryCircle.Stream
