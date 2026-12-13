import DLog.SquareBits

/-!
# Polynomial bounds for the adaptive duplication schedule

The common denominator is an integer of polynomial bit length. The
actual stopping test takes the smaller of the geometric and denominator
estimates. Bounds apply to every candidate list, including the list
constructed by the parity preprocessing algorithm.
-/

namespace DLog.AdaptiveBits

open Matrix Finset
open RationalGeometry (QMat QV)
open PairRows (Height Entries Coordinates)
open DuplicationTail (denominator)
open DuplicationTable (bits depth limit startSize massBits)
open VoronoiDescent (Coeff)

variable {d B C U P W t : ℕ} {F : QMat d} {c : QV d}

/-- One bit for the halving of each basis column. -/
def denominatorBits (d B C : ℕ) : ℕ := (B + 1) * d * d + C * d

theorem denominator_le (hF : Entries F B) (hc : Coordinates c C) :
    denominator F c ≤ 2 ^ denominatorBits d B C := by
  have hb : (∏ i, ∏ j, (F i j / 2).den) ≤ ∏ _ : Fin d, ∏ _ : Fin d, 2 ^ (B + 1) :=
    prod_le_prod' fun i _ => prod_le_prod' fun j _ => ((hF i j).div PairRows.height_two).2
  have hs : (∏ i, (c i).den) ≤ ∏ _ : Fin d, 2 ^ C :=
    prod_le_prod' fun i _ => (hc i).2
  rw [denominator, denominatorBits, pow_add, pow_mul, pow_mul, pow_mul]
  simpa only [prod_const, card_univ, Fintype.card_fin] using Nat.mul_le_mul hb hs

theorem integer_digits_le {Q e : ℕ} (hq : Q ≤ 2 ^ e) : Nat.clog 2 (Q + 1) ≤ e + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have := Nat.one_le_two_pow (n := e)
  omega

def coarseMass (d B C : ℕ) :=
  4 * d + d * d + (1 + 2 * denominatorBits d B C) * (d + 1) + 1

def geometricMass (d B : ℕ) := d + PairRows.massBits d d B

theorem coarseMass_le (hF : Entries F B) (hc : Coordinates c C) :
    massBits d (denominator F c) ≤ coarseMass d B C :=
  DuplicationTable.massBits_le Nat.lt_two_pow_self.le (denominator_le hF hc)

theorem geometricMass_le (hF : Entries F B) :
    AdaptiveTheta.bits F ≤ geometricMass d B := by
  have hh := SquareBits.height_le hF 0
  rw [Fintype.card_fin] at hh
  exact Nat.add_le_add_left hh _

/-- The bound on the first stopping test before multiplication by the
squared denominator. -/
def initial (d U t : ℕ) := t + 4 * (d + 3 * U + 12) + U

/-- A logarithmic bound in the requested precision. -/
def logDepth (d P U t : ℕ) := 2 * (3 + 2 * P + Nat.clog 2 (initial d U t))

/-- Removing the logarithm gives a polynomial convenient for bit counts. -/
def polyDepth (d P U t : ℕ) := 2 * (3 + 2 * P + initial d U t)

def work (d P U t : ℕ) := t + (polyDepth d P U t + 4) * (d + 3 * U + 12)

theorem startSize_le {r u s : ℕ} (hr : r ≤ 2 ^ P) (hu : u ≤ U) (hs : s ≤ t) :
    startSize d r u s ≤ 2 ^ (1 + 2 * P + Nat.clog 2 (initial d U t)) := by
  have h₁ : r ^ 2 ≤ 2 ^ (2 * P) := by
    rw [mul_comm 2 P, pow_mul]
    exact Nat.pow_le_pow_left hr _
  have h₂ : bits d u 0 s + u ≤ initial d U t := by
    unfold bits initial
    omega
  have he := Nat.mul_le_mul h₁
    (h₂.trans (Nat.le_pow_clog (by decide : 1 < 2) (initial d U t)))
  rw [← pow_add] at he
  rw [startSize, Nat.add_assoc 1, pow_add 2 1, pow_one]
  have := Nat.one_le_two_pow (n := 2 * P + Nat.clog 2 (initial d U t))
  omega

theorem limit_le {r u s : ℕ} (hr : r ≤ 2 ^ P) (hu : u ≤ U) (hs : s ≤ t) :
    limit d r u s ≤ logDepth d P U t := by
  have he := Nat.clog_le_of_le_pow (startSize_le (d := d) hr hu hs)
  unfold limit logDepth
  omega

theorem logDepth_le (d P U t : ℕ) : logDepth d P U t ≤ polyDepth d P U t := by
  have he : Nat.clog 2 (initial d U t) ≤ initial d U t :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold logDepth polyDepth
  omega

theorem work_le {r u s : ℕ} (hr : r ≤ 2 ^ P) (hu : u ≤ U) (hs : s ≤ t) :
    bits d u (depth d r u s) s ≤ work d P U t := by
  have hj := (DuplicationTable.depth_spec d r u s).2.1.trans
    ((limit_le hr hu hs).trans (logDepth_le _ _ _ _))
  unfold bits work
  gcongr

/-- The actual parameters in the adaptive call. -/
structure Schedule where
  Q : ℕ
  radius : ℕ
  u : ℕ
  J : ℕ
  p : ℕ

def selected (d Q r u t : ℕ) : Schedule :=
  let j := depth d r u t
  ⟨Q, r, u, j, bits d u j t⟩

def schedule (F : QMat d) (c : QV d) (L : List (Coeff d)) (t : ℕ) : Schedule :=
  selected d (denominator F c) (AdaptiveTheta.radius F c L) (AdaptiveTheta.mass F c) t

theorem adaptive_eq (F : QMat d) (c ξ : QV d) (L : List (Coeff d)) (t : ℕ) :
    let s := schedule F c L t
    AdaptiveTheta.evaluate F c ξ L t =
      DuplicationTable.evaluate (DuplicationTable.data F c ξ (ClosestShell.table F c L)) s.u s.J t := by
  dsimp only [schedule, selected]
  rw [AdaptiveTheta.evaluate_eq, DuplicationTable.adaptiveSolve]

/-- The parameters are taken from the actual minimum of the two
schedules. No covering or quality hypothesis on the list is needed. -/
structure Bounds (d B C t : ℕ) (s : Schedule) : Prop where
  denominator : s.Q ≤ 2 ^ denominatorBits d B C
  digits : Nat.clog 2 (s.Q + 1) ≤ denominatorBits d B C + 1
  radius_pos : 0 < s.radius
  radius_le : s.radius ≤ s.Q
  coarse : s.u ≤ coarseMass d B C
  geometric : s.u ≤ geometricMass d B
  logarithmic : s.J ≤ logDepth d (denominatorBits d B C) (geometricMass d B) t
  depth : s.J ≤ polyDepth d (denominatorBits d B C) (geometricMass d B) t
  working : s.p ≤ work d (denominatorBits d B C) (geometricMass d B) t
  phase : s.p + d + 4 ≤ work d (denominatorBits d B C) (geometricMass d B) t + d + 4

private theorem selected_bounds {Q r u t₀ : ℕ}
    (hq : Q ≤ 2 ^ denominatorBits d B C) (hp : 0 < r) (hr : r ≤ Q)
    (h₀ : u ≤ coarseMass d B C) (hu : u ≤ geometricMass d B) (ht : t₀ ≤ t) :
    Bounds d B C t (selected d Q r u t₀) := by
  have hj := (DuplicationTable.depth_spec d r u t₀).2.1.trans
    (limit_le (hr.trans hq) hu ht)
  have hw := work_le (d := d) (hr.trans hq) hu ht
  exact ⟨hq, integer_digits_le hq, hp, hr, h₀, hu, hj, hj.trans (logDepth_le _ _ _ _),
    hw, Nat.add_le_add_right (Nat.add_le_add_right hw d) 4⟩

theorem schedule_bounds (hF : Entries F B) (hc : Coordinates c C)
    (L : List (Coeff d)) {t₀ : ℕ} (ht : t₀ ≤ t) :
    Bounds d B C t (schedule F c L t₀) := by
  have hr : AdaptiveTheta.radius F c L ≤ denominator F c := min_le_right _ _
  have hu : AdaptiveTheta.mass F c ≤ geometricMass d B :=
    (min_le_left _ _).trans (geometricMass_le hF)
  have h₀ : AdaptiveTheta.mass F c ≤ coarseMass d B C :=
    (min_le_right _ _).trans (coarseMass_le hF hc)
  exact selected_bounds (denominator_le hF hc) (AdaptiveTheta.radius_pos F c L) hr h₀ hu ht

open SquareBits (Query query basisBits shiftBits requestBits Geometry)
open PairPayload (payload)

/-- This is the schedule for the single square theta call, with its
actual parity preprocessing and requested precision. -/
def actual (q : Query d) : Schedule :=
  schedule q.B q.c (ParityTable.prepare q.B) q.p

theorem theta_eq (q : Query d) :
    AdaptiveTheta.theta d q.B q.c q.ν q.p =
      DuplicationTable.evaluate (DuplicationTable.data q.B q.c q.ν
        (ClosestShell.table q.B q.c (ParityTable.prepare q.B))) (actual q).u (actual q).J q.p := by
  unfold AdaptiveTheta.theta actual
  exact adaptive_eq _ _ _ _ _

/-- Every numerical parameter of the square call, including the absolute
precision used for the initial phases. -/
theorem actual_bounds {ι : Type} [Fintype ι] {F : Matrix ι (Fin d) ℚ}
    {a ξ : ι → ℚ} (h : Geometry F a ξ t P) :
    Bounds d (basisBits d P t) (shiftBits d P t) (requestBits d P t)
      (actual (query F a ξ t)) :=
  schedule_bounds h.basis h.shift _ h.request

theorem combined {ι : Type} [Fintype ι] {F : Matrix ι (Fin d) ℚ}
    (hf : Function.Injective F.mulVec) (a ξ : ι → ℚ) (t : ℕ) :
    let P := payload F a ξ
    let q := query F a ξ t
    Geometry F a ξ t P ∧
      Bounds d (basisBits d P t) (shiftBits d P t) (requestBits d P t) (actual q) := by
  have h := SquareBits.geometry hf a ξ t
  exact ⟨h, actual_bounds h⟩

/-- The same conclusion before concatenating the two column blocks. -/
theorem block {k d m : ℕ} {F : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin d) ℚ}
    (hf : Function.Injective F.mulVec) (a ξ : Fin k ⊕ Fin m → ℚ) (t : ℕ) :
    let P := payload F a ξ
    let B := F.submatrix id finSumFinEquiv.symm
    let q := query B a ξ t
    Geometry B a ξ t P ∧ Bounds (k+d) (basisBits (k+d) P t)
      (shiftBits (k+d) P t) (requestBits (k+d) P t) (actual q) := by
  have h := combined (PairReference.reorder_injective hf finSumFinEquiv.symm) a ξ t
  rw [SquareBits.payload_reorder] at h
  exact h

end DLog.AdaptiveBits
