import BinaryHermite.Divisibility
import BinaryHermite.Power
import BinaryHermite.Minimum
import BinaryHermite.Read
import BinaryHermite.Carry
import BinaryHermite.NormalizeBasic

/-!
# Recovering the exponent from the scaled table

Select a strict drop separately at each conjugate factor. Every such
drop puts its high digit near the end or the start of a radix interval.
The simultaneous shift then puts every high digit in the safe range.
The last minimum-degree solve has a uniquely determined first
polynomial. Its root multiplicities encode the shifted exponent.
-/

namespace BinaryHermite

open Polynomial BinaryLog.Radix

variable {K : Type*} [Field K] {d r Q h x : ℕ} {β u η c : K}
  {R : K → K} {μ Ω : Finset K}

/-- Apply the single combined exponent shift directly to the input table. -/
def adjust (β : K) (R : K → K) (t : ℕ) (z : K) : K := R z * (1+β*z)^t

/-- Mathematical reconstruction using minimum-degree solutions. -/
noncomputable def recover (d r Q : ℕ) (Ω : Finset K) (β : K) (R : K → K) : ℕ :=
  let b := Power.orbit (r*Q) d β
  let t := Carry.t (r*Q) r Q (pick r Q b Ω R)
  let P := minimum r b Ω (adjust β R t)
  (pack (r*Q) (read b P) + ((r*Q)^d-1-t)) % ((r*Q)^d-1)

namespace Recovery

local notation "q₀" => (r*Q)
local notation "N₀" => ((r*Q)^d-1)
local notation "b₀" => (Power.orbit (r*Q) d β)

theorem actual_le (p : Size d r Q h) (β u : K) (x : ℕ) :
    (actual (Power.orbit q₀ d β) (unpack q₀ d x) u).natDegree ≤ d*q₀ := by
  apply (actual_degree_le _ _ _).trans
  have he : ∑ _i : Fin d, q₀ = d*q₀ := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [← he]
  exact Finset.sum_le_sum fun i _ => (unpack_lt (x:=x) (Nat.zero_lt_of_lt p.big) i).le

variable [CharP K 2]

/-- All single-index probes, including both endpoints, have a solution
within the common degree budget. -/
theorem probe_feasible (p : Size d r Q h) (M : UnitsAt q₀ μ) (hΩ : Ω ⊆ μ)
    (hβ : β^(q₀^d)=β) (hi : Function.Injective b₀)
    (hR : ∀ z ∈ Ω, R z = Power.table β u x z) (i : Fin d) (v : ℕ) :
    HasSolution r b₀ Ω (shift r b₀ R i v) (d*q₀) := by
  refine ⟨_,Solves.actual (unpack q₀ d (Power.shiftExponent q₀ r i x v)) u ?_,
    actual_le p β u _⟩
  exact fun z hz => Power.shift_actual_at p M hβ hi i v (hΩ hz) (hR z hz)

/-- Correct values of the combined probe for any nonnegative shift. -/
theorem adjusted_values (p : Size d r Q h) (M : UnitsAt q₀ μ) (hΩ : Ω ⊆ μ)
    (hβ : β^(q₀^d)=β) (hi : Function.Injective b₀)
    (hR : ∀ z ∈ Ω, R z = Power.table β u x z) (t : ℕ) :
    ∀ z ∈ Ω, adjust β R t z = (actual b₀ (unpack q₀ d ((x+t)%N₀)) u).eval z := by
  intro z hz
  rw [Power.add_actual p M hβ hi u x t (hΩ hz),adjust,hR _ hz]

theorem final_feasible (p : Size d r Q h) (M : UnitsAt q₀ μ) (hΩ : Ω ⊆ μ)
    (hβ : β^(q₀^d)=β) (hi : Function.Injective b₀)
    (hR : ∀ z ∈ Ω, R z = Power.table β u x z) (t : ℕ) :
    HasSolution r b₀ Ω (adjust β R t) (d*q₀) :=
  ⟨_,Solves.actual _ u (fun z hz => (adjusted_values p M hΩ hβ hi hR t z hz).symm),
    actual_le p β u _⟩

variable [DecidableEq K]

local notation "Ω₀" => (Mask.omega (r*Q) μ η c)
local notation "v₀" => (pick r Q b₀ Ω₀ R)
local notation "t₀" => (Carry.t q₀ r Q v₀)

/-- One drop cannot occur in a high digit between 2 and Q-13h.
Otherwise the minimum polynomial would contain a removable r-th power. -/
theorem probe (p : Size d r Q h) (M : UnitsAt q₀ μ)
    (hη : η=0 ∨ η=1) (hc : c^q₀=c) (hβ : β^(q₀^d)=β)
    (hi : Function.Injective b₀) (hx : x < N₀) (hu : u ≠ 0)
    (hR : ∀ z ∈ Ω₀, R z = Power.table β u x z) (i : Fin d) :
    v₀ i ≤ Q ∧
      (unpack q₀ d ((x+r*v₀ i*q₀^i.val)%N₀) i/r < 2 ∨
       Q-13*h < unpack q₀ d ((x+r*v₀ i*q₀^i.val)%N₀) i/r) := by
  obtain ⟨hΩ,hcard,_⟩ := Mask.omega_spec p M hη hc
  have hex : ∃ P, Solves r b₀ Ω₀ R P := by
    refine ⟨_,Solves.actual (unpack q₀ d x) u ?_⟩
    exact fun z hz => (Power.actual_eval p M β u hx (hΩ hz)).trans (hR z hz).symm
  have hn : ∃ z ∈ Ω₀, R z ≠ 0 := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
    exact ⟨z,hz,by rw [hR _ hz]; exact Power.table_nz p M hi hu x (hΩ hz)⟩
  have he (z : K) (hz : z ∈ Ω₀) := Power.next_eval p M hβ i (hΩ hz)
  have hb := Power.orbit_nz p hi
  refine ⟨(pick_drop p.rpow p.big hex i (Power.next i) he).le, ?_⟩
  let y := unpack q₀ d (Power.shiftExponent q₀ r i x (v₀ i))
  have hv (z : K) (hz : z ∈ Ω₀) : shift r b₀ R i (v₀ i) z = (actual b₀ y u).eval z :=
    (Power.shift_actual_at p M hβ hi i (v₀ i) (hΩ hz) (hR z hz)).symm
  have hdeg := (Solves.actual (r:=r) (b:=b₀) (Ω:=Ω₀) y u (fun z hz => (hv z hz).symm)).minDegree_le
  refine (pick_outside p hex i (Power.next i) he (hb i)
    (fun _ hz => Power.eval_nz p M hi i (hΩ hz)) hn (y i/r) ?_).imp_left Nat.lt_succ_of_le
  intro hsafe P hp hd
  exact Divisibility.one p M hη hc b₀ hb hi y (fun j => unpack_lt (Nat.zero_lt_of_lt p.big) j)
    u hv hp (hd.le.trans hdeg) i hsafe

/-- The combined shift places every high digit in the safe interval. -/
theorem safe (p : Size d r Q h) (M : UnitsAt q₀ μ)
    (hη : η=0 ∨ η=1) (hc : c^q₀=c) (hβ : β^(q₀^d)=β)
    (hi : Function.Injective b₀) (hx : x < N₀) (hu : u ≠ 0)
    (hR : ∀ z ∈ Ω₀, R z = Power.table β u x z) :
    ∀ i, unpack q₀ d ((x+t₀)%N₀) i/r ≤ Q-13*h := by
  have hv := probe p M hη hc hβ hi hx hu hR
  have := p.hd
  have := p.hr
  have := p.low
  have := p.high
  have := p.hQ
  exact Carry.simultaneous rfl (by omega) (by omega) (by omega) hx v₀
    (fun i => (hv i).1) (fun i => (hv i).2)

/-- Any returned polynomial of minimum degree suffices, irrespective
of the choices of auxiliary polynomials or the solution algorithm. -/
theorem final_eq (p : Size d r Q h) (M : UnitsAt q₀ μ)
    (hη : η=0 ∨ η=1) (hc : c^q₀=c) (hβ : β^(q₀^d)=β)
    (hi : Function.Injective b₀) (hx : x < N₀) (hu : u ≠ 0)
    (hR : ∀ z ∈ Ω₀, R z = Power.table β u x z)
    {P : K[X]} (hp : Solves r b₀ Ω₀ (adjust β R t₀) P)
    (hdeg : P.natDegree ≤ minDegree r b₀ Ω₀ (adjust β R t₀)) :
    P = actual b₀ (unpack q₀ d ((x+t₀)%N₀)) u := by
  have hΩ := (Mask.omega_spec p M hη hc).1
  have hvals := adjusted_values p M hΩ hβ hi hR t₀
  have he := Solves.actual (b:=b₀) (r:=r) (Ω:=Ω₀) (unpack q₀ d ((x+t₀)%N₀)) u
    (fun z hz => (hvals z hz).symm)
  exact Divisibility.all p M hη hc b₀ (Power.orbit_nz p hi) hi _
    (fun i => unpack_lt (Nat.zero_lt_of_lt p.big) i) u hvals hp
    (hdeg.trans he.minDegree_le) (fun _ hz i => Power.eval_nz p M hi i (hΩ hz))
    (safe p M hη hc hβ hi hx hu hR)

theorem unshift (p : Size d r Q h) (hx : x < N₀) (v : Fin d → ℕ) :
    let t := Carry.t q₀ r Q v
    (pack q₀ (unpack q₀ d ((x+t)%N₀)) + (N₀-t))%N₀ = x := by
  let t := Carry.t q₀ r Q v
  have hy : (x+t)%N₀ < N₀ := Nat.mod_lt _ (Power.period_pos p)
  have := p.hd
  have := p.hr
  have := p.hQ
  have ht : t < N₀ := Carry.t_lt_modulus rfl (by omega) (by omega) (by omega) v
  dsimp only
  rw [pack_unpacked (by omega : (x+t)%N₀ < q₀^d)]
  exact Carry.undo hx ht.le

theorem finish_eq (p : Size d r Q h) (M : UnitsAt q₀ μ)
    (hη : η=0 ∨ η=1) (hc : c^q₀=c) (hβ : β^(q₀^d)=β)
    (hi : Function.Injective b₀) (hx : x < N₀) (hu : u ≠ 0)
    (hR : ∀ z ∈ Ω₀, R z = Power.table β u x z)
    {P : K[X]} (hp : Solves r b₀ Ω₀ (adjust β R t₀) P)
    (hdeg : P.natDegree ≤ minDegree r b₀ Ω₀ (adjust β R t₀)) :
    (pack q₀ (read b₀ P) + (N₀-t₀))%N₀ = x := by
  rw [final_eq p M hη hc hβ hi hx hu hR hp hdeg,read_actual (Power.orbit_nz p hi) hi _ hu]
  exact unshift p hx v₀

/-- The coefficient-vector readout applies even when the returned
solution has leading zero coefficients. -/
theorem finish_coeffs (p : Size d r Q h) (M : UnitsAt q₀ μ)
    (hη : η=0 ∨ η=1) (hc : c^q₀=c) (hβ : β^(q₀^d)=β)
    (hi : Function.Injective b₀) (hx : x < N₀) (hu : u ≠ 0)
    (hR : ∀ z ∈ Ω₀, R z = Power.table β u x z)
    {P : K[X]} (hp : Solves r b₀ Ω₀ (adjust β R t₀) P)
    (hdeg : P.natDegree ≤ minDegree r b₀ Ω₀ (adjust β R t₀))
    (a : Fin (d*q₀+1) → K) (ha : ∀ j, a j = P.coeff j.val) :
    (pack q₀ (readCoeffs b₀ a) + (N₀-t₀))%N₀ = x := by
  rw [final_eq p M hη hc hβ hi hx hu hR hp hdeg] at ha
  rw [readCoeffs_digits (Power.orbit_nz p hi) hi
    (fun i => unpack_lt (Nat.zero_lt_of_lt p.big) i) hu _ ha]
  exact unshift p hx v₀

end Recovery

/-- Recovery in characteristic two, from the table on the trace-selected
sample set alone. The common scalar is neither known nor searched for. -/
theorem recover_correct [CharP K 2] [DecidableEq K]
    (p : Size d r Q h) (M : UnitsAt (r*Q) μ) (hη : η=0 ∨ η=1) (hc : c^(r*Q)=c)
    (hβ : β^((r*Q)^d)=β) (hi : Function.Injective (Power.orbit (r*Q) d β)) :
    Normalize.RecoverSpec (Mask.omega (r*Q) μ η c) β ((r*Q)^d-1)
      (recover d r Q (Mask.omega (r*Q) μ η c) β) := by
  intro x hx u hu R hR
  let Ω := Mask.omega (r*Q) μ η c
  let b := Power.orbit (r*Q) d β
  let t := Carry.t (r*Q) r Q (pick r Q b Ω R)
  have hv : ∀ z ∈ Ω, R z = Power.table β u x z := hR
  obtain ⟨P,hP,_⟩ := Recovery.final_feasible p M (Mask.omega_spec p M hη hc).1 hβ hi hv t
  have hm := minimum_spec ⟨P,hP⟩
  exact Recovery.finish_eq p M hη hc hβ hi hx hu hv hm.1 hm.2.le

end BinaryHermite
