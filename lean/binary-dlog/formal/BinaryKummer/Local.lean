import BinaryKummer.Cofactor
import BinaryKummer.Correlation
import BinaryKummer.Global
import BinaryKummer.Presentation
import BinaryKummer.Rank
import BinaryKummer.System

/-!
# Reducing the same Kummer matrix at every prime

All rows are constructed over the composite modulus.  A one-digit lift
exists separately at each prime and is used only in the proof of rank.
No combined choice of a sign over the integers is required.
-/

namespace BinaryKummer.Global

variable {F K U : Type*} [Field F] [Field K] [CommGroup U]
  [Fintype F] [DecidableEq F] [DecidableEq U]
  {q d m ℓ e : ℕ} {g c : Fˣ}

/-- The portion of the ambient multiplicative order on which the
rank calculation is applied.  The index condition preserves full
prime-power precision even for a target in a proper subfield. -/
structure Retained (m q d : ℕ) : Prop where
  size : 4 ≤ q
  eq : q = d+1
  even : Even q
  dvd : m ∣ q^(2*d)-1
  const : m.Coprime (q^2-1)
  full : ((q^(2*d)-1)/m).Coprime m

namespace Retained

theorem odd (H : Retained m q d) : Odd d := by
  obtain ⟨u, hu⟩ := H.even
  have := H.eq
  exact ⟨u-1, by omega⟩

theorem pos (H : Retained m q d) : 0 < m :=
  Nat.pos_of_dvd_of_pos H.dvd (Cofactor.kummer_pos (by have := H.size; omega)
    (by have := H.size; have := H.eq; omega))

theorem data (H : Retained m q d) (hcard : Fintype.card F = q)
    (hg : orderOf g = d) (hc : c^2 = g) : Nonempty (Data m q d g c) :=
  exists_data (by have := H.size; omega) H.eq H.odd H.dvd H.const hcard g c hg hc

omit [Fintype F] [DecidableEq F] in
theorem ne (H : Retained m q d) (hg : orderOf g = d) (hc : c^2 = g) : c ≠ 1 := by
  intro e
  have h := hg
  rw [← hc, e, one_pow, orderOf_one] at h
  have := H.size
  have := H.eq
  omega

theorem lift (H : Retained m q d) (hcard : Fintype.card F = q)
    (hg : orderOf g = d) (hc : c^2 = g) [Fact ℓ.Prime] (hl : ℓ ∣ m) :
    ∃ e : ℕ, 0 < e ∧ ℓ^e ∣ m ∧ Nonempty (Lift.Data ℓ e q d g c) := by
  have hp := (Fact.out : ℓ.Prime)
  have hq := H.size
  have hqd := H.eq
  have hd : 0 < d := by omega
  have hq' : 2 ≤ q := by omega
  have hD := Cofactor.kummer_pos hq' hd
  have hℓ : ℓ ≠ 2 := by
    intro h
    have ht := hl.trans H.dvd
    rw [h] at ht
    obtain ⟨u, hu⟩ := Cofactor.kummer_odd hq' H.even hd
    omega
  have hn : ¬ ℓ ∣ q^2-1 := fun h =>
    hp.not_dvd_one (H.const.gcd_eq_one ▸ Nat.dvd_gcd hl h : ℓ ∣ 1)
  obtain ⟨e, he, hm, hx⟩ := Cofactor.exact_power hD H.dvd H.full hp hl
  exact ⟨e, he, hm, Lift.exists_data he hℓ hq' hqd H.odd hn (hm.trans H.dvd)
    hx hcard g c hg hc⟩

end Retained

namespace Data

variable (D : Data m q d g c) (A : Circle F K U q)

/-- The single matrix used in the computation. -/
abbrev rows := system A c D.χ D.h D.ε

theorem row_red (E : Lift.Data ℓ e q d g c) (hdvd : ℓ^e ∣ m) (r : Row F U) (i : U) :
    ZMod.castHom hdvd (ZMod (ℓ^e)) (D.rows A r i) =
      Lift.red ℓ e (system A c E.χ E.h E.ε r i) := by
  rw [rows, map_system, map_system, D.char_red E hdvd, D.h_red E hdvd, D.sign_red E hdvd]

theorem row_prime [Fact ℓ.Prime] (E : Lift.Data ℓ e q d g c) (he : 0 < e)
    (hdvd : ℓ^e ∣ m) (hl : ℓ ∣ m) (r : Row F U) (i : U) :
    ZMod.castHom hl (ZMod ℓ) (D.rows A r i) =
      Lift.modPrime ℓ e (system A c E.χ E.h E.ε r i) := by
  rw [rows, map_system, map_system, D.char_prime E he hdvd, D.h_prime E he hdvd,
    D.sign_prime E he hdvd]

variable [CharP F 2] [CharP K 2] [Fintype U]

/-- Any primitive null vector modulo the retained order determines every
solution over each of its residue fields. -/
theorem local_rank (H : Retained m q d) (hc : c^2 = g)
    {p : U → ZMod m} (hp : Presentation.Primitive p)
    (htrue : ∀ r, D.rows A r ⬝ᵥ p = 0) :
    Presentation.LocalRankOne (D.rows A) p := by
  have hcard := D.card.trans H.eq.symm
  have : NeZero m := ⟨H.pos.ne'⟩
  intro ℓ hℓ hl a ha
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨e, he, hdvd, ⟨E⟩⟩ := H.lift hcard D.gen hc hl
  let r := ZMod.castHom hdvd (ZMod (ℓ^e))
  have hr (x : ZMod m) : Tensor.toPrime ℓ e he (r x) = ZMod.castHom hl (ZMod ℓ) x := by
    rw [Tensor.toPrime, ← RingHom.comp_apply, ZMod.castHom_comp]
  have ht := Correlation.tensor_hyp A E.χ E.sum_char (H.ne D.gen hc) hcard
  have hred : Tensor.Solution (P A c E.χ) (N A c E.χ) (T A c E.χ)
      q c E.χ E.h E.ε (Lift.red ℓ e) (r ∘ p) := by
    apply (system_iff ..).mpr
    intro j
    simp only [← D.row_red A E hdvd, Function.comp_apply]
    simpa only [dotProduct, map_sum, map_mul, map_zero] using congrArg r (htrue j)
  have hprime : Tensor.Solution (P A c E.χ) (N A c E.χ) (T A c E.χ)
      q c E.χ E.h E.ε (Lift.modPrime ℓ e) a := by
    apply (system_iff ..).mpr
    intro j
    simp only [← D.row_prime A E he hdvd hl]
    exact ha j
  obtain ⟨i, hi⟩ := (Presentation.primitive_iff_local p).mp hp ℓ hℓ hl
  obtain ⟨t, ht⟩ := ht.proportional E he hred hprime
    ⟨i, by simpa only [Function.comp_apply, hr] using hi⟩
  refine ⟨t, fun j => ?_⟩
  rw [ht, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Function.comp_apply, hr]

end Data
end BinaryKummer.Global
