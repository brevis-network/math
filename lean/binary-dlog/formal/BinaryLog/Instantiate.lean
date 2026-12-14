import BinaryLog.Models
import BinaryLog.Pipeline
import BinaryLog.Scalar
import BinaryLog.Size

/-!
# Field and radix parameters realizing the reconstruction hypotheses

The sampling field and the ambient field below depend on the integer
parameters only. They are independent of the input field presentation and
of both input elements.
-/

namespace BinaryLog.Model

/-- The auxiliary field has degree `d` over the radix field. -/
theorem ambient_card {n k d : ℕ} (hb : Size.Bounds n k d) :
    Nat.card (GaloisField 2 (k*d)) = (2^k)^d := by
  have hd : 0 < d := lt_of_lt_of_le (by decide) hb.hd
  rw [GaloisField.card 2 _ (Nat.mul_pos hb.hk hd).ne', pow_mul]

/-- For this model, raising to the quotient of group orders really is
the norm after embedding the smaller field. -/
theorem norm_is_power {n k d : ℕ} (hb : Size.Bounds n k d)
    {L : Type*} [Field L] [Fintype L] [Algebra L (GaloisField 2 (k*d))]
    (hL : Fintype.card L = 2^n) (x : GaloisField 2 (k*d)) :
    algebraMap L (GaloisField 2 (k*d)) (Algebra.norm L x) =
      x ^ (((2^k)^d - 1) / (2^n - 1)) := by
  rw [FiniteField.algebraMap_norm_eq_pow, ambient_card hb, Nat.card_eq_fintype_card, hL]

/-- The two Frobenius orbits, the digit encoding, the injection used by the
pairwise-independent masks, and the distinguished digit all exist. -/
theorem exists_sound {n k d : ℕ} (hb : Size.Bounds n k d)
    [Fintype (GaloisField 2 (k*2))] :
    ∃ A : Pipeline.Data k d (GaloisField 2 k) (GaloisField 2 (k*2)) (GaloisField 2 (k*d)),
      Pipeline.Sound (2^k) A := by
  let _ : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 2 k) = 2^k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 _ hb.hk.ne']
  have hc' : Fintype.card (GaloisField 2 (k*2)) = (2^k)^2 := by
    have hk := hb.hk
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 _ (by omega), pow_mul]
  obtain ⟨e, α, hinj, hperiod⟩ := exists_model k d hb.hk hb.hd hb.heven
  obtain ⟨u, hu, hsep, hne, _⟩ :=
    choose_scalar _ _ e α hc' hb.hd hb.hsize hinj
  have hd := hb.hd
  let p : Fin d := ⟨0, by omega⟩
  have hu0 : u ≠ 0 := by
    intro he
    have h := hne (p,true)
    simp [orbit, he] at h
  have hlarge : α ^ ((2^k)^2) ≠ α := by
    intro he
    have h : (⟨2, by omega⟩ : Fin d) = p := hinj (by simpa [p] using he)
    exact (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val h)
  have hdq : d ≤ 2^k := by
    have := (Pipeline.size_bounds hd hb.hsize).2.1
    omega
  let enc := Fintype.equivFinOfCardEq hc
  let ξ := (Fin.castLEEmb hdq).trans enc.symm.toEmbedding
  exact ⟨⟨e, α, u, enc, ξ, p⟩, hd, rfl, hb.hsize, hc', hu, hu0, hperiod, hlarge, hsep, hne⟩

end BinaryLog.Model
