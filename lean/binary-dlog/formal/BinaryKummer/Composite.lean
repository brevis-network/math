import BinaryKummer.Local
import BinaryKummer.Affine
import BinaryKummer.Circle
import BinaryKummer.LogData

/-!
# True coordinates and the composite-modulus Kummer presentation

The first half verifies all the displayed rows on an arbitrary additive
logarithm.  The last theorem gives the exact relation module, with just
the generation condition stated separately.
-/

namespace BinaryKummer.Global.Data

variable {F K U L : Type*} [Field F] [Field K] [CommGroup U] [Field L]
  [Fintype F] [Fintype K] [Fintype U] [DecidableEq F]
  [CharP F 2] [CharP L 2] {q d m : ℕ} {g c : Fˣ}
  (D : Data m q d g c) {A : Circle F K U q}
  {f : K →+* L} {θ : L} {log : L → ZMod m}

/-- Derive the entire polar behaviour from the basic Kummer equation. -/
theorem log_data (H : Retained m q d) (hA : Polar A) (hc : c^2 = g)
    (hθq : θ^q = (f (A.e c.val))^2 * θ) (hθ : θ ≠ 0)
    (hadd : ∀ x y : L, x ≠ 0 → y ≠ 0 → log (x*y) = log x + log y) :
    LogData A c D.χ D.ε f θ log ∧ log θ = 0 := by
  have hd : q - 1 = d := by rw [H.eq, Nat.add_sub_cancel]
  exact LogData.of_log hA H.size (hd.symm ▸ H.odd) (by rw [hd, hc, D.gen])
    hθq hθ hadd D.unit_const (by rw [hd, D.sign_eq]) D.sign_sq (by rw [hc, D.char_eq])

variable [CharP K 2] [DecidableEq U]

/-- Every row vanishes identically on the true coordinates. -/
theorem true_rows (H : Retained m q d) (hA : Polar A) (hc : c^2 = g)
    (hd : LogData A c D.χ D.ε f θ log) :
    ∀ r, D.rows A r ⬝ᵥ (fun i => log (θ + f (A.u i))) = 0 := by
  let p : U → ZMod m := fun i => log (θ + f (A.u i))
  have hn := H.ne D.gen hc
  have ha := Affine.eigen hA hd hn D.sum_char D.sign_sq D.square
  have ht : Tensor.Solution (P A c D.χ) (N A c D.χ) (T A c D.χ) q c D.χ
      D.h D.ε (RingHom.id (ZMod m)) p := by
    refine ⟨?_, ha.1, ha.2, hd.circle hA hn⟩
    change (J U (ZMod m)).mulVec p = D.ε • p
    funext i
    rw [Tensor.J_action]
    exact hd.inv i
  exact (system_iff ..).mp ht

open Presentation in
/-- Exactness over the composite modulus. The local rank proof uses
all prime powers at their true precisions, not only their residues. -/
theorem exact_rows (H : Retained m q d) (hA : Polar A) (hc : c^2 = g)
    (hd : LogData A c D.χ D.ε f θ log)
    (hp : Primitive (fun i => log (θ + f (A.u i)))) :
    let p := fun i => log (θ + f (A.u i))
    relations (D.rows A) = LinearMap.ker (evaluate p) ∧
      IsAddCyclic ((U → ZMod m) ⧸ relations (D.rows A)) ∧
      Nat.card ((U → ZMod m) ⧸ relations (D.rows A)) = m := by
  have : NeZero m := ⟨H.pos.ne'⟩
  have ht := D.true_rows H hA hc hd
  have hr := D.local_rank A H hc hp ht
  exact ⟨span_eq_ker hp ht hr, cyclic_of_local hp ht hr⟩

end BinaryKummer.Global.Data
