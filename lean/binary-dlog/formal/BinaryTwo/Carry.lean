import BinaryTwo.Basic
import BinaryLog.Radix
import Mathlib.Data.Nat.ModEq

/-!
# Simultaneous centering after the first two-polynomial interpolation

Each radix-s² digit is split at weight s. Both the incoming cyclic carry
and the carry between the two halves are bits. The multiplicity estimates
therefore leave a margin around the center of each half-digit.
-/

namespace BinaryTwo.Carry

open BinaryLog.Radix

variable {s d x : ℕ}

theorem digit_lt (hs : 0 < s) (ν μ : ℕ) :
    s*((s/2+s-ν%s)%s) + ((s/2+μ+1)%s) < s*s := by
  have hl := Nat.mod_lt (s/2+μ+1) hs
  have hh := Nat.mod_lt (s/2+s-ν%s) hs
  have hu := Nat.mul_le_mul_left s hh
  rw [Nat.mul_succ] at hu
  omega

theorem movement_lt (p : Size d s) (ν μ : Fin d → ℕ) :
    movement s ν μ < (s*s)^d := by
  have hs : 0 < s := by have := p.hd; have := p.hs; omega
  exact pack_lt (Nat.mul_pos hs hs) _ fun _ => digit_lt hs _ _

/-- A pair of one-bit carries for an arbitrary pair of valid masks. -/
theorem split_carries (hs : 0 < s) (hx : x < (s*s)^d - 1)
    (w t : Fin d → ℕ) (hw : ∀ i, w i < s) (ht : ∀ i, t i < s) (i : Fin d) :
    let y := (x + pack (s*s) (fun j => s*w j+t j)) % ((s*s)^d-1)
    ∃ a b : ℕ, a ≤ 1 ∧ b ≤ 1 ∧
      high s d y i = (high s d x i + w i + a) % s ∧
      low s d y i = (low s d x i + t i + b) % s := by
  have hmask (j : Fin d) : s*w j+t j < s*s := by
    have hu := Nat.mul_le_mul_left s (hw j)
    rw [Nat.mul_succ] at hu
    have := ht j
    omega
  obtain ⟨b, hb, heq⟩ := carry_bit (Nat.mul_pos hs hs) hx _ hmask i
  rw [Nat.mod_add_mod] at heq
  obtain ⟨a, ha, hc⟩ := quotient_carry (unpack (s*s) d x i) (s*w i+t i) s b hs hb
  have hdiv : (s*w i+t i)/s = w i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt (ht i), Nat.zero_add]
  have hmod : (s*w i+t i)%s = t i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ht i)]
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · unfold high
    rw [heq, Nat.mod_mul_right_div_self, hc, hdiv]
  · unfold low
    rw [heq, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
    have hh : s*w i+t i ≡ t i [MOD s] := by
      change (s*w i+t i)%s = t i%s
      rw [hmod, Nat.mod_eq_of_lt (ht i)]
    exact (((Nat.mod_modEq _ s).symm.add hh).add_right b)

/-- The first multiplicity determines the shifted high half up to a
one-sided error and its incoming carry. -/
theorem high_exact (p : Size d s) {a ν c : ℕ} (ha : a < s) (hc : c ≤ 1)
    (hν : (ν+s-a)%s ≤ 4*d+4) :
    (a + (s/2+s-ν%s)%s + c) % s = s/2 - (ν+s-a)%s + c := by
  have := p.hd
  have := p.hs
  have hs : 0 < s := by omega
  have hδ : a + (ν+s-a)%s ≡ ν [MOD s] := by
    calc
      _ ≡ a + (ν+s-a) [MOD s] := (Nat.mod_modEq _ _).add_left _
      _ = ν+s := by omega
      _ ≡ ν [MOD s] := Nat.add_mod_right _ _
  have hw : ν + (s/2+s-ν%s)%s ≡ s/2 [MOD s] := by
    calc
      _ ≡ ν%s + (s/2+s-ν%s) [MOD s] := (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _)
      _ = s/2+s := by have := Nat.mod_lt ν hs; omega
      _ ≡ s/2 [MOD s] := Nat.add_mod_right _ _
  have heq : a + (s/2+s-ν%s)%s + c ≡ s/2 - (ν+s-a)%s + c [MOD s] := by
    apply Nat.ModEq.add_right_cancel' ((ν+s-a)%s)
    calc
      _ = a + (ν+s-a)%s + (s/2+s-ν%s)%s + c := by omega
      _ ≡ ν + (s/2+s-ν%s)%s + c [MOD s] := (hδ.add_right _).add_right _
      _ ≡ s/2+c [MOD s] := hw.add_right _
      _ = _ := by omega
  exact ((Nat.mod_modEq _ _).trans heq).eq_of_lt_of_lt (Nat.mod_lt _ hs) (by omega)

/-- The second multiplicity places the low half on the other side of
the center. -/
theorem low_exact (p : Size d s) {b μ c : ℕ} (hc : c ≤ 1)
    (hμ : (μ+b+1)%s ≤ 4*d+4) :
    (b + (s/2+μ+1)%s + c) % s = s/2 + (μ+b+1)%s + c := by
  have := p.hd
  have := p.hs
  have hs : 0 < s := by omega
  have heq : b + (s/2+μ+1)%s + c ≡ s/2 + (μ+b+1)%s + c [MOD s] := by
    calc
      _ ≡ b + (s/2+μ+1) + c [MOD s] := ((Nat.mod_modEq _ _).add_left _).add_right _
      _ = s/2 + (μ+b+1) + c := by omega
      _ ≡ _ [MOD s] := ((Nat.mod_modEq _ _).symm.add_left _).add_right _
  exact ((Nat.mod_modEq _ _).trans heq).eq_of_lt_of_lt (Nat.mod_lt _ hs) (by omega)

/-- All shifted digits satisfy both central intervals from the two
multiplicity estimates. No further choice of the first solution is used. -/
theorem bounds (p : Size d s) (hx : x < (s*s)^d - 1)
    (ν μ : Fin d → ℕ) (hap : Approximate s d x ν μ) :
    Central s d ((x + movement s ν μ) % ((s*s)^d-1)) := by
  have := p.hd
  have := p.hs
  have hs : 0 < s := by omega
  intro i
  have hhi : high s d x i < s :=
    (Nat.div_lt_iff_lt_mul hs).mpr (unpack_lt (Nat.mul_pos hs hs) i)
  obtain ⟨hν, hμ⟩ := hap i
  obtain ⟨a, b, ha, hb, heq, heq'⟩ := split_carries hs hx
    (fun i => (s/2+s-ν i%s)%s) (fun i => (s/2+μ i+1)%s)
    (fun _ => Nat.mod_lt _ hs) (fun _ => Nat.mod_lt _ hs) i
  rw [movement, heq, heq', high_exact p hhi ha hν, low_exact p hb hμ]
  omega

theorem undo (p : Size d s) (hx : x < (s*s)^d-1) (ν μ : Fin d → ℕ) :
    let N := (s*s)^d-1
    (((x+movement s ν μ) % N + N) - movement s ν μ) % N = x := by
  let N := (s*s)^d-1
  let z := movement s ν μ
  have hz : z ≤ N := by
    have := movement_lt p ν μ
    unfold z N
    omega
  change (((x+z)%N+N)-z)%N = x
  rw [Nat.add_sub_assoc hz, Nat.mod_add_mod, Nat.add_assoc,
    Nat.add_sub_of_le hz, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

end BinaryTwo.Carry
