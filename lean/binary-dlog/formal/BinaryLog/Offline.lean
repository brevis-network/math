import BinaryLog.PublicReduction

/-!
# Two batches of smaller-field logarithms suffice to produce the canonical code

This is an oracle reduction. The first batch asks for the logarithm of each
projected base's inverse. A gcd/lcm construction then produces one generator.
The second batch asks for the logarithms of the projected bases relative
to that generator.
-/

namespace BinaryLog.Offline

open Canonical Pipeline

variable {I K L : Type*} [Field K] [Field L] {n m : ℕ}

/-- Correctness is needed only on the subgroup of m-th roots of unity. -/
def Oracle (m : ℕ) (oracle : K → K → Option ℕ) : Prop :=
  ∀ g h, g ^ m = 1 → h ^ m = 1 → Correct g h (oracle g h)

private theorem nonzero {x : K} (hm : 0 < m) (hx : x ^ m = 1) : x ≠ 0 := by
  intro he
  rw [he, zero_pow hm.ne'] at hx
  exact zero_ne_one hx

/-- Exact orders, including order one, from the first batch. -/
theorem order_exact {oracle : K → K → Option ℕ} (ho : Oracle m oracle)
    (hm : 0 < m) {x : K} (hx : x ^ m = 1) :
    (oracle x x⁻¹).getD 0 + 1 = orderOf x := by
  have hne := nonzero hm hx
  have hp := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hx) hm
  have hprev : x ^ (orderOf x - 1) = x⁻¹ := by
    apply mul_right_cancel₀ hne
    rw [← pow_succ, Nat.sub_add_cancel hp, pow_orderOf_eq_one, inv_mul_cancel₀ hne]
  have h := ho x x⁻¹ hx (by rw [inv_pow, hx, inv_one])
  cases he : oracle x x⁻¹ with
  | none =>
    rw [he, Correct] at h
    exact (h ⟨_,hprev⟩).elim
  | some a =>
    rw [he, Correct] at h
    have hle := h.2 _ hprev
    have hge : orderOf x ≤ a + 1 :=
      orderOf_le_of_pow_eq_one (by omega) (by rw [pow_succ, h.1, inv_mul_cancel₀ hne])
    simp only [Option.getD_some]
    omega

/-- First batch indexed by the public sampling field. -/
def orders (oracle : K → K → Option ℕ) (A : I → K) (i : I) : ℕ :=
  (oracle (A i) (A i)⁻¹).getD 0 + 1

/-- Second batch, using only the public parameters and the first answers. -/
def logarithms (oracle : K → K → Option ℕ) (A : I → K) (g : K) (i : I) : ℕ :=
  (oracle g (A i)).getD 0

/-- Build a vector of canonical logarithms from the two batches. -/
def fill (n : ℕ) (oracle : K → K → Option ℕ) (A : I → K) (is : List I) : I → ℕ :=
  let g := (assemble n A (orders oracle A) is).1
  logarithms oracle A g

/-- The output of the second batch passes the verifier without supplying
orders or a generator to the verifier. -/
theorem fill_valid {oracle : K → K → Option ℕ} (ho : Oracle m oracle) (hm : 0 < m)
    (hn : m < 2 ^ n) (A : I → K) (hA : ∀ i, A i ^ m = 1)
    (faithful : ∀ r : ℕ, (∀ i, A i ^ r = 1) → m ∣ r)
    (is : List I) (cover : ∀ i, i ∈ is) : Valid n m A is (fill n oracle A is) := by
  let g := (assemble n A (orders oracle A) is).1
  have horders : orders oracle A = (fun i => orderOf (A i)) :=
    funext fun i => order_exact ho hm (hA i)
  have hg : orderOf g = m := by
    unfold g
    rw [horders]
    exact assembly_order hm hn A hA faithful is cover
  have hgm : g ^ m = 1 := hg ▸ pow_orderOf_eq_one g
  let _ : NeZero m := ⟨hm.ne'⟩
  have hprim : IsPrimitiveRoot g m := IsPrimitiveRoot.iff_orderOf.mpr hg
  have hlogs (i : I) : logarithms oracle A g i < m ∧ g ^ logarithms oracle A g i = A i := by
    obtain ⟨x, hx, he⟩ := hprim.eq_pow_of_pow_eq_one (hA i)
    have h := ho g (A i) hgm (hA i)
    unfold logarithms
    cases hv : oracle g (A i) with
    | none =>
      rw [hv, Correct] at h
      exact (h ⟨x,he⟩).elim
    | some y =>
      rw [hv, Correct] at h
      exact ⟨lt_of_le_of_lt (h.2 x he) hx, h.1⟩
  have hp := predicted_of_logs hm A (logarithms oracle A g) g hg fun i => (hlogs i).2
  change Valid n m A is (logarithms oracle A g)
  intro i
  refine ⟨(hlogs i).1, ?_⟩
  rw [Canonical.candidate, hp, ← horders]
  exact (hlogs i).2

/-- A solver in the smaller field may be used on the projected bases by
inverting the embedding there. -/
theorem oracle_of_inverse {oracle : L → L → Option ℕ}
    (ho : ∀ g h, g ≠ 0 → h ≠ 0 → Correct g h (oracle g h))
    (hm : 0 < m) (f : L →+* K) (back : K → L)
    (hinv : ∀ x : K, x ^ m = 1 → f (back x) = x) :
    Oracle m (fun g h => oracle (back g) (back h)) := by
  intro g h hg hh
  have hn (x : K) (hx : x ^ m = 1) : back x ≠ 0 := by
    intro he
    exact nonzero hm hx (by rw [← hinv x hx, he, map_zero])
  have hp := (correct_map f (back g) (back h) _).mpr (ho _ _ (hn g hg) (hn h hh))
  rwa [hinv g hg, hinv h hh] at hp

/-- Every m-th root lies in the embedded field of size m+1.
An implementation can invert this embedding by binary linear algebra. -/
theorem in_image [Fintype L] (hm : 0 < m) (hL : Fintype.card L = m+1)
    (f : L →+* K) (x : K) (hx : x ^ m = 1) : ∃ y, f y = x := by
  obtain ⟨g, _, hg, _⟩ := Model.exists_full_generator L
  rw [Nat.card_eq_fintype_card, hL, Nat.add_sub_cancel] at hg
  have hprim : IsPrimitiveRoot g m := IsPrimitiveRoot.iff_orderOf.mpr hg
  have hfg : IsPrimitiveRoot (f g) m := hprim.map_of_injective f.injective
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨i, _, hi⟩ := hfg.eq_pow_of_pow_eq_one hx
  exact ⟨g ^ i, by rw [map_pow, hi]⟩


section Table

variable {F : Type*} [Field F] [Field I] {k d : ℕ}

/-- Build the bit string using two indexed batches of subgroup queries. -/
def makeCode (A : Data k d F I K) (idx : I ≃ Fin ((2 ^ k) ^ 2)) (n : ℕ)
    (oracle : K → K → Option ℕ) : Advice.Bits n k :=
  let projected := fun z => normBase (2 ^ k) A.e A.α z ^ normPower (2 ^ k) d n
  Encode.encode idx n (fill n oracle projected (List.ofFn idx.symm))

variable [Fintype F] [Fintype I] [DecidableEq I] [DecidableEq K] [CharP K 2] [PerfectRing K 2]

/-- The two batches yield the uniquely accepted word. Only the proof uses
the order criterion and the faithfulness of the common-power map. -/
theorem makeCode_passes (A : Data k d F I K) (idx : I ≃ Fin ((2 ^ k) ^ 2))
    (b : Size.Bounds n k d) (hs : Sound (2 ^ k) A) {oracle : K → K → Option ℕ}
    (ho : Oracle (2 ^ n - 1) oracle) :
    PublicReduction.verify A idx (makeCode A idx n oracle) = true := by
  let _ : NeZero ((2 ^ k) ^ d - 1) := ⟨hs.group_pos.ne'⟩
  let bases := normBase (2 ^ k) A.e A.α
  let projected := fun i => bases i ^ normPower (2 ^ k) d n
  let is := List.ofFn idx.symm
  have hfaith := faithful_norms bases hs.exponent hs.injective (hs.norm_mul b) (hs.norm_pos b)
  have hp (i : I) : projected i ^ (2 ^ n - 1) = 1 := by
    unfold projected bases
    rw [← pow_mul, hs.norm_mul b, hs.exponent]
  have hcover (i : I) : i ∈ is := List.mem_ofFn.mpr ⟨idx i, idx.symm_apply_apply i⟩
  have ht : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
  have hv := fill_valid ho b.hM ht projected hp hfaith is hcover
  change Canonical.verify n (2 ^ n - 1) projected is
    (Encode.decode idx n (Encode.encode idx n (fill n oracle projected is))) = true
  rw [Encode.decode_encode_logs _ _ _ (fun i => (hv i).1), verify_eq_true_iff _ _ _ _ hcover]
  exact hv

/-- The same construction using only an ordinary solver in a field of
size `2^n`. The map `back` inverts the public embedding on its image. -/
theorem with_input_oracle (A : Data k d F I K) (idx : I ≃ Fin ((2 ^ k) ^ 2))
    (b : Size.Bounds n k d) (hs : Sound (2 ^ k) A)
    [Fintype L] (hL : Fintype.card L = 2 ^ n)
    (f : L →+* K) (back : K → L) (hinv : Function.LeftInverse back f)
    {oracle : L → L → Option ℕ}
    (ho : ∀ g h, g ≠ 0 → h ≠ 0 → Correct g h (oracle g h)) :
    PublicReduction.verify A idx
      (makeCode A idx n (fun g h => oracle (back g) (back h))) = true := by
  refine makeCode_passes A idx b hs (oracle_of_inverse ho b.hM f back ?_)
  intro x hx
  have hcard : Fintype.card L = 2 ^ n - 1 + 1 :=
    hL.trans (Nat.sub_add_cancel (Nat.pow_pos (by decide))).symm
  obtain ⟨y,rfl⟩ := in_image b.hM hcard f x hx
  rw [hinv y]

end Table

end BinaryLog.Offline
