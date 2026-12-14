import BinaryLog.Orbit
import Mathlib.Data.Nat.Factorization.Basic

/-!
# A uniquely verifiable table of norm logarithms

Fix an ordered list of table indices covering every index. Given putative
logarithms, compute the element orders that those logs predict, merge the
elements using only powers, gcds and lcms, and check all logarithms against
the resulting base. The merge algorithm itself never uses factorization.
-/

namespace BinaryLog.Canonical

section Arithmetic

/-- Large powers suffice to remove the entire part of m supported on x. -/
theorem strip_coprime {m n : ℕ} (hm : 0 < m) (hn : m < 2^n) (x : ℕ) :
    Nat.Coprime (m / Nat.gcd m (x ^ n)) x := by
  apply Nat.coprime_of_dvd
  intro p hp hv hx
  let u := Nat.gcd m (x ^ n)
  have hu : u ∣ m := Nat.gcd_dvd_left _ _
  have hu₀ : 0 < u := Nat.pos_of_dvd_of_pos hu hm
  let e := u.factorization p
  have heu : p^e ∣ u := (hp.pow_dvd_iff_le_factorization hu₀.ne').mpr le_rfl
  have hem : p^(e+1) ∣ m := by
    rw [pow_succ]
    exact (Nat.mul_dvd_mul heu hv).trans (Nat.mul_div_cancel' hu).dvd
  have he : e+1 ≤ n := by
    by_contra! h
    have hpow := (Nat.pow_le_pow_left hp.two_le n).trans (Nat.pow_le_pow_right hp.pos h.le)
    exact (hn.not_ge (hpow.trans (Nat.le_of_dvd hm hem)))
  have hex : p^(e+1) ∣ x^n := (Nat.pow_dvd_pow p he).trans (pow_dvd_pow_of_dvd hx n)
  have hbad : e+1 ≤ e := (hp.pow_dvd_iff_le_factorization hu₀.ne').mp (Nat.dvd_gcd hem hex)
  omega

private theorem lcm_div_eq_div_gcd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a.lcm b / b = a / a.gcd b := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  apply Nat.div_eq_of_eq_mul_right hb
  apply Nat.mul_left_cancel hg
  rw [Nat.gcd_mul_lcm, mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b), mul_comm]

/-- Split the lcm into a divisor of each order with pairwise coprime parts. -/
theorem split_lcm {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a.lcm b < 2^n) :
    let m := a.lcm b
    let u := m.gcd ((m/b)^n)
    let v := m/u
    u ∣ a ∧ v ∣ b ∧ u.Coprime v ∧ u*v = m := by
  let m := a.lcm b
  let u := m.gcd ((m/b)^n)
  let v := m/u
  have hm : 0 < m := Nat.lcm_pos ha hb
  have hu : u ∣ m := Nat.gcd_dvd_left _ _
  have hv : v ∣ m := Nat.div_dvd_of_dvd hu
  have hux : u ∣ (m/b)^n := Nat.gcd_dvd_right _ _
  have hcop : (m/b).Coprime (m/a) := by
    unfold m
    rw [lcm_div_eq_div_gcd ha hb, Nat.lcm_comm, lcm_div_eq_div_gcd hb ha, Nat.gcd_comm b a]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b ha)
  have hvx : v.Coprime (m/b) := strip_coprime hm hn _
  have huy := Nat.Coprime.of_dvd_left hux (hcop.pow_left n)
  exact ⟨huy.dvd_of_dvd_mul_right (by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left a b)]; exact hu),
    hvx.dvd_of_dvd_mul_right (by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right a b)]; exact hv),
    Nat.Coprime.of_dvd_left hux (hvx.pow_right n).symm, Nat.mul_div_cancel' hu⟩

end Arithmetic


section Merge

variable {I H : Type*} [CommMonoid H]

/-- Merge two elements using supplied integer orders. -/
def merge (n : ℕ) (x y : H) (a b : ℕ) : H :=
  let m := a.lcm b
  let u := m.gcd ((m / b)^n)
  let v := m / u
  x ^ (a / u) * y ^ (b / v)

theorem orderOf_merge (n : ℕ) (x y : H) (ha : 0 < orderOf x) (hb : 0 < orderOf y)
    (hn : (orderOf x).lcm (orderOf y) < 2^n) :
    orderOf (merge n x y (orderOf x) (orderOf y)) = (orderOf x).lcm (orderOf y) := by
  obtain ⟨hu, hv, hc, he⟩ := split_lcm ha hb hn
  have hu' := orderOf_pow_orderOf_div ha.ne' hu
  have hv' := orderOf_pow_orderOf_div hb.ne' hv
  unfold merge
  rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime]
  · rw [hu', hv', he]
  · rwa [hu', hv']

/-- Process a fixed list in reverse order, starting from the identity. The
second coordinate records the lcm computed from the given integers. -/
def assemble (n : ℕ) (A : I → H) (ord : I → ℕ) : List I → H × ℕ
  | [] => (1, 1)
  | i :: is =>
    let old := assemble n A ord is
    (merge n old.1 (A i) old.2 (ord i), old.2.lcm (ord i))

/-- If the supplied orders are exact, the stated order at every step is exact
and is a common multiple of the orders of all the elements encountered. -/
theorem assemble_spec {L n : ℕ} (hL : 0 < L) (hn : L < 2^n)
    (A : I → H) (hA : ∀ i, A i ^ L = 1) (is : List I) :
    let z := assemble n A (fun i => orderOf (A i)) is
    orderOf z.1 = z.2 ∧ z.2 ∣ L ∧ ∀ i ∈ is, orderOf (A i) ∣ z.2 := by
  induction is with
  | nil => simp [assemble]
  | cons i is ih =>
    let z := assemble n A (fun j => orderOf (A j)) is
    have hzo : orderOf z.1 = z.2 := ih.1
    have hzd : orderOf z.1 ∣ L := hzo.symm ▸ ih.2.1
    have hid : orderOf (A i) ∣ L := orderOf_dvd_of_pow_eq_one (hA i)
    have hld := Nat.lcm_dvd hzd hid
    have ho := orderOf_merge n z.1 (A i)
      (Nat.pos_of_dvd_of_pos hzd hL) (Nat.pos_of_dvd_of_pos hid hL)
      ((Nat.le_of_dvd hL hld).trans_lt hn)
    rw [hzo] at ho hld
    refine ⟨ho, hld, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with he|he
    · subst j
      exact Nat.dvd_lcm_right _ _
    · exact dvd_trans (ih.2.2 j he) (Nat.dvd_lcm_left _ _)

end Merge


section Verification

variable {I H : Type*} [CommMonoid H] {L n N B : ℕ}

/-- Joint order criterion inherited from injectivity of the common-power
encoding before the norm. -/
theorem faithful_norms (bases : I → H) (ha : ∀ i, bases i ^ N = 1)
    (hinj : Function.Injective (commonPowers (N := N) bases))
    (hBL : B * L = N) (hB : 0 < B) :
    ∀ r : ℕ, (∀ i, (bases i ^ B) ^ r = 1) → L ∣ r := by
  intro r hr
  have he : commonPowers bases ((B*r : ℕ) : ZMod N) =
      commonPowers bases (0 : ZMod N) := by
    funext i
    rw [commonPowers, commonPowers, ZMod.val_natCast, ZMod.val_zero, pow_zero,
      pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (ha i), pow_mul, hr i]
  have hd := (ZMod.natCast_eq_zero_iff _ N).mp (hinj he)
  rw [← hBL] at hd
  exact Nat.dvd_of_mul_dvd_mul_left hB hd

/-- Even incorrect integer hints can produce only an L-th root of unity.
This proof does not use any assumption on the claimed orders. -/
theorem assemble_power (n : ℕ) (A : I → H) (hA : ∀ i, A i ^ L = 1)
    (ord : I → ℕ) (is : List I) : (assemble n A ord is).1 ^ L = 1 := by
  induction is with
  | nil => simp [assemble]
  | cons i is ih =>
    simp only [assemble, merge, mul_pow]
    rw [pow_right_comm _ _ L, ih, pow_right_comm (A i) _ L, hA, one_pow, one_pow, mul_one]

/-- Orders predicted by a putative logarithm vector. -/
def predicted (L : ℕ) (logs : I → ℕ) (i : I) : ℕ := L / Nat.gcd L (logs i)

/-- The proposed base is recomputed, not part of the advice. -/
def candidate (n L : ℕ) (A : I → H) (is : List I) (logs : I → ℕ) : H :=
  (assemble n A (predicted L logs) is).1

/-- Verification tests only bounds and powers. -/
def Valid (n L : ℕ) (A : I → H) (is : List I) (logs : I → ℕ) : Prop :=
  ∀ i, logs i < L ∧ candidate n L A is logs ^ logs i = A i

instance [Fintype I] [DecidableEq H] (A : I → H) (is : List I) (logs : I → ℕ) :
    Decidable (Valid n L A is logs) := by
  unfold Valid
  infer_instance

theorem predicted_of_logs (hL : 0 < L) (A : I → H) (logs : I → ℕ)
    (g : H) (hg : orderOf g = L) (hpow : ∀ i, g ^ logs i = A i) :
    predicted L logs = (fun i => orderOf (A i)) := by
  have hg' : IsOfFinOrder g := orderOf_pos_iff.mp (by rw [hg]; exact hL)
  funext i
  rw [predicted, ← hpow i, hg'.orderOf_pow, hg]

/-- Faithfulness forces a successfully verified base to have full order. -/
theorem Valid.order {A : I → H} {is : List I} {logs : I → ℕ}
    (h : Valid n L A is logs) (hA : ∀ i, A i ^ L = 1)
    (faithful : ∀ r : ℕ, (∀ i, A i ^ r = 1) → L ∣ r) :
    orderOf (candidate n L A is logs) = L := by
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one
    (assemble_power n A hA (predicted L logs) is))
  apply faithful
  intro i
  rw [← (h i).2, pow_right_comm, candidate, pow_orderOf_eq_one, one_pow]

/-- A correct list of orders gives a base of full order. -/
theorem assembly_order (hL : 0 < L) (hn : L < 2^n)
    (A : I → H) (hA : ∀ i, A i ^ L = 1)
    (faithful : ∀ r : ℕ, (∀ i, A i ^ r = 1) → L ∣ r)
    (is : List I) (cover : ∀ i, i ∈ is) :
    orderOf (assemble n A (fun i => orderOf (A i)) is).1 = L := by
  obtain ⟨ho, hd, he⟩ := assemble_spec hL hn A hA is
  rw [ho]
  exact Nat.dvd_antisymm hd (faithful _ fun i => orderOf_dvd_iff_pow_eq_one.mp (he i (cover i)))

end Verification


section Uniqueness

variable {I K : Type*} [Field K] {n N L B : ℕ}

/-- The bounded vector of logarithms accepted by the verifier exists and is
unique. The proof chooses the true orders only to establish existence. -/
theorem existsUnique_valid (hL : 0 < L) (hn : L < 2^n)
    (A : I → K) (hA : ∀ i, A i ^ L = 1)
    (faithful : ∀ r : ℕ, (∀ i, A i ^ r = 1) → L ∣ r)
    (is : List I) (cover : ∀ i, i ∈ is) :
    ∃! logs : I → ℕ, Valid n L A is logs := by
  let g := (assemble n A (fun i => orderOf (A i)) is).1
  have hg : orderOf g = L := assembly_order hL hn A hA faithful is cover
  have hfin : IsOfFinOrder g := orderOf_pos_iff.mp (by rw [hg]; exact hL)
  have hprim : IsPrimitiveRoot g L := IsPrimitiveRoot.iff_orderOf.mpr hg
  let : NeZero L := ⟨hL.ne'⟩
  choose logs hlt hp using fun i => hprim.eq_pow_of_pow_eq_one (hA i)
  have ht := predicted_of_logs hL A logs g hg hp
  refine ⟨logs, ?_, ?_⟩
  · intro i
    refine ⟨hlt i, ?_⟩
    rw [candidate, ht]
    exact hp i
  · intro logs' hv
    have ht' := predicted_of_logs hL A logs' _ (hv.order hA faithful) (fun i => (hv i).2)
    funext i
    have hv' := (hv i).2
    rw [candidate, ht'] at hv'
    have he := hfin.pow_eq_pow_iff_modEq.mp (hv'.trans (hp i).symm)
    rw [hg, Nat.ModEq, Nat.mod_eq_of_lt (hv i).1, Nat.mod_eq_of_lt (hlt i)] at he
    exact he

/-- Instantiation for a norm-log table. Injectivity is that of the
common-power code in the larger multiplicative group. -/
theorem existsUnique_norm_table (hL : 0 < L) (hn : L < 2^n)
    (bases : I → K) (ha : ∀ i, bases i ^ N = 1)
    (hinj : Function.Injective (commonPowers (N := N) bases))
    (hBL : B * L = N) (hB : 0 < B) (is : List I) (cover : ∀ i, i ∈ is) :
    ∃! logs : I → ℕ, Valid n L (fun i => bases i ^ B) is logs := by
  have hA : ∀ i, (bases i ^ B) ^ L = 1 := by
    intro i
    rw [← pow_mul, hBL, ha]
  exact existsUnique_valid hL hn _ hA (faithful_norms bases ha hinj hBL hB) is cover

/-- A valid vector alone suffices for the arbitrary-base solver.
No generator or order factorization is part of the advice. -/
theorem solveWithVerifiedAdvice_correct {M : Type*} [Fintype M]
    [DecidableEq (I → K)] [NeZero N] [NeZero L]
    (bases : I → K) (hN : Odd N) (ha : ∀ i, bases i ^ N = 1)
    (answers : (I → K) → M → Finset (ZMod N))
    (short : ∀ t i, (answers t i).card ≤ 2)
    (covers : ∀ x, 2 * Fintype.card M <
      3 * (Finset.univ.filter fun i => x ∈ answers (commonPowers bases x) i).card)
    (hBL : B * L = N) (hB : 0 < B) (is : List I)
    (logs : I → ℕ) (hv : Valid n L (fun i => bases i ^ B) is logs)
    (g h : K) (hg : g ^ L = 1) (hh : h ^ L = 1) :
    match solveWithAdvice bases answers L B logs g h with
    | none => ¬∃ x : ℕ, g ^ x = h
    | some x => g ^ x = h ∧ ∀ y : ℕ, g ^ y = h → x ≤ y := by
  have hA : ∀ i, (bases i ^ B) ^ L = 1 := by
    intro i
    rw [← pow_mul, hBL, ha]
  let γ := candidate n L (fun i => bases i ^ B) is logs
  have hγ : γ ^ L = 1 := assemble_power n _ hA _ is
  exact solveWithAdvice_correct bases hN ha answers short covers hBL hB γ hγ logs
    (fun i => (hv i).2) g h hg hh

end Uniqueness

end BinaryLog.Canonical
