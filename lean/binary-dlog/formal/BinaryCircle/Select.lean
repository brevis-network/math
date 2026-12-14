import BinaryCircle.Kernel
import BinaryLog.Linear
import BinaryKummer.Presentation

/-!
# Assembling one primitive projection without factoring the modulus

The remaining modulus k starts at m. For an entry b of a projected
column, keep the gcd of k with a sufficiently high power of b and use
that column on the discarded factor. The power is computed modulo m.
The discarded factor is coprime to its full complement in m, so a
single Bézout coefficient gives the CRT projector. The selected column
is merged immediately, with no list of prime factors.
-/

namespace BinaryCircle.Stream

open BinaryLog.Linear BinaryKummer.Presentation

variable {m k n : ℕ} {I F : Type*}

/-- The unassigned modulus and its complement are coprime. -/
structure Split (m k : ℕ) : Prop where
  dvd : k ∣ m
  cop : k.Coprime (m / k)

/-- The power is evaluated in the original residue ring. -/
def remain (k : ℕ) (b : ZMod m) : ℕ := k.gcd (b^(m.log2+1)).val

/-- CRT idempotent for the whole factor n of m. -/
def projector (m n : ℕ) : ZMod m :=
  ((m/n : ℕ) : ZMod m) * (((m/n).gcdA n : ℤ) : ZMod m)

theorem projector_zero {t : ℕ} (ht : t ∣ m) (hz : t ∣ m/n) :
    ZMod.castHom ht (ZMod t) (projector m n) = 0 := by
  rw [projector, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hz, zero_mul]

theorem projector_one (h : n.Coprime (m/n)) {t : ℕ} (ht : t ∣ m) (hn : t ∣ n) :
    ZMod.castHom ht (ZMod t) (projector m n) = 1 := by
  have he := congrArg (fun z : ℤ => (z : ZMod t)) (Nat.gcd_eq_gcd_ab (m/n) n)
  simp only [h.symm.gcd_eq_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, Nat.cast_one,
    (ZMod.natCast_eq_zero_iff _ _).mpr hn, zero_mul, add_zero] at he
  rw [projector, map_mul, map_natCast, map_intCast]
  exact he.symm

variable [NeZero m]

theorem remain_eq (hk : k ∣ m) (b : ZMod m) :
    remain k b = k.gcd (b.val^(m.log2+1)) := by
  have he : (b^(m.log2+1)).val = b.val^(m.log2+1) % m := by
    rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
  rw [remain, he, Nat.gcd_comm, Nat.gcd_comm k]
  exact Nat.ModEq.gcd_eq (Nat.mod_mod_of_dvd _ hk)

theorem Split.initial (m : ℕ) [NeZero m] : Split m m := by
  exact ⟨dvd_refl _, by rw [Nat.div_self (NeZero.pos m)]; exact Nat.coprime_one_right _⟩

/-- Each cut removes whole prime powers, including when k is a proper
factor of the original modulus. -/
theorem Split.cut (hk : Split m k) (b : ZMod m) :
    Split m (remain k b) ∧ Split m (k / remain k b) := by
  let u := remain k b
  let v := k/u
  have hk₀ := Nat.pos_of_dvd_of_pos hk.dvd (NeZero.pos m)
  have hu : u ∣ k := Nat.gcd_dvd_left _ _
  have hv : v ∣ k := Nat.div_dvd_of_dvd hu
  have huv : u*v = k := Nat.mul_div_cancel' hu
  have hc : v.Coprime b.val := by
    unfold v u
    rw [remain_eq hk.dvd]
    exact BinaryLog.Canonical.strip_coprime hk₀
      ((Nat.le_of_dvd (NeZero.pos m) hk.dvd).trans_lt Nat.lt_log2_self) _
  have hpow : u ∣ b.val^(m.log2+1) := by
    unfold u
    rw [remain_eq hk.dvd]
    exact Nat.gcd_dvd_right _ _
  have hcop : u.Coprime v := Nat.Coprime.of_dvd_left hpow (hc.pow_right _).symm
  have hu₀ := Nat.pos_of_dvd_of_pos hu hk₀
  have hv₀ := Nat.pos_of_dvd_of_pos hv hk₀
  have hmv : m/u = v*(m/k) := Nat.div_eq_of_eq_mul_right hu₀
    (by rw [← mul_assoc, huv, Nat.mul_div_cancel' hk.dvd])
  have hmu : m/v = u*(m/k) := Nat.div_eq_of_eq_mul_right hv₀
    (by rw [← mul_assoc, mul_comm v u, huv, Nat.mul_div_cancel' hk.dvd])
  refine ⟨⟨hu.trans hk.dvd, ?_⟩, ⟨hv.trans hk.dvd, ?_⟩⟩
  · change u.Coprime (m/u)
    rw [hmv]
    exact hcop.mul_right (Nat.Coprime.of_dvd_left hu hk.cop)
  · change v.Coprime (m/v)
    rw [hmu]
    exact hcop.symm.mul_right (Nat.Coprime.of_dvd_left hv hk.cop)

theorem remain_prime (hk : k ∣ m) (b : ZMod m) {p : ℕ} (hp : p.Prime) (hm : p ∣ m) :
    p ∣ remain k b ↔ p ∣ k ∧ ZMod.castHom hm (ZMod p) b = 0 := by
  rw [remain_eq hk, Nat.dvd_gcd_iff, ZMod.castHom_apply, ZMod.cast_eq_val,
    ZMod.natCast_eq_zero_iff]
  exact and_congr_right fun _ =>
    ⟨hp.dvd_of_dvd_pow, fun h => h.trans (dvd_pow_self b.val (Nat.succ_ne_zero _))⟩

/-- Select the new column on n and retain the previous column on m/n.
No column scan is performed for a trivial cut. -/
def patch (n : ℕ) (u v : Column m I) : Column m I :=
  if n = 1 then u else combine (1-projector m n) (projector m n) u v

variable {cols : List I} {u v : Column m I}

omit [NeZero m] in
theorem patch_stored (n : ℕ) (hu : Stored cols u) (hv : Stored cols v) :
    Stored cols (patch n u v) := by
  unfold patch
  split
  · exact hu
  · exact hu.combine hv _ _

variable [DecidableEq I]

omit [NeZero m] in
theorem patch_read (hc : Layout cols) (n : ℕ) (hu : Stored cols u) (hv : Stored cols v) :
    (patch n u v).read = (1-projector m n) • u.read + projector m n • v.read := by
  unfold patch
  split
  · rename_i hn
    rw [hn, projector, Nat.div_one, ZMod.natCast_self, zero_mul, sub_zero,
      one_smul, zero_smul, add_zero]
  · exact read_combine hc hu hv _ _

omit [NeZero m] in
theorem patch_at (hc : Layout cols) (hu : Stored cols u) (hv : Stored cols v)
    {t : ℕ} (ht : t ∣ m) (i : I) :
    ZMod.castHom ht (ZMod t) ((patch n u v).read i) =
      (1-ZMod.castHom ht (ZMod t) (projector m n)) * ZMod.castHom ht (ZMod t) (u.read i) +
        ZMod.castHom ht (ZMod t) (projector m n) * ZMod.castHom ht (ZMod t) (v.read i) := by
  rw [patch_read hc n hu hv]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_sub, map_one]

section Projected

variable [DecidableEq F] {cs : List (F ⊕ I)} {vs : List (Column m (F ⊕ I))}

/-- Scan only coordinates from the scalar summand. The recursion uses
the suffix first and makes each CRT choice exactly once. -/
def pick (cs : List (F ⊕ I)) : List (Column m (F ⊕ I) × I) → ℕ × Column m (F ⊕ I)
  | [] => (m, save cs 0)
  | (v,i) :: xs =>
    let t := pick cs xs
    let k := remain t.1 (v.read (.inr i))
    (k, patch (t.1/k) t.2 v)

/-- At a prime still unassigned every tested entry vanishes. At a
prime already assigned, the assembled column has a nonzero scalar
coordinate. The column remains in the original span. -/
theorem pick_spec (hc : Layout cs) (hvs : StoredList cs vs)
    (xs : List (Column m (F ⊕ I) × I)) (hs : ∀ x ∈ xs, x.1 ∈ vs) :
    let t := pick cs xs
    Split m t.1 ∧ Stored cs t.2 ∧ t.2.read ∈ space vs ∧
      ∀ p : ℕ, p.Prime → ∀ h : p ∣ m,
        (p ∣ t.1 → ∀ x ∈ xs, ZMod.castHom h (ZMod p) (x.1.read (.inr x.2)) = 0) ∧
        (¬ p ∣ t.1 → ∃ i, ZMod.castHom h (ZMod p) (t.2.read (.inr i)) ≠ 0) := by
  induction xs with
  | nil =>
    refine ⟨Split.initial m, ⟨0,rfl⟩, ?_, fun p _ h => ⟨by simp, fun hn => (hn h).elim⟩⟩
    simp only [pick, read_save hc.cover, Submodule.zero_mem]
  | cons x xs ih =>
    rcases x with ⟨v,i⟩
    have hv : v ∈ vs := hs _ (List.mem_cons_self ..)
    have hstore := hvs v hv
    obtain ⟨hsp, ht, hmem, hp⟩ := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    let t := pick cs xs
    let b := v.read (.inr i)
    let k := remain t.1 b
    let n := t.1 / k
    obtain ⟨hk, hn⟩ := hsp.cut b
    have hkt : k ∣ t.1 := Nat.gcd_dvd_left _ _
    refine ⟨hk, patch_stored n ht hstore, ?_, fun p hprime h => ?_⟩
    · change (patch n t.2 v).read ∈ space vs
      rw [patch_read hc n ht hstore]
      exact (space vs).add_mem ((space vs).smul_mem _ hmem)
        ((space vs).smul_mem _ (read_mem hv))
    · let φ := ZMod.castHom h (ZMod p)
      obtain ⟨hbad, hgood⟩ := hp p hprime h
      have he : p ∣ k ↔ p ∣ t.1 ∧ φ b = 0 := remain_prime hsp.dvd b hprime h
      constructor
      · intro hpk
        obtain ⟨hpt,hb⟩ := he.mp hpk
        exact List.forall_mem_cons.mpr ⟨hb, hbad hpt⟩
      · intro hpk
        by_cases hpt : p ∣ t.1
        · have hpn : p ∣ n := by
            apply (hprime.dvd_mul.mp (show p ∣ k*n by rw [Nat.mul_div_cancel' hkt]; exact hpt)).resolve_left
            exact hpk
          have hb : φ b ≠ 0 := fun hz => hpk (he.mpr ⟨hpt,hz⟩)
          refine ⟨i, ?_⟩
          change φ ((patch n t.2 v).read (.inr i)) ≠ 0
          rw [patch_at hc ht hstore h, projector_one hn.cop h hpn, sub_self,
            zero_mul, zero_add, one_mul]
          exact hb
        · have ht' : ¬ p ∣ n := fun hpn => hpt (hpn.trans (Nat.div_dvd_of_dvd hkt))
          have hcomp : p ∣ m/n := (hprime.dvd_mul.mp (show p ∣ m/n*n by
            rw [Nat.div_mul_cancel hn.dvd]; exact h)).resolve_right ht'
          obtain ⟨j, hj⟩ := hgood hpt
          refine ⟨j, ?_⟩
          change φ ((patch n t.2 v).read (.inr j)) ≠ 0
          rw [patch_at hc ht hstore h, projector_zero h hcomp, sub_zero,
            one_mul, zero_mul, add_zero]
          exact hj

variable [Fintype I]

/-- The existence of a single primitive projection ensures that all
prime powers have been assigned. The final projection is primitive
even if no individual coordinate was a unit modulo m. -/
theorem pick_complete (hc : Layout cs) (hvs : StoredList cs vs)
    {ops : List I} (hi : ∀ i, i ∈ ops)
    {x : Vec m (F ⊕ I)} (hx : x ∈ space vs) (hprim : Primitive (x ∘ Sum.inr)) :
    let t := pick cs (vs.product ops)
    t.1 = 1 ∧ t.2.read ∈ space vs ∧ Primitive (t.2.read ∘ Sum.inr) := by
  let t := pick cs (vs.product ops)
  obtain ⟨hs, _, hmem, hp⟩ := pick_spec hc hvs (vs.product ops) (by
    rintro ⟨v,i⟩ hv
    exact (List.mem_product.mp hv).1)
  have ha (p : ℕ) (hpr : p.Prime) (h : p ∣ m) : ¬p ∣ t.1 := by
    intro hd
    have hz := (hp p hpr h).1 hd
    let φ := ZMod.castHom h (ZMod p)
    obtain ⟨i, he⟩ := (primitive_iff_local _).mp hprim p hpr h
    apply he
    refine space_induct (P := fun y => φ (y (.inr i)) = 0) hx
      (fun v hv => hz (v,i) (List.mem_product.mpr ⟨hv,hi i⟩)) (map_zero φ) ?_ ?_
    · intro a b ha hb
      rw [Pi.add_apply, map_add, ha, hb, zero_add]
    · intro a y hy
      rw [Pi.smul_apply, smul_eq_mul, map_mul, hy, mul_zero]
  refine ⟨?_, hmem, (primitive_iff_local _).mpr (fun p hpr h => (hp p hpr h).2 (ha p hpr h))⟩
  by_contra hn
  obtain ⟨p,hpr,hp'⟩ := Nat.exists_prime_and_dvd hn
  exact ha p hpr (hp'.trans hs.dvd) hp'

end Projected

end BinaryCircle.Stream
