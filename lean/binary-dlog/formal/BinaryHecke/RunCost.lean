import BinaryHecke.Run
import BinaryLog.ExecuteCost

/-!
# Table storage and sizes for the checked procedure

The stored object here is the exponent vector, excluding the field
presentations, the labellings and the public decoder. The online schedule
uses the accounting of `BinaryLog.Execute.Cost`. Separate estimates are
given for the finite searches and small-prime comparisons. These estimates
do not cover constructing geometric data or the Hecke table.
-/

namespace BinaryHecke.Finish

open BinaryLog Parameters

variable {n a s q N C r : ℕ}

section Storage

/-- A materialized fixed-length bit string, in the order of the samples. -/
def encodeTable (n : ℕ) (v : Vector ℕ r) : Vector Bool (r*n) :=
  Vector.ofFn (Encode.encode (Equiv.refl _) n v.get)

def decodeTable (n : ℕ) (w : Vector Bool (r*n)) : Vector ℕ r :=
  Vector.ofFn (Encode.decode (Equiv.refl _) n w.get)

private theorem get_ofFn {X : Type*} (f : Fin r → X) : (Vector.ofFn f).get = f := by
  funext i
  simp [Vector.get]
  rfl

theorem decode_encode (n : ℕ) (v : Vector ℕ r)
    (hv : ∀ i, v.get i < 2^n-1) : decodeTable n (encodeTable n v) = v := by
  rw [decodeTable,encodeTable,get_ofFn,Encode.decode_encode_logs _ _ v.get hv]
  apply Vector.ext
  intro i h
  rw [Vector.getElem_ofFn]
  rfl

theorem encode_decode (n : ℕ) (w : Vector Bool (r*n)) :
    encodeTable n (decodeTable n w) = w := by
  rw [encodeTable,decodeTable,get_ofFn,Encode.encode_decode]
  apply Vector.ext
  intro i h
  rw [Vector.getElem_ofFn]
  rfl

variable {F I E K : Type*} [Field F] [Field I] [Field K] [DecidableEq K] [DecidableEq I]

def compileBits (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2)) :
    Option (Vector Bool ((2^a)^2*n)) :=
  (compile p T log idx).map (encodeTable n)

variable [Fintype I] [Fintype F] [CharP K 2] [PerfectRing K 2]

theorem compileBits_decode (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2)) :
    (compileBits p T log idx).map (decodeTable n) = compile p T log idx := by
  cases ht : compile p T log idx with
  | none => rw [compileBits,ht]; rfl
  | some v =>
    obtain ⟨_,γ,_,hl⟩ := compile_spec p T log idx ht
    have hv (j) : v.get j < 2^n-1 := by
      obtain ⟨i,rfl⟩ := idx.surjective j
      exact (hl i).2
    rw [compileBits,ht,Option.map_some,Option.map_some,decode_encode n v hv]

/-- Passing through the bit representation leaves all answers unchanged,
including a failed verification. -/
theorem run_bits (p : Good n a s q N C) (T : Plan a N F I E K)
    (log : E → ZMod (remaining n q C)) (idx : I ≃ Fin ((2^a)^2)) (x y : K) :
    ((compileBits p T log idx).map fun w => online p T idx (decodeTable n w) x y) =
      run p T log idx x y := by
  rw [run,← compileBits_decode p T log idx,Option.map_map]
  rfl

end Storage

namespace Cost

theorem radix (p : Good n a s q N C) : s ≤ 2^17*n^2 :=
  p.upper.trans_eq (by ring)

theorem base (p : Good n a s q N C) : q ≤ 2^136*n^16 :=
  p.q_bound.trans_eq (by ring)

theorem degree (p : Good n a s q N C) : a*8*N+1 ≤ 2^8*n^2 := by
  have ha : a ≤ 17+2*n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    rw [← p.s_eq,pow_add,Nat.mul_comm 2 n,pow_mul]
    exact (radix p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  rw [p.N_eq]
  have hn := p.hn
  have ht := Nat.mul_le_mul_right (2*n) (Nat.mul_le_mul_right 8 ha)
  nlinarith

/-- Exact input to the bit encoder has polynomial length. -/
theorem storage (p : Good n a s q N C) : (2^a)^2*n ≤ 2^34*n^5 := by
  rw [← p.s_eq]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (radix p) 2)).trans_eq (by ring)

theorem online_bound {F I : Type*} [Fintype F] [Fintype I]
    (p : Good n a s q N C) (hF : Fintype.card F=s) (hI : Fintype.card I=s^2) :
    Execute.Cost.schedule F I (a*8*N) s (8*N) ≤ 2^232*n^26 := by
  have hd : 3 ≤ 8*N := by have := p.N_pos; omega
  calc
    _ ≤ 2^20*(a*8*N+1)*s^12 :=
      Execute.Cost.schedule_bound _ hF hI hd (PlanSearch.size p)
    _ ≤ 2^20*(2^8*n^2)*(2^17*n^2)^12 := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (degree p)) (Nat.pow_le_pow_left (radix p) _)
    _ = _ := by ring

theorem search_bound {I J : Type*} (p : Good n a s q N C)
    (idx : I ≃ Fin ((2^a)^2)) (labels : J ≃ Fin (q^2)) :
    let r := (Search.elements idx).length
    let t := (Search.elements labels).length
    t+r*t+r ≤ 3*2^408*n^48 := by
  exact (search_slots p idx labels).2.2.trans
    ((Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (base p) 3)).trans_eq (by rw [mul_pow,← pow_mul,← pow_mul,← mul_assoc]))

/-- Number of comparisons in the prime-power table for exactly the label
order used by `coordinates`. The cutoff exponent C is a fixed parameter. -/
theorem comparison_bound {I K : Type*} [Field K] [DecidableEq K]
    (p : Good n a s q N C) (A : I → K) (idx : I ≃ Fin ((2^a)^2)) :
    let is := Search.elements idx
    (is.map (fun i => (PrimePower.measuredTable A (2^n-1) (smooth n q C)
      (factors p) is i).2)).sum ≤ 2^35*n^5 * (2^136*n^16)^C := by
  intro is
  have hl : is.length = s^2 := by rw [p.s_eq]; exact Search.length_elements idx
  have hs : smooth n q C < 2^n := (Nat.div_le_self _ _).trans_lt (Good.M_lt n)
  have hb (r : ℕ) (hr : r.Prime) (hd : r ∣ smooth n q C) : r ≤ q^C := p.small_prime hr hd
  have ht := PrimePower.measuredTable_total A (2^n-1) (factors p) hs hb is is
  rw [hl] at ht
  have hq : s^2 ≤ q^C := by
    refine le_trans ?_ p.q_le
    rw [p.q_eq]
    exact Nat.pow_le_pow_right (by have := p.s_large; omega) (by decide)
  have hc := Nat.pow_le_pow_left (base p) C
  have hw : s^2*n ≤ 2^34*n^5 := by rw [p.s_eq]; exact storage p
  rw [← Nat.mul_assoc] at ht
  exact ht.trans ((Nat.mul_le_mul hw (show s^2+q^C ≤ 2*(2^136*n^16)^C by omega)).trans_eq
    (by ring))

end Cost

end BinaryHecke.Finish
