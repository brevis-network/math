import BinaryPT.SmoothCRT
import BinaryPT.Field
import BinaryPT.Range
import BinaryPT.FindMinimum

/-!
# Computing a prime-power component

At digit j, the inputs of the recursive digit solver are obtained by
raising the original two field elements to p^(e-j). This allows a
single forward loop to recover the digits in increasing order. The
only value enumerations are exponents up to e, and digits below p.
-/

namespace BinaryPT

open BinaryHermite (Report)
open BinaryLog.PrimePower (solve nextDigit)
open BinaryTwo.ReportCost (height_le height_eq solve_lt)

variable {I : Type} {X : I → Tree}

theorem P.minRange {n d : I → ℕ} {f : I → ℕ → Prop} [∀ i, DecidablePred (f i)]
    (hn : P X n) (hs : Small X n) (hd : P X d)
    (hf : PFOnList X (fun i => List.range (n i)) (fun i j => decide (f i j))) :
    P X (fun i =>
      let s := (Finset.range (n i)).filter (f i)
      if h : s.Nonempty then s.min' h else d i) :=
  (((hn.range hs).find? hf).getD hd).congr fun i => by
    rw [find_minimum (n i) (f i)]
    dsimp only
    split <;> rfl

namespace PField

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)]
    {x y : ∀ i, K i} {p e r : I → ℕ}

theorem primeHeight (hK : PField X K) (hp : P X p) (he : P X e) (hs : Small X e)
    (hx : P X x) : P X (fun i => Report.height (p i) (e i) (x i)) := by
  refine he.succ.minRange (f := fun i j => x i ^ (p i ^ j) = 1) hs.succ (P.const X 0) ?_
  intro J Y σ h j hj hu
  have hj' : Small Y j := (hs.pull h).mono fun t =>
    Nat.le_of_lt_succ (List.mem_range.mp (hj t))
  have F := hK.pull h
  exact F.eq (F.pow (hx.pull h) ((hp.pull h).npow hu hj')) F.one

theorem primeDigit (hK : PField X K) (hp : P X p) (hps : Small X p)
    (he : P X e) (hs : Small X e) (hx : P X x) (hy : P X y) (hr : P X r) :
    P X (fun i => nextDigit (p i) (e i) (x i) (y i) (r i)) := by
  unfold nextDigit
  apply P.getD _ (P.const X 0)
  apply (hp.range hps).find?
  intro J Y σ h j _ hj
  have hu := (hr.pull h).nadd (((hp.npow he hs).pull h).nmul hj)
  exact (hK.pull h).eq ((hK.pull h).pow (hx.pull h) hu) (hy.pull h)

private def low {F : Type} [Field F] [DecidableEq F] (p e : ℕ) (x y : F) (j : ℕ) : ℕ :=
  solve p j (x ^ (p ^ (e-j))) (y ^ (p ^ (e-j)))

private theorem low_succ {F : Type} [Field F] [DecidableEq F] (p e : ℕ) (x y : F)
    (j : ℕ) (hj : j < e) :
    low p e x y (j+1) = low p e x y j + p^j *
      nextDigit p j (x ^ (p ^ (e-(j+1)))) (y ^ (p ^ (e-(j+1)))) (low p e x y j) := by
  have h (z : F) : (z ^ (p ^ (e-(j+1))))^p = z ^ (p ^ (e-j)) := by
    rw [← pow_mul, ← pow_succ, show e-(j+1)+1 = e-j by omega]
  simp only [low, solve, h]

theorem primeSolve (hK : PField X K) (hp : P X p) (hps : Small X p)
    (hpr : ∀ i, (p i).Prime) (he : P X e) (hs : Small X e) (hx : P X x) (hy : P X y) :
    P X (fun i => solve (p i) (e i) (x i) (y i)) := by
  refine (he.loop (A := fun _ _ => ℕ) hs (fun i => low (p i) (e i) (x i) (y i)) ?_
    (P.const X 0) ?_).congr ?_
  · obtain ⟨k,hk⟩ := (hp.npow he hs).width
    exact ⟨k, fun i j hj => le_trans (Nat.succ_le_succ (Nat.size_le_size
      ((solve_lt (hpr i) j _ _).le.trans (Nat.pow_le_pow_right (hpr i).pos hj)))) (hk i)⟩
  · intro J Y σ h j hj hu hr
    have F := hK.pull h
    have hP := hp.pull h
    have hj' : Small Y j := (hs.pull h).mono fun t => (hj t).le
    have he' := hP.npow ((he.pull h).nsub hu.succ) ((hs.pull h).sub _)
    have hv := F.primeDigit hP (hps.pull h) hu hj'
      (F.pow (hx.pull h) he') (F.pow (hy.pull h) he') hr
    exact (hr.nadd ((hP.npow hu hj').nmul hv)).congr fun t => (low_succ _ _ _ _ _ (hj t)).symm
  · intro i
    simp only [low, Nat.sub_self, pow_zero, pow_one]

theorem primeReport (hK : PField X K) (hp : P X p) (hps : Small X p)
    (hpr : ∀ i, (p i).Prime) (he : P X e) (hs : Small X e) (hx : P X x) (hy : P X y) :
    P X (fun i => Report.prime (p i) (e i) (x i) (y i)) := by
  have hk := hK.primeHeight hp he hs hx
  have hks : Small X (fun i => Report.height (p i) (e i) (x i)) :=
    hs.mono fun i => (height_eq _ _ _).symm.trans_le (height_le _ _ _)
  have ht := hp.npow hk hks
  exact ht.reportMk ((hK.eq (hK.pow hy ht) hK.one).ite
    (hK.primeSolve hp hps hpr hk hks hx hy).some (P.const X (none : Option ℕ)))

end PField
end BinaryPT
