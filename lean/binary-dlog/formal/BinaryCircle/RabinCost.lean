import BinaryCircle.Rabin
import BinaryCircle.DenseCost

/-!
# Arithmetic bounds for the irreducibility search

The counts follow the short-circuiting comparisons in Rabin. They
charge coefficient-field operations and comparisons with the same
convention as DenseCost. Repeated squaring keeps the variable residue
at the linear width of the input. Intermediate convolution and dividend
lists have at most twice that width.
-/

namespace BinaryCircle.Rabin.Cost

open BinaryTwo BinaryTwo.Synthetic Polynomial VectorField.Cost

variable {K : Type*} [Field K] [DecidableEq K] {d L : ℕ}

def squarings (f : List K) : ℕ → List K → ℕ
  | 0,_ => 0
  | m+1,v =>
    let w := Dense.mul v v
    convolution v v + DenseCost.division w f + squarings f m (Dense.rem w f)

theorem squarings_bound (f : List K) (m : ℕ) (v : List K)
    (hf : f.length ≤ L) (hv : v.length ≤ L) (hp : 0 < (poly f).natDegree) :
    (square f m v).length ≤ L ∧ squarings f m v ≤ 42*(L+1)^2*m := by
  induction m generalizing v with
  | zero => simp [square,squarings,hv]
  | succ m ih =>
    have hn : poly f ≠ 0 := fun h => by simp [h] at hp
    have hmul : (Dense.mul v v).length ≤ 2*L := by
      exact (Dense.mul_length v v).trans (by omega)
    have hrem : (Dense.rem (Dense.mul v v) f).length ≤ L := by
      apply (Dense.rem_length _ _).trans
      have ht := top_lt f hn
      have hd := natDegree_mod_lt (poly (Dense.mul v v)) hp.ne'
      omega
    obtain ⟨hs,hcost⟩ := ih _ hrem
    rw [square,squarings,Nat.mul_succ]
    have hc : convolution v v + DenseCost.division (Dense.mul v v) f ≤ 42*(L+1)^2 := by
      calc
        _ ≤ 2*L*L + 10*(2*L+1)^2 := by
          apply Nat.add_le_add
          · exact (convolution_bound _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hv) hv)
          · exact (DenseCost.division_bound _ _ hmul (hf.trans (by omega))).2
        _ ≤ _ := by nlinarith
    exact ⟨hs,by omega⟩

def comparison (f v : List K) : ℕ :=
  let w := Dense.add v (Dense.mon 1 (-1))
  1+min v.length 2 + DenseCost.gcd f w + (Dense.gcd f w).length+1

theorem comparison_bound (f v : List K) (hL : 2 ≤ L)
    (hf : f.length ≤ L) (hv : v.length ≤ L) :
    comparison f v ≤ 16*(L+1)^3 := by
  have hw : (Dense.add v (Dense.mon 1 (-1))).length ≤ L := by
    rw [Dense.add_length]
    exact max_le hv (by simpa [Dense.mon] using hL)
  obtain ⟨h₁,h₂⟩ := DenseCost.gcd_bound _ _ hf hw
  unfold comparison
  dsimp only
  have h : 1+min v.length 2 ≤ 3 := by omega
  nlinarith [Nat.zero_le (L^3)]

def visits (m : ℕ) (f : List K) : ℕ → List K → ℕ
  | 0,_ => 0
  | n+1,v =>
    let w := square f m v
    squarings f m v + comparison f w + if compareX f w then visits m f n w else 0

theorem visits_bound (m : ℕ) (f : List K) (n : ℕ) (v : List K)
    (hL : 2 ≤ L) (hf : f.length ≤ L) (hv : v.length ≤ L) (hp : 0 < (poly f).natDegree) :
    visits m f n v ≤ (42*(L+1)^2*m + 16*(L+1)^3)*n := by
  induction n generalizing v with
  | zero => simp [visits]
  | succ n ih =>
    rw [visits,Nat.mul_succ,add_comm (_ * n)]
    obtain ⟨hw,hcost⟩ := squarings_bound f m v hf hv hp
    apply Nat.add_le_add (Nat.add_le_add hcost (comparison_bound f _ hL hf hw))
    split
    · exact ih _ hw
    exact Nat.zero_le _

def test (m : ℕ) (f : List K) : ℕ :=
  let d := (Dense.top f).1
  f.length+1 + if 0 < d then visits m f (d/2) [0,1] else 0

def budget (m d : ℕ) : ℕ :=
  d+2 + (42*(d+2)^2*m+16*(d+2)^3)*(d/2)

theorem test_bound (m : ℕ) (f : List K) (hd : (poly f).natDegree = d)
    (hl : f.length = d+1) : test m f ≤ budget m d := by
  rw [test,budget,Dense.top_spec,hd,hl]
  apply Nat.add_le_add le_rfl
  split
  · rename_i hh
    exact visits_bound m f (d/2) [0,1] (show 2 ≤ d+1 by omega) hl.le
      (by change 2 ≤ d+1; omega) (by rwa [hd])
  exact Nat.zero_le _

/-- Evaluation costs for the candidates are supplied separately.
The enumeration and list traversal itself are excluded. -/
def search {T : Type*} (m : ℕ) (f : T → List K) (extra : T → ℕ) : List T → ℕ
  | [] => 0
  | t::ts => extra t + test m (f t) + if check m (f t) then 0 else search m f extra ts

theorem search_bound {T : Type*} (m : ℕ) (f : T → List K) (extra : T → ℕ)
    (ts : List T) {C : ℕ} (hd : ∀ t, (poly (f t)).natDegree = d)
    (hl : ∀ t, (f t).length = d+1) (hc : ∀ t, extra t ≤ C) :
    search m f extra ts ≤ (C+budget m d) * ts.length := by
  induction ts with
  | nil => simp [search]
  | cons t ts ih =>
    rw [search,List.length_cons,Nat.mul_succ,add_comm (_ * ts.length)]
    apply Nat.add_le_add (Nat.add_le_add (hc t) (test_bound m _ (hd t) (hl t)))
    split
    · exact Nat.zero_le _
    exact ih

end BinaryCircle.Rabin.Cost
