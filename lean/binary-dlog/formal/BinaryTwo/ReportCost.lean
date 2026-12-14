import BinaryHermite.PointReport
import BinaryLog.PrimePowerCost
import BinaryTwo.Fast
import BinaryTwo.Square

/-!
# Binary powering for the two-input smooth computation

Every field power is evaluated by the binary algorithm. The accompanying
list charges the exponents of the powers, counting a full scan at every
digit even if the search stops early. It also counts the order and
membership tests, and both projections at every CRT split. This bounds
field multiplications in the smooth stage, excluding integer arithmetic.
-/

namespace BinaryTwo.ReportCost

open BinaryHermite BinaryLog BinaryLog.PrimePower BinaryTwo.Fast

variable {K : Type*} [Field K] [DecidableEq K] {p e m b n a q d : ℕ}

/-- Upper bound on the work spent on a sequence of field powers. -/
def products (es : List ℕ) : ℕ := (es.map multiplications).sum

/-- A log of at most h powers, with exponents at most t. -/
structure Bound (es : List ℕ) (h t : ℕ) : Prop where
  size : es.length ≤ h
  width : ∀ j ∈ es, j ≤ t

theorem Bound.products_le {es : List ℕ} {h t : ℕ} (he : Bound es h t) (ht : t < 2^n) :
    products es ≤ h*(2*n) := by
  have h (j) (hj : j ∈ es.map multiplications) : j ≤ 2*n := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact multiplications_le ((he.width i hi).trans_lt ht)
  exact ((es.map multiplications).sum_le_card_nsmul (2*n) h).trans
    (by simp only [List.length_map,smul_eq_mul]; exact Nat.mul_le_mul_right _ he.size)

theorem add_digit_lt {i r : ℕ} (hr : r < p^e) (hi : i < p) :
    r + p^e*i < p^(e+1) := by
  calc
    _ < p^e + p^e*i := Nat.add_lt_add_right hr _
    _ = p^e*(i+1) := by rw [Nat.mul_succ,Nat.add_comm]
    _ ≤ p^(e+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hi

/-- The low digits remain in range even before the membership check. -/
theorem solve_lt (hp : p.Prime) (k : ℕ) (x y : K) : solve p k x y < p^k := by
  induction k generalizing x y with
  | zero => simp [solve]
  | succ k ih =>
    rw [solve]
    apply add_digit_lt (ih _ _)
    unfold nextDigit
    cases h : (List.range p).find? _ with
    | none => exact hp.pos
    | some j => exact List.mem_range.mp (List.mem_of_find?_eq_some h)

/-- The list charges p trial powers for every digit. -/
def digits (p : ℕ) : ℕ → K → K → ℕ × List ℕ
  | 0, _, _ => (0,[])
  | e+1, x, y =>
    let r := digits p e (power x p) (power y p)
    let k := fun i => r.1 + p^e*i
    let i := ((List.range p).find? fun i => decide (power x (k i) = y)).getD 0
    (k i,p :: p :: ((List.range p).map k ++ r.2))

theorem digits_eq (p e : ℕ) (x y : K) : (digits p e x y).1 = solve p e x y := by
  induction e generalizing x y with
  | zero => rfl
  | succ e ih => simp only [digits,power_eq,ih,solve,nextDigit]

theorem digits_bound (hp : p.Prime) (e : ℕ) (x y : K) :
    Bound (digits p e x y).2 (e*(2+p)) (p^e) := by
  induction e generalizing x y with
  | zero => simp [digits,Bound.mk]
  | succ e ih =>
    have ht := ih (power x p) (power y p)
    have h₁ := Nat.pow_le_pow_right hp.pos (by omega : e ≤ e+1)
    have h₂ := Nat.le_self_pow (Nat.succ_ne_zero e) p
    refine ⟨?_,?_⟩
    · simp only [digits,List.length_cons,List.length_append,List.length_map,List.length_range,
        Nat.succ_mul]
      have := ht.size
      omega
    · intro j hj
      simp only [digits,List.mem_cons,List.mem_append,List.mem_map,List.mem_range] at hj
      rcases hj with rfl|rfl|⟨i,hi,rfl⟩|hj
      · exact h₂
      · exact h₂
      · rw [digits_eq]
        exact (add_digit_lt (solve_lt hp e _ _) hi).le
      · exact (ht.width _ hj).trans h₁

/-- Charge all e+1 possible order tests. -/
def height (p e : ℕ) (x : K) : ℕ :=
  let good := (Finset.range (e+1)).filter fun j => power x (p^j)=1
  if h : good.Nonempty then good.min' h else 0

theorem height_eq (p e : ℕ) (x : K) : height p e x = Report.height p e x := by
  simp only [height,power_eq,Report.height]

theorem height_le (p e : ℕ) (x : K) : height p e x ≤ e := by
  dsimp only [height]
  split
  next h => exact Nat.le_of_lt_succ (Finset.mem_range.mp
    (Finset.mem_filter.mp (Finset.min'_mem _ h)).1)
  next => exact Nat.zero_le _

/-- The membership test is charged even for a trivial projected base. -/
def prime (p e : ℕ) (x y : K) : Report × List ℕ :=
  let k := height p e x
  let h := p^k :: (List.range (e+1)).map (p^·)
  if power y (p^k) = 1 then
    let z := digits p k x y
    (⟨p^k,some z.1⟩,h ++ z.2)
  else (⟨p^k,none⟩,h)

theorem prime_eq (p e : ℕ) (x y : K) : (prime p e x y).1 = Report.prime p e x y := by
  simp only [prime,Report.prime,power_eq,height_eq]
  split <;> simp only [digits_eq]

theorem prime_bound (hp : p.Prime) (he : 0 < e) (x y : K) :
    Bound (prime p e x y).2 (e*(5+p)) (p^e) := by
  let k := height p e x
  have hk : k ≤ e := height_le p e x
  have h₁ := Nat.pow_le_pow_right hp.pos hk
  have hw : ∀ j ∈ p^k :: (List.range (e+1)).map (p^·), j ≤ p^e := by
    intro j hj
    simp only [List.mem_cons,List.mem_map,List.mem_range] at hj
    rcases hj with rfl|⟨i,hi,rfl⟩
    · exact h₁
    · exact Nat.pow_le_pow_right hp.pos (by omega)
  have ht := digits_bound hp k x y
  have hs := ht.size.trans (Nat.mul_le_mul_right _ hk)
  have heq : e*(5+p) = e*(2+p)+3*e := by ring
  dsimp only [prime]
  split
  · refine ⟨?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_map,List.length_range]
      change e+1+1+(digits p k x y).2.length ≤ _
      omega
    · intro j hj
      rcases List.mem_append.mp hj with hj|hj
      · exact hw j hj
      · exact (ht.width _ hj).trans h₁
  · refine ⟨?_,hw⟩
    simp only [List.length_cons,List.length_map,List.length_range]
    omega

/-- The four component projections are included in the charge. -/
def ph : (m : ℕ) → Factors m → K → K → Report × List ℕ
  | _, .nil, _, _ => (⟨1,some 0⟩,[])
  | _, .cons (p:=p) (e:=e) (n:=t) _ _ _ f, x, y =>
    let r := prime p e (power x t) (power y t)
    let z := ph t f (power x (p^e)) (power y (p^e))
    (Report.merge r.1 z.1, t :: t :: p^e :: p^e :: (r.2 ++ z.2))

theorem ph_eq (f : Factors m) (x y : K) : (ph m f x y).1 = Report.ph m f x y := by
  induction f generalizing x y with
  | nil => rfl
  | cons _ _ _ _ ih => simp only [ph,prime_eq,power_eq,ih,Report.ph]

theorem ph_bound (f : Factors m) (hb : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ b) (x y : K) :
    Bound (ph m f x y).2 (f.digits*(9+b)) m := by
  induction f generalizing x y with
  | nil => simp [ph,Bound.mk]
  | @cons p e t hp he _ f ih =>
    have hpe := hb p hp ((dvd_pow_self _ he.ne').trans (dvd_mul_right _ _))
    have h₁ := Nat.le_mul_of_pos_right (p^e) f.pos
    have h₂ := Nat.le_mul_of_pos_left t (Nat.pow_pos hp.pos (n:=e))
    have hpr := prime_bound hp he (power x t) (power y t)
    have hrec := ih (fun j hj hd => hb j hj (hd.trans (dvd_mul_left _ _)))
      (power x (p^e)) (power y (p^e))
    refine ⟨?_,?_⟩
    · have h₃ := hpr.size.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hpe 5))
      have h₄ := hrec.size
      have h₅ : e*(9+b) = e*(5+b)+4*e := by ring
      simp only [ph,List.length_cons,List.length_append,Factors.digits,Nat.add_mul]
      omega
    · intro j hj
      simp only [ph,List.mem_cons,List.mem_append] at hj
      rcases hj with rfl|rfl|rfl|rfl|hr|hr
      · exact h₂
      · exact h₂
      · exact h₁
      · exact h₁
      · exact (hpr.width j hr).trans h₁
      · exact (hrec.width j hr).trans h₂

open BinaryHermite.Square (remaining smooth)

theorem smooth_bound (P : Square n a q d) (x y : K) :
    Bound (ph _ P.factors x y).2 (n*(9+2*q)) (2^n-1) := by
  have h₁ : smooth n q ≤ 2^n-1 := Nat.div_le_self _ _
  have h₂ := P.factors.digits_lt (h₁.trans_lt (BinaryHecke.Parameters.Good.M_lt n))
  have hb := ph_bound P.factors (fun _ hp => P.small_prime hp) x y
  exact ⟨hb.size.trans (Nat.mul_le_mul_right _ h₂.le),fun j hj => (hb.width j hj).trans h₁⟩

theorem smooth_cost (P : Square n a q d) (x y : K) :
    products (ph _ P.factors x y).2 ≤ n*(9+2*q)*(2*n) :=
  (smooth_bound P x y).products_le (BinaryHecke.Parameters.Good.M_lt n)

/-- Every binary power in the smooth branch uses at most n bits in
the exponent. This estimate applies to arbitrary input elements. -/
theorem smooth_spec [Fintype K] (P : Square n a q d) (hL : remaining n q=1)
    (hK : Fintype.card K=2^n) (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    Report.Valid x y (ph _ P.factors x y).1 ∧
      products (ph _ P.factors x y).2 ≤ n*(9+2*q)*(2*n) := by
  refine ⟨?_,smooth_cost P x y⟩
  rw [ph_eq]
  exact P.smoothReport_correct hL hK x y hx hy

open BinaryLog.Eliminate
open BinaryHermite.Scalars (indices indices_cover indices_length)

/-- Store a single list of powered samples per target. -/
def samples (Ω : Finset K) (is : List Ω) (t : Ω → ℕ) (x : K) : K → K :=
  let z := save is (fun i => power x (t i))
  fun v => if h : v ∈ Ω then z.read ⟨v,h⟩ else 0

theorem samples_eq (Ω : Finset K) (is : List Ω) (hc : ∀ i, i ∈ is) (t : Ω → ℕ) (x : K) :
    samples Ω is t x = Normalize.input Ω t x := by
  funext v
  simp only [samples,read_save hc,power_eq,Normalize.input]

/-- The list charges all exponentiations outside the decoder in the
two-point solution, after the common table has been accepted. -/
def pair (P : Square n a q d) (Ω : Finset K) (zs : List K)
    (recover : (K → K) → ℕ) (t : Ω → ℕ) (x y : K) : Report × List ℕ :=
  let S := smooth n q
  let L := remaining n q
  let is := indices Ω zs
  let small := ph _ P.factors (power x L) (power y L)
  let read := fun z => recover (samples Ω is t (power z S)) / ((q^d-1)/L)
  let big := Report.fromLogs L (read x) (read y)
  (Report.merge small.1 big,L :: L :: S :: S :: (is.map t ++ is.map t ++ small.2))

theorem pair_eq (P : Square n a q d) (Ω : Finset K) (zs : List K)
    (hc : ∀ z ∈ Ω, z ∈ zs) (recover : (K → K) → ℕ) (t : Ω → ℕ) (x y : K) :
    (pair P Ω zs recover t x y).1 = P.pairReport Ω recover t x y := by
  simp only [pair,samples_eq Ω _ (indices_cover hc),ph_eq,power_eq,
    Square.pairReport,Square.retainedLog,Normalize.relativeLog]

theorem pair_bound (P : Square n a q d) (Ω : Finset K) (zs : List K)
    (hz : zs.length ≤ q) (recover : (K → K) → ℕ) (t : Ω → ℕ)
    (ht : ∀ i, t i < remaining n q) (x y : K) :
    Bound (pair P Ω zs recover t x y).2 (4+2*q+n*(9+2*q)) (2^n-1) := by
  have hL := Nat.le_of_dvd P.M_pos (Square.remaining_dvd n q)
  have hS : smooth n q ≤ 2^n-1 := Nat.div_le_self _ _
  have hh := smooth_bound P (power x (remaining n q)) (power y (remaining n q))
  refine ⟨?_,?_⟩
  · have h₁ := (indices_length Ω zs).trans hz
    have h₂ := hh.size
    simp only [pair,List.length_cons,List.length_append,List.length_map]
    omega
  · intro j hj
    simp only [pair,List.mem_cons,List.mem_append,List.mem_map] at hj
    rcases hj with rfl|rfl|rfl|rfl|((⟨i,_,rfl⟩|⟨i,_,rfl⟩)|hj)
    · exact hL
    · exact hL
    · exact hS
    · exact hS
    · exact (ht i).le.trans hL
    · exact (ht i).le.trans hL
    · exact hh.width j hj

/-- Explicit polynomial budget on the standard parameter family. -/
theorem quartic (hn : 4 ≤ n) (hq : q ≤ 2^14*n^2) :
    (4+2*q+n*(9+2*q))*(2*n) ≤ 2^18*n^4 := by
  have h₁ : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
  have h₂ : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ (2^17*n^3)*(2*n) := by
      apply Nat.mul_le_mul_right
      have ha : 4+2*q ≤ 2^16*n^3 := by omega
      have hb : n*(9+2*q) ≤ 2^16*n^3 := by
        rw [show 2^16*n^3=n*(2^16*n^2) by ring]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    _ = _ := by ring

theorem pair_cost (P : Square n a q d) (Ω : Finset K) (zs : List K)
    (hz : zs.length ≤ q) (recover : (K → K) → ℕ) (t : Ω → ℕ)
    (ht : ∀ i, t i < remaining n q) (x y : K) :
    products (pair P Ω zs recover t x y).2 ≤ (4+2*q+n*(9+2*q))*(2*n) :=
  (pair_bound P Ω zs hz recover t ht x y).products_le (BinaryHecke.Parameters.Good.M_lt n)

variable {E : Type*}

/-- For the checked relative table the bound on the input exponents
is automatic, independently of the choice of point representatives. -/
theorem pair_standard (hn : 4 ≤ n) (P : Square n a q d) (hq : q ≤ 2^14*n^2)
    (Ω : Finset K) (zs : List K) (hc : ∀ z ∈ Ω, z ∈ zs) (hz : zs.length ≤ q)
    (recover : (K → K) → ℕ) (sample : K → E) (log : E → ZMod (remaining n q)) (x y : K) :
    let t := Normalize.large Ω sample log
    let r := pair P Ω zs recover t x y
    r.1 = P.pairReport Ω recover t x y ∧ products r.2 ≤ 2^18*n^4 := by
  let _ : NeZero (remaining n q) := ⟨P.remaining_pos.ne'⟩
  exact ⟨pair_eq P Ω zs hc recover _ x y,(pair_cost P Ω zs hz recover _
    (fun i => ZMod.val_lt (log (sample i.val))) x y).trans (quartic hn hq)⟩

/-- The same uniform quartic budget includes the L=1 branch. -/
theorem smooth_standard (hn : 4 ≤ n) (P : Square n a q d) (hq : q ≤ 2^14*n^2) (x y : K) :
    (ph _ P.factors x y).1 = P.smoothReport x y ∧
      products (ph _ P.factors x y).2 ≤ 2^18*n^4 :=
  ⟨ph_eq _ x y,(smooth_cost P x y).trans
    ((Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (quartic hn hq))⟩

end BinaryTwo.ReportCost
