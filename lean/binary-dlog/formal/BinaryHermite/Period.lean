import BinaryHermite.Smooth

/-!
# Discrete logarithms with an exact period and negative certificate

Each component carries the order of the base even if the target
does not belong to its subgroup. Coprime projection combines the
periods by multiplication and combines successful answers by CRT.
The direct prime-power routine tests only the two input elements.
-/

namespace BinaryHermite

open BinaryLog Finset

/-- The period is returned on both successful and negative branches. -/
structure Report where
  period : ℕ
  answer : Option ℕ

namespace Report

variable {K G : Type*} [Field K] [Field G] {x y : K} {u v m p e : ℕ}

structure Valid (x y : K) (r : Report) : Prop where
  order : r.period = orderOf x
  correct : Correct x y r.answer
  negative : r.answer = none → x^r.period = 1 ∧ y^r.period ≠ 1

/-- Verifying just the two displayed powers excludes every exponent. -/
theorem certificate (hx : x^m=1) (hy : y^m≠1) : ¬ ∃ j : ℕ, x^j=y := by
  rintro ⟨j,rfl⟩
  exact hy (by rw [pow_right_comm,hx,one_pow])

theorem of_correct {r : Report} (hp : 0 < r.period)
    (ho : r.period = orderOf x) (hc : Correct x y r.answer) : Valid x y r := by
  refine ⟨ho,hc,?_⟩
  intro h
  rw [h] at hc
  have hroot : IsPrimitiveRoot x r.period := IsPrimitiveRoot.iff_orderOf.mpr ho.symm
  let _ : NeZero r.period := ⟨hp.ne'⟩
  refine ⟨hroot.pow_eq_one,fun hy => ?_⟩
  obtain ⟨j,_,hj⟩ := hroot.eq_pow_of_pow_eq_one hy
  exact hc ⟨j,hj⟩

theorem Valid.of_map {r : Report} (f : G →+* K) {g h : G}
    (hv : Valid (f g) (f h) r) : Valid g h r := by
  refine ⟨hv.order.trans (orderOf_injective f.toMonoidHom f.injective g),
    (correct_map f g h _).mp hv.correct,?_⟩
  intro ha
  obtain ⟨hx,hy⟩ := hv.negative ha
  constructor
  · exact f.injective (by rw [map_pow,hx,map_one])
  · intro he
    exact hy (by rw [← map_pow,he,map_one])

private theorem least {k : ℕ} (hk : x^k=y) (hle : k < orderOf x) :
    Correct x y (some k) := by
  refine ⟨hk,fun j hj => ?_⟩
  have hfin : IsOfFinOrder x := orderOf_pos_iff.mp (by omega)
  have he := hfin.pow_eq_pow_iff_modEq.mp (hk.trans hj.symm)
  rw [Nat.ModEq,Nat.mod_eq_of_lt hle] at he
  exact he.trans_le (Nat.mod_le _ _)

private theorem projections_eq (hc : u.Coprime v) (hy : y ≠ 0)
    (hu : x^u=y^u) (hv : x^v=y^v) : x=y := by
  have h₁ : orderOf (x/y) ∣ u :=
    orderOf_dvd_of_pow_eq_one (by rw [div_pow,hu,div_self (pow_ne_zero u hy)])
  have h₂ : orderOf (x/y) ∣ v :=
    orderOf_dvd_of_pow_eq_one (by rw [div_pow,hv,div_self (pow_ne_zero v hy)])
  have ho := Nat.dvd_gcd h₁ h₂
  rw [hc.gcd_eq_one] at ho
  exact (div_eq_iff hy).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ho)) |>.trans (one_mul y)

/-- The coprimality branch is guaranteed on the intended projections.
Orders are multiplied even when either answer is negative. -/
def merge (r t : Report) : Report :=
  ⟨r.period*t.period,
    if hc : r.period.Coprime t.period then
      match r.answer,t.answer with
      | some a,some b => some (Nat.chineseRemainder hc a b).val
      | _,_ => none
    else none⟩

theorem merge_correct (hc : u.Coprime v) (hp : 0 < u*v)
    (hx : x^(u*v)=1) (hy : y^(u*v)=1) {r t : Report}
    (hr : Valid (x^v) (y^v) r) (ht : Valid (x^u) (y^u) t) :
    Valid x y (merge r t) := by
  have hd₁ : r.period ∣ u := by
    rw [hr.order]
    exact orderOf_dvd_of_pow_eq_one (by rw [← pow_mul,mul_comm,hx])
  have hd₂ : t.period ∣ v := by
    rw [ht.order]
    exact orderOf_dvd_of_pow_eq_one (by rw [← pow_mul,hx])
  have hcop := Nat.Coprime.of_dvd_right hd₂ (Nat.Coprime.of_dvd_left hd₁ hc)
  have ho : r.period*t.period = orderOf x := by
    rw [hr.order,ht.order,Smooth.split_order hc hx]
  have hp₁ := Nat.pos_of_dvd_of_pos hd₁ (Nat.pos_of_mul_pos_right hp)
  have hp₂ := Nat.pos_of_dvd_of_pos hd₂ (Nat.pos_of_mul_pos_left hp)
  refine of_correct (Nat.mul_pos hp₁ hp₂) ho ?_
  have hrc := hr.correct
  have htc := ht.correct
  have project (j : ℕ) (he : x^j=y) (w : ℕ) : (x^w)^j=y^w :=
    by rw [pow_right_comm,he]
  simp only [merge,dif_pos hcop]
  cases ha : r.answer with
  | none =>
    rw [ha] at hrc
    exact fun ⟨j,hj⟩ => hrc ⟨j,project j hj v⟩
  | some a =>
    rw [ha] at hrc
    cases hb : t.answer with
    | none =>
      rw [hb] at htc
      exact fun ⟨j,hj⟩ => htc ⟨j,project j hj u⟩
    | some b =>
      rw [hb] at htc
      have hcrt := (Nat.chineseRemainder hcop a b).property
      refine least (projections_eq hc (PrimePower.period_nonzero hp hy) ?_ ?_) ?_
      · rw [pow_right_comm]
        exact (pow_eq_pow_of_modEq hcrt.2 (ht.order.symm ▸ pow_orderOf_eq_one (x^u))).trans htc.1
      · rw [pow_right_comm]
        exact (pow_eq_pow_of_modEq hcrt.1 (hr.order.symm ▸ pow_orderOf_eq_one (x^v))).trans hrc.1
      · exact (Nat.chineseRemainder_lt_mul hcop a b hp₁.ne' hp₂.ne').trans_eq ho

/-- Linear congruence for two exponents with respect to the same base. -/
def fromLogs (m a b : ℕ) : Report :=
  ⟨m / m.gcd a,solveLinear m a b⟩

theorem fromLogs_correct {γ : K} {a b : ℕ} (hm : 0 < m)
    (hγ : orderOf γ=m) (hx : γ^a=x) (hy : γ^b=y) :
    Valid x y (fromLogs m a b) := by
  have hf : IsOfFinOrder γ := orderOf_pos_iff.mp (hγ.symm ▸ hm)
  have ho : (fromLogs m a b).period = orderOf x := by
    rw [← hx,hf.orderOf_pow,hγ]
    rfl
  have hp : 0 < (fromLogs m a b).period :=
    Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hm)
  exact of_correct hp ho (solve_from_two_logs hm hγ hx hy)

variable [DecidableEq K]

/-- The exponent of p in the order of x, searched in [0,e]. -/
def height (p e : ℕ) (x : K) : ℕ :=
  let good := (range (e+1)).filter fun j => x^(p^j)=1
  if h : good.Nonempty then good.min' h else 0

theorem height_order (hp : p.Prime) (hx : x^(p^e)=1) :
    p^(height p e x) = orderOf x := by
  rw [← Smooth.orderPower_correct hp hx]
  dsimp only [height,Smooth.orderPower]
  split <;> simp

/-- Solve the projected prime-power problem for the actual base. -/
def prime (p e : ℕ) (x y : K) : Report :=
  let k := height p e x
  ⟨p^k,if y^(p^k)=1 then some (PrimePower.solve p k x y) else none⟩

theorem prime_correct (hp : p.Prime) (hx : x^(p^e)=1) (y : K) :
    Valid x y (prime p e x y) := by
  have ho := height_order hp hx
  refine of_correct (Nat.pow_pos hp.pos) ho ?_
  dsimp only [prime]
  split
  next hy =>
    obtain ⟨he,hl⟩ := PrimePower.solve_correct hp ho.symm hy
    exact least he (hl.trans_eq ho)
  next hy =>
    rintro ⟨j,rfl⟩
    exact hy (by rw [ho,pow_right_comm,pow_orderOf_eq_one,one_pow])

/-- Recurse only through the supplied prime-power list. -/
def ph : (m : ℕ) → PrimePower.Factors m → K → K → Report
  | _, .nil, _, _ => ⟨1,some 0⟩
  | _, .cons (p:=p) (e:=e) (n:=n) _ _ _ tail, x, y =>
    merge (prime p e (x^n) (y^n)) (ph n tail (x^(p^e)) (y^(p^e)))

theorem ph_correct (f : PrimePower.Factors m) (hx : x^m=1) (hy : y^m=1) :
    Valid x y (ph m f x y) := by
  induction f generalizing x y with
  | nil =>
    rw [pow_one] at hx hy
    subst x y
    exact of_correct (by exact Nat.one_pos) orderOf_one.symm
      ⟨pow_zero _,fun _ _ => Nat.zero_le _⟩
  | @cons p e n hp he hc t ih =>
    rw [ph]
    exact merge_correct hc (Nat.mul_pos (Nat.pow_pos hp.pos) t.pos) hx hy
      (prime_correct hp (by rw [← pow_mul,mul_comm,hx]) _)
      (ih (by rw [← pow_mul,hx]) (by rw [← pow_mul,hy]))

/-- The same seven powers as in the small-degree search suffice to
identify the period. The only possible missing positive period is 7. -/
def tinyPeriod (x : K) : ℕ :=
  let good := (range 7).filter fun j => 0 < j ∧ x^j=1
  if h : good.Nonempty then good.min' h else 7

theorem tinyPeriod_correct (ho : 0 < orderOf x) (hu : orderOf x ≤ 7) :
    tinyPeriod x = orderOf x := by
  let good := (range 7).filter fun j => 0 < j ∧ x^j=1
  have ht (h : orderOf x < 7) : orderOf x ∈ good :=
    mem_filter.mpr ⟨mem_range.mpr h,ho,pow_orderOf_eq_one _⟩
  dsimp only [tinyPeriod]
  split
  next h =>
    obtain ⟨hm,hp,he⟩ := mem_filter.mp (min'_mem _ h)
    have hle := Nat.le_of_dvd hp (orderOf_dvd_of_pow_eq_one he)
    exact Nat.le_antisymm (min'_le _ _ (ht (hle.trans_lt (mem_range.mp hm)))) hle
  next h => exact (hu.eq_or_lt.resolve_right (fun h' => h ⟨_,ht h'⟩)).symm

def tinyReport (x y : K) : Report := ⟨tinyPeriod x,tiny x y⟩

theorem tinyReport_correct [Fintype K] {n : ℕ} (hn : n < 4) (hK : Fintype.card K=2^n)
    (x y : K) (hx : x ≠ 0) : Valid x y (tinyReport x y) := by
  have hp : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hd := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _ hx)
  have hu : Fintype.card K - 1 ≤ 7 := by
    rw [hK]
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : n ≤ 3)
    omega
  have ho := Nat.pos_of_dvd_of_pos hd hp
  have he := tinyPeriod_correct ho ((Nat.le_of_dvd hp hd).trans hu)
  exact of_correct (show 0 < tinyPeriod x from he.symm ▸ ho) he (tiny_correct hn hK x y hx)

end Report

namespace Square

variable {K : Type*} [Field K] [DecidableEq K] {n a q d : ℕ}

/-- The entire smooth branch avoids curve construction and table lookup. -/
def smoothReport (s : Square n a q d) (x y : K) : Report :=
  Report.ph _ s.factors x y

theorem smoothReport_correct [Fintype K] (s : Square n a q d) (hL : remaining n q=1)
    (hK : Fintype.card K=2^n) (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    Report.Valid x y (s.smoothReport x y) := by
  have he := s.smooth_mul
  rw [hL,mul_one,← hK] at he
  exact Report.ph_correct s.factors
    (by rw [he]; exact FiniteField.pow_card_sub_one_eq_one _ hx)
    (by rw [he]; exact FiniteField.pow_card_sub_one_eq_one _ hy)

end Square
end BinaryHermite
