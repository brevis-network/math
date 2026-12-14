import BinaryCircle.SmallModels
import BinaryCircle.ReportCheck

/-!
# Reading a binary polynomial and two raw coordinate vectors

The format uses coefficients in ascending degree, n+1 bits for the
monic modulus and exactly n bits for each field element. The modulus
is checked for irreducibility before the field operations are used.
Invalid encodings and zero inputs are rejected. On a valid input, the
computation in vectors agrees with the specified polynomial quotient.
-/

namespace BinaryCircle.BinaryInput

open BinaryTwo.Synthetic (poly)
open BinaryTwo.Dense (top top_spec)
open BinaryHermite (Report)

abbrev Bits := List (ZMod 2)
abbrev Modulus (n : ℕ) := Rabin.Modulus (ZMod 2) n

variable {n : ℕ} {cs xs ys : Bits}

/-- Check the list and attach the exact certificates needed for the
vector field implementation. -/
def parse (n : ℕ) (cs : Bits) : Option (Modulus n) :=
  if h : cs.length=n+1 ∧ top cs=(n,1) ∧ Rabin.check 1 cs=true then
    have htop := (top_spec cs).symm.trans h.2.1
    have hd := congrArg Prod.fst htop
    have hm := congrArg Prod.snd htop
    have hi := (Rabin.check_iff (m:=1) (by rw [Nat.card_zmod,pow_one]) cs).mp h.2.2
    some ⟨cs,hm,hi,hd,h.1⟩
  else none

theorem parse_iff (M : Modulus n) : parse n cs = some M ↔ cs=M.cs := by
  constructor
  · unfold parse
    split
    · intro h
      exact congrArg Rabin.Modulus.cs (Option.some.inj h)
    · simp
  · rintro rfl
    have he : top M.cs = (n,1) := by
      rw [top_spec,M.degree]
      exact congrArg (Prod.mk n) M.monic
    have hi := (Rabin.check_iff (m:=1) (by rw [Nat.card_zmod,pow_one]) M.cs).mpr M.irreducible
    rw [parse,dif_pos ⟨M.length,he,hi⟩]

theorem parse_none :
    parse n cs=none ↔ ¬ (cs.length=n+1 ∧ (poly cs).Monic ∧
      (poly cs).natDegree=n ∧ Irreducible (poly cs)) := by
  constructor
  · intro h
    rintro ⟨hl,hm,hd,hi⟩
    have he := (parse_iff (cs:=cs) (n:=n) ⟨cs,hm,hi,hd,hl⟩).mpr rfl
    rw [he] at h
    contradiction
  · intro h
    cases he : parse n cs with
    | none => rfl
    | some M =>
      rw [(parse_iff M).mp he] at h
      exact (h ⟨M.length,M.monic,M.degree,M.irreducible⟩).elim

/-- The raw bits of an element, with any high zero coefficients kept. -/
def bits {M : Modulus n} (x : M.Extension) : Bits := List.ofFn x.coeffs

def read (M : Modulus n) (xs : Bits) : Option M.Extension :=
  if xs.length=n then
    let x := VectorField.ofList M.cs n xs
    if x=0 then none else some x
  else none

theorem bits_ofList (M : Modulus n) (hw : xs.length=n) :
    bits (M:=M) (VectorField.ofList M.cs n xs) = xs := by
  apply List.ext_getElem?
  intro i
  rw [bits,List.getElem?_ofFn]
  split
  next h =>
    simp only [VectorField.ofList,VectorField.coeffs_ofFn,List.getElem?_toArray,
      List.getElem?_eq_getElem (show i<xs.length by omega),Option.getD_some]
  next => exact (List.getElem?_eq_none (by omega)).symm

theorem ofList_bits (M : Modulus n) (x : M.Extension) :
    VectorField.ofList M.cs n (bits (M:=M) x) = x := by
  apply VectorField.E.ext
  intro i
  simp only [VectorField.ofList,VectorField.coeffs_ofFn,List.getElem?_toArray,
    bits,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

theorem read_iff (M : Modulus n) (x : M.Extension) :
    read M xs=some x ↔ xs = bits (M:=M) x ∧ x ≠ 0 := by
  constructor
  · intro h
    unfold read at h
    split at h
    next hw =>
      dsimp only at h
      split at h
      next => contradiction
      next hn =>
        rw [← Option.some.inj h]
        exact ⟨(bits_ofList M hw).symm,hn⟩
    next => contradiction
  · rintro ⟨rfl,hx⟩
    rw [read,if_pos (show (bits (M:=M) x).length=n from List.length_ofFn)]
    simp only [ofList_bits,if_neg hx]

/-- This is the only input to the arithmetic stage. -/
abbrev Handler (n : ℕ) := (M : Modulus n) → M.Extension → M.Extension → Option Report

/-- Outer rejection preserves the distinction from a certified negative
answer. The caller may use any arithmetic stage with the stated type. -/
def run (n : ℕ) (cs xs ys : Bits) (solve : Handler n) : Option Report :=
  (parse n cs).bind fun M => (read M xs).bind fun x => (read M ys).bind fun y =>
    solve M x y

theorem run_iff (solve : Handler n) (r : Report) :
    run n cs xs ys solve = some r ↔
      ∃ (M : Modulus n) (x y : M.Extension), cs = M.cs ∧
        xs = bits (M:=M) x ∧ x ≠ 0 ∧ ys = bits (M:=M) y ∧ y ≠ 0 ∧ solve M x y=some r := by
  simp only [run,Option.bind_eq_some_iff,parse_iff,read_iff]
  constructor
  · rintro ⟨M,hM,x,⟨h₁,h₂⟩,y,⟨h₃,h₄⟩,h⟩
    exact ⟨M,x,y,hM,h₁,h₂,h₃,h₄,h⟩
  · rintro ⟨M,x,y,hM,h₁,h₂,h₃,h₄,h⟩
    exact ⟨M,hM,x,⟨h₁,h₂⟩,y,⟨h₃,h₄⟩,h⟩

theorem run_bits (solve : Handler n) (M : Modulus n) (x y : M.Extension) (hx : x ≠ 0) (hy : y ≠ 0) :
    run n M.cs (bits (M:=M) x) (bits (M:=M) y) solve = solve M x y := by
  rw [run,(parse_iff M).mpr rfl]
  simp only [Option.bind_some,(read_iff M x).mpr ⟨rfl,hx⟩,(read_iff M y).mpr ⟨rfl,hy⟩]


/-- The quotient value of a coefficient list, used only for the mathematical statement. -/
noncomputable def residue (M : Modulus n) (xs : Bits) : AdjoinRoot (poly M.cs) :=
  AdjoinRoot.mk (poly M.cs) (poly xs)

theorem quotient_valid (M : Modulus n) (x y : M.Extension) (r : Report)
    (h : Report.Valid x y r) :
    Report.Valid (residue M (bits (M:=M) x)) (residue M (bits (M:=M) y)) r := by
  let e := VectorField.equivalence M.cs n
  change Report.Valid (e x) (e y) r
  apply Report.Valid.of_map e.symm.toRingEquiv.toRingHom
  change Report.Valid (e.symm (e x)) (e.symm (e y)) r
  simpa only [AlgEquiv.symm_apply_apply] using h

/-- Independent of how the arithmetic handler was constructed, validity
in the vector field transfers to the public quotient representation. -/
theorem sound (solve : Handler n)
    (hs : ∀ (M : Modulus n) (x y : M.Extension), x ≠ 0 → y ≠ 0 →
      ∀ r, solve M x y=some r → Report.Valid x y r)
    (r : Report) (hr : run n cs xs ys solve=some r) :
    ∃ M : Modulus n, cs=M.cs ∧ Report.Valid (residue M xs) (residue M ys) r := by
  obtain ⟨M,x,y,hM,rfl,hx,rfl,hy,he⟩ := (run_iff _ _).mp hr
  exact ⟨M,hM,quotient_valid M x y r (hs M x y hx hy r he)⟩

theorem card (M : Modulus n) : Nat.card M.Extension = 2^n := by
  rw [Nat.card_eq_fintype_card,M.card,ZMod.card]

/-- Exact external input conditions. The element vectors are little
endian and must contain at least one set bit each. -/
structure WellFormed (n : ℕ) (cs xs ys : Bits) : Prop where
  length : cs.length = n+1
  monic : (poly cs).Monic
  degree : (poly cs).natDegree = n
  irreducible : Irreducible (poly cs)
  xlength : xs.length = n
  xnonzero : 1 ∈ xs
  ylength : ys.length = n
  ynonzero : 1 ∈ ys

theorem one_mem_iff (M : Modulus n) (x : M.Extension) :
    (1:ZMod 2) ∈ bits (M:=M) x ↔ x ≠ 0 := by
  rw [bits,List.mem_ofFn]
  constructor
  · rintro ⟨i,hi⟩ rfl
    change (VectorField.ofFn M.cs (fun _ : Fin n => (0:ZMod 2))).coeffs i = 1 at hi
    rw [VectorField.coeffs_ofFn] at hi
    exact zero_ne_one hi
  · intro h
    by_contra hu
    apply h
    apply VectorField.E.ext
    intro i
    change x.coeffs i = (VectorField.ofFn M.cs (fun _ : Fin n => (0:ZMod 2))).coeffs i
    rw [VectorField.coeffs_ofFn]
    rcases (show ∀ u : ZMod 2, u=0 ∨ u=1 by decide) (x.coeffs i) with he|he
    · exact he
    · exact (hu ⟨i,he⟩).elim

theorem wellFormed_iff : WellFormed n cs xs ys ↔
    ∃ (M : Modulus n) (x y : M.Extension), cs = M.cs ∧
      xs = bits (M:=M) x ∧ x ≠ 0 ∧ ys = bits (M:=M) y ∧ y ≠ 0 := by
  constructor
  · intro h
    let M : Modulus n := ⟨cs,h.monic,h.irreducible,h.degree,h.length⟩
    let x := VectorField.ofList M.cs n xs
    let y := VectorField.ofList M.cs n ys
    have hx : bits (M:=M) x = xs := bits_ofList M h.xlength
    have hy : bits (M:=M) y = ys := bits_ofList M h.ylength
    exact ⟨M,x,y,rfl,hx.symm,(one_mem_iff M x).mp (hx.symm ▸ h.xnonzero),
      hy.symm,(one_mem_iff M y).mp (hy.symm ▸ h.ynonzero)⟩
  · rintro ⟨M,x,y,rfl,rfl,hx,rfl,hy⟩
    exact ⟨M.length,M.monic,M.degree,M.irreducible,List.length_ofFn,(one_mem_iff M x).mpr hx,
      List.length_ofFn,(one_mem_iff M y).mpr hy⟩

theorem reject (h : ¬WellFormed n cs xs ys) (solve : Handler n) :
    run n cs xs ys solve = none := by
  cases he : run n cs xs ys solve with
  | none => rfl
  | some r =>
    obtain ⟨M,x,y,hM,ex,hx,ey,hy,_⟩ := (run_iff _ _).mp he
    exact (h (wellFormed_iff.mpr ⟨M,x,y,hM,ex,hx,ey,hy⟩)).elim

/-- A public check using only the supplied bits and a single report. -/
def check (n : ℕ) (cs xs ys : Bits) (r : Report) : Bool :=
  (run n cs xs ys fun _ x y => if ReportCheck.check n x y r then some r else none).isSome

theorem check_bits (M : Modulus n) (x y : M.Extension) (hx : x ≠ 0) (hy : y ≠ 0) (r : Report) :
    check n M.cs (bits (M:=M) x) (bits (M:=M) y) r = ReportCheck.check n x y r := by
  rw [check,run_bits _ M x y hx hy]
  split <;> simp_all

theorem check_result (solve : Handler n)
    (hs : ∀ (M : Modulus n) (x y : M.Extension), x ≠ 0 → y ≠ 0 →
      ∀ r, solve M x y=some r → Report.Valid x y r)
    (r : Report) (hr : run n cs xs ys solve=some r) :
    WellFormed n cs xs ys ∧ check n cs xs ys r=true := by
  obtain ⟨M,x,y,rfl,rfl,hx,rfl,hy,he⟩ := (run_iff _ _).mp hr
  refine ⟨wellFormed_iff.mpr ⟨M,x,y,rfl,rfl,hx,rfl,hy⟩,?_⟩
  rw [check_bits M x y hx hy,ReportCheck.check_iff]
  exact ReportCheck.statement_of_valid (Nat.card_eq_fintype_card.symm.trans (card M)) hx
    (hs M x y hx hy r he)

/-- Even without a solver or a minimal-order claim, two powers suffice
to verify that the input target is outside the base subgroup. -/
theorem check_negative (r : Report) (hc : check n cs xs ys r=true) (ha : r.answer=none) :
    ∃ M : Modulus n, cs=M.cs ∧ (residue M xs)^r.period=1 ∧
      (residue M ys)^r.period≠1 ∧ ¬∃ j : ℕ, (residue M xs)^j=residue M ys := by
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨M,x,y,hM,rfl,hx,rfl,hy,ht⟩ := (run_iff _ _).mp hu
  have hv : ReportCheck.check n x y r=true := by split at ht <;> simp_all
  have hs := ReportCheck.check_iff.mp hv
  have hh := hs.2.2.2
  rw [ha] at hh
  let e := VectorField.equivalence M.cs n
  have h₁ : (e x)^r.period=1 := by rw [← map_pow,hs.2.2.1,map_one]
  have h₂ : (e y)^r.period≠1 := by rw [← map_pow,← map_one e]; exact fun he => hh (e.injective he)
  exact ⟨M,hM,h₁,h₂,Report.certificate h₁ h₂⟩

theorem complete (h : WellFormed n cs xs ys) (solve : Handler n)
    (hc : ∀ (M : Modulus n) (x y : M.Extension), x ≠ 0 → y ≠ 0 →
      ∃ r, solve M x y=some r ∧ Report.Valid x y r) :
    ∃ r, run n cs xs ys solve=some r ∧ check n cs xs ys r=true ∧
      ∃ M : Modulus n, cs=M.cs ∧ Report.Valid (residue M xs) (residue M ys) r := by
  obtain ⟨M,x,y,rfl,rfl,hx,rfl,hy⟩ := wellFormed_iff.mp h
  obtain ⟨r,hr,hv⟩ := hc M x y hx hy
  refine ⟨r,(run_bits solve M x y hx hy).trans hr,?_,M,rfl,quotient_valid M x y r hv⟩
  rw [check_bits M x y hx hy,ReportCheck.check_iff]
  exact ReportCheck.statement_of_valid (Nat.card_eq_fintype_card.symm.trans (card M)) hx hv

end BinaryCircle.BinaryInput
