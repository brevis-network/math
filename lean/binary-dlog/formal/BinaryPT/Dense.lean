import BinaryPT.Field
import BinaryPT.ListMap
import BinaryPT.Range
import BinaryCircle.DenseCost

/-!
# Uniform arithmetic on ascending coefficient lists

Addition queries the two lists with zero as the default coefficient.
Convolution and leading-term search run on suffixes. Division and Euclid
keep their states fixed after the first successful stopping test.
-/

namespace BinaryPT.PField

open BinaryTwo BinaryTwo.Synthetic BinaryCircle

section Lists

variable {k : Type} [Field k]

private theorem tabulate_add (a b : List k) :
    (List.range (max a.length b.length)).map (fun j => a.getD j 0 + b.getD j 0) =
      Dense.add a b := by
  apply List.ext_getElem (by rw [List.length_map, List.length_range, Dense.add_length])
  intro j _ hj
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, ← coeff_poly, ← coeff_poly, ← Polynomial.coeff_add,
    ← Dense.add_spec, coeff_poly, List.getElem?_eq_getElem hj, Option.getD_some]

private theorem fold_mul (a b : List k) :
    a.foldr (fun c l => Dense.add (Dense.scale c b) (0 :: l)) [] = Dense.mul a b := by
  induction a with
  | nil => rfl
  | cons c a ih => rw [List.foldr_cons, ih, Dense.mul]

variable [DecidableEq k]

private theorem fold_top (a : List k) :
    a.foldr (fun c (u : ℕ × k) => if u.2 = 0 then (0,c) else (u.1 + 1,u.2)) (0,0) =
      Dense.top a := by
  induction a with
  | nil => rfl
  | cons c a ih => rw [List.foldr_cons, ih, Dense.top]

end Lists

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {a b : ∀ i, List (K i)} {x : ∀ i, K i} {n : I → ℕ}

theorem denseAdd (hK : PField X K) (ha : P X a) (hb : P X b) :
    P X (fun i => Dense.add (a i) (b i)) := by
  refine ((ha.length.nmax hb.length).tabulate (ha.length_small.max hb.length_small)
    (g := fun i j => (a i).getD j 0 + (b i).getD j 0) ?_).congr fun i => tabulate_add _ _
  intro J Y σ h j _ hj
  have hF := hK.pull h
  exact hF.add ((ha.pull h).listGetD hj hF.zero) ((hb.pull h).listGetD hj hF.zero)

theorem denseScale (hK : PField X K) (hx : P X x) (ha : P X a) :
    P X (fun i => Dense.scale (x i) (a i)) := by
  unfold Dense.scale
  apply ha.map
  intro J Y σ h y _ hy
  exact (hK.pull h).mul (hx.pull h) hy

theorem denseMon (hK : PField X K) (hn : P X n) (hs : Small X n) (hx : P X x) :
    P X (fun i => Dense.mon (n i) (x i)) :=
  (hn.replicate hs hK.zero).append hx.singleton

theorem denseMul (hK : PField X K) (ha : P X a) (hb : P X b) :
    P X (fun i => Dense.mul (a i) (b i)) := by
  refine (ha.foldr (f := fun i c l => Dense.add (Dense.scale c (b i)) (0 :: l))
    (P.nil (A := K)) ?_ ?_).congr fun i => fold_mul _ _
  · intro J Y σ h c l hc hl
    have hF := hK.pull h
    exact hF.denseAdd (hF.denseScale hc (hb.pull h)) (hF.zero.cons hl)
  · obtain ⟨k, hk⟩ := hK.bounded.list (ha.length_small.add hb.length_small)
    refine ⟨k, fun i j _ => ?_⟩
    rw [fold_mul]
    refine hk i ⟨_, (Dense.mul_length _ _).trans ?_⟩
    rw [List.length_drop]
    exact Nat.add_le_add_right (Nat.sub_le _ _) _

variable [∀ i, DecidableEq (K i)]

theorem smallDenseTop (_hK : PField X K) (ha : P X a) :
    Small X (fun i => (Dense.top (a i)).1) :=
  ha.length_small.mono fun i => Nat.le_of_succ_le_succ (DenseCost.fuel (a i) le_rfl)

theorem denseTop (hK : PField X K) (ha : P X a) :
    P X (fun i => Dense.top (a i)) := by
  refine (ha.foldr (f := fun i c (u : ℕ × K i) =>
      if u.2 = 0 then (0,c) else (u.1 + 1,u.2))
    ((P.const X (0 : ℕ)).pair hK.zero) ?_ ?_).congr fun i => fold_top _
  · intro J Y σ h c u hc hu
    exact ((hK.pull h).isZero hu.snd).ite ((P.const Y (0 : ℕ)).pair hc)
      (hu.fst.succ.pair hu.snd)
  · obtain ⟨k, hk⟩ := (Bounded.fin ha.length.succ).prod hK.bounded
    refine ⟨k, fun i j _ => ?_⟩
    rw [fold_top]
    have hd := DenseCost.fuel ((a i).drop j)
      (show ((a i).drop j).length ≤ (a i).length by rw [List.length_drop]; exact Nat.sub_le _ _)
    exact hk i (⟨_, hd⟩, (Dense.top ((a i).drop j)).2)

theorem denseTrim (hK : PField X K) (ha : P X a) :
    P X (fun i => Dense.trim (a i)) :=
  ha.take (hK.denseTop ha).fst.succ

theorem denseStep (hK : PField X K) (ha : P X a) (hb : P X b) :
    P X (fun i => Dense.step (a i) (b i)) := by
  have hu := hK.denseTop ha
  have hv := hK.denseTop hb
  have hz := (hu.fst.nsub hv.fst).replicate
    ((hK.smallDenseTop ha).sub (fun i => (Dense.top (b i)).1)) hK.zero
  exact hK.denseAdd ha (hz.append
    (hK.denseScale (hK.neg (hK.div hu.snd hv.snd)) (hK.denseTrim hb)))

section Division

variable {k : Type} [Field k] [DecidableEq k]

private def divideOnce (a b : List k) : List k :=
  if (Dense.top a).2 = 0 ∨ (Dense.top b).2 = 0 ∨ (Dense.top a).1 < (Dense.top b).1
  then a else Dense.step a b

private theorem divideOnce_remAux (n : ℕ) (a b : List k) :
    divideOnce (Dense.remAux n a b) b = Dense.remAux (n + 1) a b := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Dense.remAux, Dense.remAux]
    split
    · rename_i h
      exact if_pos h
    · exact ih _

private theorem denseDivideOnce (hK : PField X K) (ha : P X a) (hb : P X b) :
    P X (fun i => divideOnce (a i) (b i)) := by
  have hu := hK.denseTop ha
  have hv := hK.denseTop hb
  have ht := (hK.isZero hu.snd).bor ((hK.isZero hv.snd).bor (hu.fst.nlt hv.fst))
  exact (ht.bite ha (hK.denseStep ha hb)).congr fun i => by simp [divideOnce]

/-- A pass with zero dividend or divisor leaves the state unchanged.
The bound also covers fuel larger than the initial degree. -/
theorem denseRemAux (hK : PField X K) (hn : P X n) (hs : Small X n)
    (ha : P X a) (hb : P X b) :
    P X (fun i => Dense.remAux (n i) (a i) (b i)) := by
  refine hn.loop hs (fun i j => Dense.remAux j (a i) (b i)) ?_ ha ?_
  · obtain ⟨d, hd⟩ := hK.bounded.list (ha.length_small.max hb.length_small)
    refine ⟨d, fun i j _ => ?_⟩
    have bound := DenseCost.division_loop_bound j (a i) (b i)
      (le_max_left _ _) (le_max_right _ _)
    exact hd i ⟨_, bound.1⟩
  · intro J Y σ h j _ _ hu
    exact ((hK.pull h).denseDivideOnce hu (hb.pull h)).congr fun _ => divideOnce_remAux _ _ _

theorem denseRem (hK : PField X K) (ha : P X a) (hb : P X b) :
    P X (fun i => Dense.rem (a i) (b i)) :=
  hK.denseTrim (hK.denseRemAux (hK.denseTop ha).fst.succ (hK.smallDenseTop ha).succ ha hb)

end Division

section Euclid

variable {k : Type} [Field k] [DecidableEq k]

private def euclid (u : List k × List k) : List k × List k :=
  if (Dense.top u.1).2 = 0 then u else (Dense.rem u.2 u.1, u.1)

private theorem euclid_gcdAux (n : ℕ) (a b : List k) :
    (euclid^[n] (a,b)).2 = Dense.gcdAux n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Dense.gcdAux]
    split
    · rename_i h
      have he : euclid (a,b) = (a,b) := if_pos h
      rw [he, Function.iterate_fixed he]
    · rename_i h
      rw [show euclid (a,b) = (Dense.rem b a, a) from if_neg h]
      exact ih _ _

private theorem euclid_lengths (n : ℕ) (a b : List k) {L : ℕ}
    (ha : a.length ≤ L) (hb : b.length ≤ L) :
    (euclid^[n] (a,b)).1.length ≤ L ∧ (euclid^[n] (a,b)).2.length ≤ L := by
  induction n with
  | zero => exact ⟨ha, hb⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    unfold euclid at *
    split
    · exact ih
    · exact ⟨(DenseCost.division_bound _ _ ih.2 ih.1).1, ih.1⟩

/-- Both remainders have length bounded by the longer input throughout
the run, including passes following an early stop. -/
theorem denseGcdAux (hK : PField X K) (hn : P X n) (hs : Small X n)
    (ha : P X a) (hb : P X b) :
    P X (fun i => Dense.gcdAux (n i) (a i) (b i)) := by
  refine (hn.loop hs (fun i j => euclid^[j] (a i,b i)) ?_ (ha.pair hb) ?_).snd.congr
    fun _ => euclid_gcdAux _ _ _
  · have hl := hK.bounded.list (ha.length_small.max hb.length_small)
    obtain ⟨d, hd⟩ := hl.prod hl
    refine ⟨d, fun i j _ => ?_⟩
    have h := euclid_lengths j (a i) (b i) (le_max_left _ _) (le_max_right _ _)
    exact hd i (⟨_, h.1⟩, ⟨_, h.2⟩)
  · intro J Y σ h j _ _ hu
    have hF := hK.pull h
    have ht := hF.isZero (hF.denseTop hu.fst).snd
    exact (ht.ite hu ((hF.denseRem hu.snd hu.fst).pair hu.fst)).congr
      fun _ => (Function.iterate_succ_apply' euclid _ _).symm

theorem denseGcd (hK : PField X K) (ha : P X a) (hb : P X b) :
    P X (fun i => Dense.gcd (a i) (b i)) :=
  hK.denseTrim (hK.denseGcdAux (hK.denseTop ha).fst.succ (hK.smallDenseTop ha).succ ha hb)

end Euclid

end BinaryPT.PField
