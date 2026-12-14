import BinaryPT.PublicStatement

/-!
# Semantic consequences of the public proposition

This file imports only the standalone specification. Parsing, code uniqueness
and the connection to Mathlib's partial evaluator are proved here before
using any project algorithm or correctness theorem.
-/
namespace PublicAudit
open Turing BinaryDLP Polynomial
abbrev Word := List Bool
abbrev Poly := Polynomial (ZMod 2)

theorem lengthOfValid {n : ℕ} {c x y : Word} (v : Valid n c x y) :
    (c ++ x ++ y).length = 3*n + 1 := by
  obtain ⟨_,hc,_,_,_,hx,_,hy,_⟩ := v
  simp only [List.length_append,hc,hx,hy]
  omega

/-- Every legal splitting of a word recovers the same degree and coefficient vectors. -/
theorem uniqueParsing {n m : ℕ} {c x y d u v : Word}
    (h : Valid n c x y) (g : Valid m d u v) (e : c ++ x ++ y = d ++ u ++ v) :
    n = m ∧ c = d ∧ x = u ∧ y = v := by
  have hs := congrArg List.length e
  rw [lengthOfValid h, lengthOfValid g] at hs
  have hn : n = m := by omega
  obtain ⟨_,hc,_,_,_,hx,_,_,_⟩ := h
  obtain ⟨_,hd,_,_,_,hu,_,_,_⟩ := g
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨he,ht⟩ := List.append_inj e (by omega)
  exact ⟨hn,he,List.append_inj ht (by omega)⟩

theorem coeffPoly (v : Word) (i : ℕ) :
    (poly v).coeff i = if v[i]?.getD false then 1 else 0 := by
  induction v generalizing i with
  | nil => simp [poly]
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [poly]
    | succ i => cases b <;> simp [poly,coeff_X_mul,ih,coeff_one]

noncomputable def digits (n : ℕ) (p : Poly) : Word :=
  List.ofFn fun i : Fin n => decide (p.coeff i.val = 1)

theorem polyDigits {n : ℕ} {p : Poly} (hp : p.natDegree < n) : poly (digits n p) = p := by
  ext i
  rw [coeffPoly,digits,List.getElem?_ofFn]
  split
  next hi =>
    have hb : p.coeff i = 0 ∨ p.coeff i = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) _
    rcases hb with h|h <;> simp [h]
  next hi =>
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_le (by omega))]
    rfl

theorem polyNe {v : Word} : poly v ≠ 0 ↔ true ∈ v := by
  constructor
  · intro h
    by_contra hm
    apply h
    ext i
    rw [coeffPoly,coeff_zero]
    cases e : v[i]? with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true =>
        obtain ⟨hi,hb⟩ := List.getElem?_eq_some_iff.mp e
        exact (hm (List.mem_iff_getElem.mpr ⟨i,hi,hb⟩)).elim
  · intro hm hz
    obtain ⟨i,hi,hb⟩ := List.mem_iff_getElem.mp hm
    have hc := coeffPoly v i
    rw [hz,coeff_zero,List.getElem?_eq_getElem hi,hb] at hc
    exact zero_ne_one hc

/-- The prescribed lengths allow every nonzero representative below the modulus degree. -/
theorem covers {n : ℕ} (hn : 0 < n) {f g h : Poly}
    (fm : f.Monic) (fd : f.natDegree = n) (fi : Irreducible f)
    (gn : g ≠ 0) (gd : g.natDegree < n) (hnz : h ≠ 0) (hd : h.natDegree < n) :
    ∃ c x y, Valid n c x y ∧ poly c = f ∧ poly x = g ∧ poly y = h := by
  have hf := polyDigits (fd.trans_lt (Nat.lt_succ_self _))
  have hg := polyDigits gd
  have hh := polyDigits hd
  refine ⟨digits (n+1) f,digits n g,digits n h,?_,hf,hg,hh⟩
  unfold Valid
  rw [hf,← polyNe,← polyNe,hg,hh]
  exact ⟨hn,List.length_ofFn,fm,fd,fi,List.length_ofFn,gn,List.length_ofFn,hnz⟩

theorem valueBits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit n b h,List.foldr_cons,ih]

def numeral (u tail : Word) : Word := u.flatMap (fun b => [true,b]) ++ [false,false] ++ tail

theorem readNumeral {u v s t : Word} (he : numeral u s = numeral v t) : u=v ∧ s=t := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨rfl,(List.cons.inj (List.cons.inj he).2).2⟩
    | cons b v => exact (Bool.false_ne_true (List.cons.inj he).1).elim
  | cons a u ih =>
    cases v with
    | nil => exact (Bool.false_ne_true (List.cons.inj he).1.symm).elim
    | cons b v =>
      obtain ⟨hab,ht⟩ := List.cons.inj (List.cons.inj he).2
      obtain ⟨hu,hs⟩ := ih ht
      exact ⟨congrArg₂ List.cons hab hu,hs⟩

/-- A numeral determines both its value and the start of the next field. -/
theorem numberPrefix {m n : ℕ} {s t : Word} (h : number m ++ s = number n ++ t) :
    m=n ∧ s=t := by
  obtain ⟨hb,ht⟩ := readNumeral (u:=m.bits) (v:=n.bits) (s:=s) (t:=t) h
  exact ⟨(valueBits m).symm.trans ((congrArg (fun xs => xs.foldr Nat.bit 0) hb).trans
    (valueBits n)),ht⟩

def answerTail : Option ℕ → Word
  | none => [false,false,false,false]
  | some j => [false,true] ++ (number j ++ [false,false,false,false])

/-- The outer option distinguishes malformed input. The inner one distinguishes
absence of a logarithm from a logarithm equal to zero. -/
def report : Option (ℕ × Option ℕ) → Word
  | none => [false,false]
  | some (p,j) => [false,true,false,true] ++ (number p ++ answerTail j)

theorem reportInjective : Function.Injective report := by
  rintro (_|⟨p,x⟩) (_|⟨q,y⟩) h
  · rfl
  · exact (Bool.false_ne_true (List.cons.inj (List.cons.inj h).2).1).elim
  · exact (Bool.false_ne_true (List.cons.inj (List.cons.inj h.symm).2).1).elim
  · have hp : number p ++ answerTail x = number q ++ answerTail y :=
      List.append_cancel_left (as := [false,true,false,true]) h
    obtain ⟨rfl,ht⟩ := numberPrefix hp
    cases x <;> cases y
    · rfl
    · exact (Bool.false_ne_true (List.cons.inj (List.cons.inj ht).2).1).elim
    · exact (Bool.false_ne_true (List.cons.inj (List.cons.inj ht.symm).2).1).elim
    · rename_i i j
      have he : number i ++ [false,false,false,false] = number j ++ [false,false,false,false] :=
        (List.cons.inj (List.cons.inj ht).2).2
      rw [(numberPrefix he).1]

theorem reportExists {w out : Word} (h : Correct w out) : ∃ r, report r = out := by
  by_cases e : ∃ n cs xs ys, Valid n cs xs ys ∧ w = cs ++ xs ++ ys
  · obtain ⟨n,c,x,y,hv,hw⟩ := e
    obtain ⟨p,_,_,_,ha⟩ := h.2 _ _ _ _ hv hw
    rcases ha with ⟨j,_,_,_,rfl⟩ | ⟨_,_,rfl⟩
    · exact ⟨some (p,some j),by simp only [report,answerTail,List.append_assoc]⟩
    · exact ⟨some (p,none),by simp only [report,answerTail,List.append_assoc]⟩
  · exact ⟨none,(h.1.mpr e).symm⟩

theorem uniqueAnswer {f g h : Poly} {u v : Word} (a : Answer f g h u) (b : Answer f g h v) :
    u = v := by
  obtain ⟨e,he,hpe,hme,hu⟩ := a
  obtain ⟨d,hd,hpd,hmd,hv⟩ := b
  have ed := Nat.le_antisymm (hme d hd hpd) (hmd e he hpe)
  subst d
  rcases hu with ⟨i,_,hi,hmi,rfl⟩ | ⟨hn,_,rfl⟩ <;>
    rcases hv with ⟨j,_,hj,hmj,rfl⟩ | ⟨hm,_,rfl⟩
  · rw [Nat.le_antisymm (hmi j hj) (hmj i hi)]
  · exact (hm i hi).elim
  · exact (hn j hj).elim
  · rfl

/-- Correctness is single-valued even before constructing a machine. -/
theorem uniqueCorrect {w u v : Word} (a : Correct w u) (b : Correct w v) : u=v := by
  by_cases e : ∃ n cs xs ys, Valid n cs xs ys ∧ w = cs ++ xs ++ ys
  · obtain ⟨n,c,x,y,h,rfl⟩ := e
    exact uniqueAnswer (a.2 n c x y h rfl) (b.2 n c x y h rfl)
  · exact (a.1.mpr e).trans (b.1.mpr e).symm

/-! ## Blank tails and exact step counts -/

def symbol {a : ℕ} (b : Bool) : Fin (a+3) := if b then 2 else 1

theorem symbolNonblank {a : ℕ} (b : Bool) : symbol (a:=a) b ≠ default := by
  intro he
  have h := congrArg Fin.val he
  cases b <;> contradiction

theorem symbolInjective (a : ℕ) : Function.Injective (symbol (a:=a)) := by
  intro b c he
  have h := congrArg Fin.val he
  cases b <;> cases c
  · rfl
  · exact ((by decide : (1:ℕ) ≠ 2) h).elim
  · exact ((by decide : (1:ℕ) ≠ 2) h.symm).elim
  · rfl

/-- Adding blank cells to the right cannot identify distinct binary words. -/
theorem wordInjective (a : ℕ) :
    Function.Injective (fun w : Word => ListBlank.mk (w.map (symbol (a:=a)))) := by
  intro u
  induction u with
  | nil =>
    intro v he
    cases v with
    | nil => rfl
    | cons b v => exact (symbolNonblank (a:=a) b (congrArg ListBlank.head he.symm)).elim
  | cons b u ih =>
    intro v he
    cases v with
    | nil => exact (symbolNonblank (a:=a) b (congrArg ListBlank.head he)).elim
    | cons c v =>
      exact congrArg₂ List.cons (symbolInjective a (congrArg ListBlank.head he))
        (ih (congrArg ListBlank.tail he))

theorem tapeRight (a : ℕ) (w : Word) :
    (tape (a:=a) w).right₀ = ListBlank.mk (w.map symbol) :=
  Tape.mk'_right₀ _ _

theorem tapeInjective (a : ℕ) : Function.Injective (tape (a:=a)) := by
  intro u v he
  have h := congrArg Tape.right₀ he
  rw [tapeRight,tapeRight] at h
  exact wordInjective a h

theorem initial (a s : ℕ) (w : Word) :
    (⟨0,tape w⟩ : TM0.Cfg (Fin (a+3)) (Fin (s+1))) = TM0.init (w.map symbol) := rfl

def advance {A : Type} (f : A → Option A) (z : Option A) := z.bind f

/-- The first undefined computation occurs one step after the final configuration. -/
theorem exactHalt {A : Type} {f : A → Option A} {c d : A} {j : ℕ}
    (h : (advance f)^[j] (some c) = some d) (hd : f d = none) (i : ℕ) :
    (advance f)^[i] (some c) = none ↔ j < i := by
  have fixed (k : ℕ) : (advance f)^[k] none = none := Function.iterate_fixed rfl k
  constructor
  · intro hnone
    by_contra hle
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
    rw [hk,Nat.add_comm,Function.iterate_add_apply,hnone,fixed] at h
    contradiction
  · intro hlt
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hlt
    rw [hk,Nat.add_comm,Function.iterate_add_apply,Function.iterate_succ_apply',h,
      show advance f (some d) = none from hd,fixed]

theorem reaches {A : Type} {f : A → Option A} {c d : A} {j : ℕ}
    (h : (advance f)^[j] (some c) = some d) : StateTransition.Reaches f c d := by
  induction j generalizing c with
  | zero =>
    have e : c = d := Option.some.inj h
    subst d
    exact .refl
  | succ j ih =>
    rw [Function.iterate_succ_apply, show advance f (some c) = f c from rfl] at h
    cases hf : f c with
    | none =>
      rw [hf,Function.iterate_fixed (by rfl) j] at h
      contradiction
    | some b =>
      rw [hf] at h
      exact .head hf (ih h)

/-- Recover the standard TM0 evaluator and characterize the first halt exactly. -/
theorem evaluator (pt : PolynomialTime) :
    ∃ (a s k : ℕ) (M : TM0.Machine (Fin (a+3)) (Fin (s+1))),
      ∀ w : Word, ∃ j ≤ (w.length+2)^k, ∃ out : Word, Correct w out ∧
        TM0.eval M (w.map symbol) = Part.some (ListBlank.mk (out.map symbol)) ∧
        ∀ i, (advance (TM0.step M))^[i] (some (TM0.init (w.map symbol))) = none ↔ j < i := by
  obtain ⟨a,s,k,M,hm⟩ := pt
  refine ⟨a,s,k,M,fun w => ?_⟩
  obtain ⟨j,hj,q,out,h,hh,hc⟩ := hm w
  have hr : (advance (TM0.step M))^[j] (some (TM0.init (w.map symbol))) =
      some ⟨q,tape out⟩ := h
  refine ⟨j,hj,out,hc,?_,exactHalt hr hh⟩
  have he : StateTransition.eval (TM0.step M) (TM0.init (w.map symbol)) =
      Part.some ⟨q,tape out⟩ :=
    Part.eq_some_iff.mpr (StateTransition.mem_eval.mpr ⟨reaches hr,hh⟩)
  rw [TM0.eval,he,Part.map_some]
  exact congrArg Part.some (tapeRight a out)

#print axioms uniqueParsing
#print axioms covers
#print axioms numberPrefix
#print axioms reportInjective
#print axioms reportExists
#print axioms uniqueCorrect
#print axioms tapeInjective
#print axioms evaluator

end PublicAudit
