import BlackDefs
import AbstractField

/-!
# Returning the logarithm or a certificate outside the generated subfield

When the target fails the Frobenius test, the solver has been queried at
the same base with target one. Keep the header and the complete numeral
of the order, then replace the answer with the negative tag.
-/

namespace BlackDLP

open BinaryDLP PublicAudit Polynomial

private def firstNumber : List Bool → List Bool
  | true :: b :: rest => true :: b :: firstNumber rest
  | false :: false :: _ => [false,false]
  | _ => []

def finish (ok : Bool) (out : List Bool) : List Bool :=
  if ok then out else out.take 4 ++ firstNumber (out.drop 4) ++ [false,false,false,false]

private theorem readDigits (bits tail : Word) :
    firstNumber (numeral bits tail) = numeral bits [] := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    change true :: b :: firstNumber (numeral bs tail) = true :: b :: numeral bs []
    rw [ih]

private theorem finishReport (p : ℕ) (j : Option ℕ) :
    finish false (report (some (p,j))) = report (some (p,none)) := by
  have he : firstNumber (number p ++ answerTail j) = number p := by
    simpa only [numeral,number,List.append_nil] using readDigits p.bits (answerTail j)
  change [false,true,false,true] ++ firstNumber (number p ++ answerTail j) ++
    [false,false,false,false] = _
  rw [he]
  rfl

private theorem mapAnswer {K : Type} [Field K] {p u v : Poly} {out : Word}
    (E : AdjoinRoot p →+* K) (hi : Function.Injective E) (ha : Answer p u v out) :
    FieldAnswer (E (AdjoinRoot.mk p u)) (E (AdjoinRoot.mk p v)) out := by
  have ho (z : AdjoinRoot p) : orderOf (E z) = orderOf z :=
    orderOf_injective E.toMonoidHom hi z
  simpa only [FieldAnswer,ho,ne_eq,← map_pow E,map_eq_one_iff E hi,hi.eq_iff,
    report,answerTail,List.append_assoc] using answerMeaning ha

private theorem outside {K : Type} [Field K] {g h : K} {d : ℕ} {out : Word}
    (o : Orbit g d) (hn : orb h d ≠ h) (ha : FieldAnswer g 1 out) :
    FieldAnswer g h (finish false out) := by
  obtain ⟨hp,hg,ans⟩ := ha
  have hne : g ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hg
    exact zero_ne_one hg
  have hq : 2^d - 1 + 1 = 2^d := Nat.sub_add_cancel (show 0 < 2^d from pow_pos (by decide) d)
  have hfix : g^(2^d-1) = 1 := by
    apply mul_right_cancel₀ hne
    rw [← pow_succ,hq,one_mul]
    exact o.back
  have cert : h ^ orderOf g ≠ 1 := by
    intro he
    obtain ⟨r,hr⟩ := orderOf_dvd_of_pow_eq_one hfix
    apply hn
    unfold orb
    rw [← hq,pow_succ,hr,pow_mul,he,one_pow,one_mul]
  refine ⟨hp,hg,Or.inr ⟨?_,cert,?_⟩⟩
  · rintro ⟨j,rfl⟩
    exact cert (by rw [pow_right_comm,hg,one_pow])
  · rcases ans with ⟨j,_,_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> exact finishReport _ _

theorem finish_spec {K : Type} [Field K] [CharP K 2] [DecidableEq K]
    (ι : ZMod 2 →+* K) {g h : K} {d : ℕ} (o : Orbit g d) {f x y out : List Bool}
    (hv : Valid d f x y) (hf : ((poly f).map ι).eval g = 0)
    (hx : ((poly x).map ι).eval g = g)
    (hy : ((poly y).map ι).eval g = (if orb h d = h then h else 1))
    (hc : Correct (f ++ x ++ y) out) :
    FieldAnswer g h (finish (decide (orb h d = h)) out) := by
  let _ : Fact (Irreducible (poly f)) := ⟨hv.2.2.2.2.1⟩
  rw [eval_map] at hf hx hy
  have ha := mapAnswer (AdjoinRoot.lift ι g hf) (RingHom.injective _) (hc.2 d f x y hv rfl)
  rw [AdjoinRoot.lift_mk,AdjoinRoot.lift_mk,hx,hy] at ha
  by_cases ok : orb h d = h
  · rw [if_pos ok] at ha
    rw [decide_eq_true ok]
    exact ha
  · rw [if_neg ok] at ha
    rw [decide_eq_false ok]
    exact outside o ok ha

end BlackDLP
