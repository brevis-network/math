import BinaryCircle.RabinBasic
import Mathlib.FieldTheory.Finite.Extension

/-!
# Correctness of the dense irreducibility test

An irreducible divisor of degree i divides X^(q^i)-X. A reducible
polynomial of positive degree d has such a divisor with i at most d/2,
including when a factor is repeated. Each comparison uses the residue
modulo the input polynomial, so no polynomial of degree q^i is stored.
-/

namespace BinaryCircle.Rabin

open BinaryTwo BinaryTwo.Synthetic Polynomial

variable {K : Type*} [Field K] [DecidableEq K] {m : ℕ}

theorem square_quotient (f : List K) (m : ℕ) (v : List K) :
    AdjoinRoot.mk (poly f) (poly (square f m v)) =
      (AdjoinRoot.mk (poly f) (poly v)) ^ (2^m) := by
  induction m generalizing v with
  | zero => simp [square]
  | succ m ih =>
    rw [square,ih,Dense.rem_spec,Dense.mul_spec,pow_succ',pow_mul]
    have h := congrArg (AdjoinRoot.mk (poly f))
      (EuclideanDomain.mod_add_div (poly v * poly v) (poly f))
    simp only [map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero] at h
    rw [h,sq]

def Avoids (f : K[X]) (i : ℕ) : Prop :=
  ∀ g : K[X], Irreducible g → g ∣ f → ¬g.natDegree ∣ i

private theorem compare_iff [Finite K] (f v : List K) (hf : poly f ≠ 0) {i : ℕ}
    (hv : AdjoinRoot.mk (poly f) (poly v) =
      (AdjoinRoot.root (poly f)) ^ (Nat.card K ^ i)) :
    compareX f v = true ↔ Avoids (poly f) i := by
  let F := poly f
  let V := poly v - X
  let G := EuclideanDomain.gcd F V
  have hG : G ≠ 0 := fun h => hf (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  have hd : F ∣ V - (X^(Nat.card K ^ i)-X) := by
    rw [← AdjoinRoot.mk_eq_mk]
    simp only [F,V,map_sub,map_pow,AdjoinRoot.mk_X,hv]
  have he (g : K[X]) (hg : Irreducible g) (hgf : g ∣ F) :
      g ∣ V ↔ g.natDegree ∣ i := by
    rw [hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X]
    have h := hgf.trans hd
    constructor
    · intro h'
      simpa using dvd_sub h' h
    · intro h'
      simpa using dvd_add h h'
  have hv' : poly (Dense.add v (Dense.mon 1 (-1))) = V := by
    simp [Dense.add_spec,Dense.mon_spec,V,sub_eq_add_neg]
  rw [compareX,decide_eq_true_eq,Dense.top_spec,Dense.gcd_spec,hv']
  change G.natDegree = 0 ↔ Avoids F i
  constructor
  · intro h g hg hgf hgi
    have hgG : g ∣ G := EuclideanDomain.dvd_gcd hgf ((he g hg hgf).mpr hgi)
    exact (not_le_of_gt hg.natDegree_pos) ((natDegree_le_of_dvd hgG hG).trans_eq h)
  · intro h
    by_contra hn
    have hu : ¬IsUnit G := fun hg => hn (natDegree_eq_zero_of_isUnit hg)
    obtain ⟨g,hg,hgG⟩ := WfDvdMonoid.exists_irreducible_factor hu hG
    have hgf := hgG.trans (EuclideanDomain.gcd_dvd_left F V)
    have hgv := hgG.trans (EuclideanDomain.gcd_dvd_right F V)
    exact h g hg hgf ((he g hg hgf).mp hgv)

theorem visit_iff (hk : Nat.card K = 2^m) (f : List K) (hf : poly f ≠ 0)
    (n i : ℕ) (v : List K)
    (hv : AdjoinRoot.mk (poly f) (poly v) =
      (AdjoinRoot.root (poly f)) ^ (Nat.card K ^ i)) :
    visit m f n v = true ↔ ∀ j, i < j → j ≤ i+n → Avoids (poly f) j := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hk]; positivity)
  induction n generalizing i v with
  | zero =>
    simp only [visit,true_iff]
    intro j hj hj'
    omega
  | succ n ih =>
    have h : AdjoinRoot.mk (poly f) (poly (square f m v)) =
        (AdjoinRoot.root (poly f)) ^ (Nat.card K ^ (i+1)) := by
      rw [square_quotient,hv,pow_succ,pow_mul,hk]
    rw [visit,Bool.and_eq_true,compare_iff f _ hf h]
    have hh := ih (i+1) (square f m v) h
    constructor
    · rintro ⟨h₀,hs⟩ j h₁ h₂
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h₁) with he | hj
      · exact he ▸ h₀
      exact hh.mp hs j hj (by omega)
    · intro hs
      exact ⟨hs _ (by omega) (by omega),hh.mpr fun j h₁ h₂ => hs j (by omega) (by omega)⟩

omit [DecidableEq K] in
theorem criterion {f : K[X]} (hf : 0 < f.natDegree) :
    (∀ i, 0 < i → i ≤ f.natDegree/2 → Avoids f i) ↔ Irreducible f := by
  have hn : f ≠ 0 := fun he => by simp [he] at hf
  constructor
  · intro h
    have large (a : K[X]) (ha : a ∣ f) (hu : ¬IsUnit a) : f.natDegree/2 < a.natDegree := by
      have han : a ≠ 0 := ne_zero_of_dvd_ne_zero hn ha
      obtain ⟨g,hg,hga⟩ := WfDvdMonoid.exists_irreducible_factor hu han
      by_contra! he
      exact h _ hg.natDegree_pos ((natDegree_le_of_dvd hga han).trans he)
        g hg (hga.trans ha) dvd_rfl
    refine ⟨fun hu => (Nat.ne_of_gt hf) (natDegree_eq_zero_of_isUnit hu),?_⟩
    intro a b he
    by_contra! hu
    have ha : a ∣ f := ⟨b,he⟩
    have hb : b ∣ f := ⟨a,by rw [he,mul_comm]⟩
    have h₁ := large a ha hu.1
    have h₂ := large b hb hu.2
    have hd : f.natDegree = a.natDegree+b.natDegree :=
      (congrArg natDegree he).trans (natDegree_mul (ne_zero_of_dvd_ne_zero hn ha)
        (ne_zero_of_dvd_ne_zero hn hb))
    omega
  · intro hi i h₁ h₂ g hg hgf hgi
    have hfg := hg.dvd_symm hi hgf
    have hl := natDegree_le_of_dvd hfg hg.ne_zero
    have hu := Nat.le_of_dvd h₁ hgi
    omega

theorem check_iff (hk : Nat.card K = 2^m) (f : List K) :
    check m f = true ↔ Irreducible (poly f) := by
  rw [check,Dense.top_spec,Bool.and_eq_true,decide_eq_true_eq]
  by_cases hd : 0 < (poly f).natDegree
  · have hn : poly f ≠ 0 := fun he => by simp [he] at hd
    have hv : AdjoinRoot.mk (poly f) (poly [0,1]) =
        (AdjoinRoot.root (poly f)) ^ (Nat.card K ^ 0) := by simp [poly]
    rw [and_iff_right hd,visit_iff hk _ hn _ _ _ hv,zero_add,criterion hd]
  exact iff_of_false (fun h => hd h.1) (fun h => hd h.natDegree_pos)

end BinaryCircle.Rabin
