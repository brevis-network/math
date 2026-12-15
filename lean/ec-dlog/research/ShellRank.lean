import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Product dimension in the generic hyperplane field and arithmetic
    for the Gaussian shell argument. No claims on modular curves here. -/
namespace ECIdentity.ShellRank

open Module

section Spaces
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def stabilizer (A : Submodule K L) : Subalgebra K L where
  carrier := {x | ∀ y ∈ A, x*y ∈ A}
  algebraMap_mem' a y hy := by rw [← Algebra.smul_def]; exact A.smul_mem _ hy
  zero_mem' y _ := by simp
  one_mem' y hy := by simpa
  add_mem' ha hb y hy := by rw [add_mul]; exact A.add_mem (ha y hy) (hb y hy)
  mul_mem' ha hb y hy := by rw [mul_assoc]; exact ha _ (hb y hy)

def scaled (x : L) (A : Submodule K L) := A.map (LinearMap.mulLeft K x)

theorem scale_mem (x y : L) (A : Submodule K L) :
    y ∈ scaled x A ↔ ∃ z ∈ A, x*z=y := Submodule.mem_map

theorem scale_rank (x : L) (hx : x≠0) (A : Submodule K L) :
    finrank K (scaled x A)=finrank K A := by
  let e : L ≃ₗ[K] L :=
    { LinearMap.mulLeft K x with
      invFun := fun y => x⁻¹*y
      left_inv := fun y => inv_mul_cancel_left₀ hx y
      right_inv := fun y => mul_inv_cancel_left₀ hx y }
  exact LinearEquiv.finrank_map_eq e A

theorem scale_ne_bot (x : L) (hx : x≠0) (A : Submodule K L) (ha : A≠⊥) :
    scaled x A≠⊥ := by
  obtain ⟨a,ha',hz⟩ := A.ne_bot_iff.mp ha
  exact (scaled x A).ne_bot_iff.mpr ⟨x*a,(scale_mem _ _ _).mpr ⟨a,ha',rfl⟩,mul_ne_zero hx hz⟩

theorem transform (A B C : Submodule K L) (x : L)
    (hp : ∀ a ∈ A, ∀ b ∈ B, a*b ∈ C) :
    ∀ u ∈ A ⊔ scaled x B, ∀ v ∈ A ⊓ scaled x B, u*v ∈ scaled x C := by
  intro u hu v hv
  obtain ⟨a,ha,t,ht,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨b,hb,rfl⟩ := (scale_mem x _ B).mp ht
  obtain ⟨c,hc,eq⟩ := (scale_mem x _ B).mp hv.2
  apply (scale_mem _ _ _).mpr
  refine ⟨a*c+v*b,C.add_mem (hp a ha c hc) (hp v hv.1 b hb),?_⟩
  rw [← eq]
  ring

variable [FiniteDimensional K L]

theorem stabilizer_bot (h : ∀ F : IntermediateField K L, F=⊥ ∨ F=⊤)
    (A : Submodule K L) (ha : A≠⊥) (ht : A≠⊤) :
    stabilizer A=⊥ := by
  let e : Subalgebra K L ≃o IntermediateField K L := subalgebraEquivIntermediateField
  rcases h (e (stabilizer A)) with hh|hh
  · exact e.injective (hh.trans e.map_bot.symm)
  · have he : stabilizer A=⊤ := e.injective (hh.trans e.map_top.symm)
    exfalso
    apply ht
    apply top_unique
    obtain ⟨a,ha',hz⟩ := A.ne_bot_iff.mp ha
    intro x _
    have hx : x/a ∈ stabilizer A := by rw [he]; trivial
    have hm : x/a*a ∈ A := hx a ha'
    rwa [div_mul_cancel₀ _ hz] at hm

theorem terminal (h : ∀ F : IntermediateField K L, F=⊥ ∨ F=⊤)
    (A B : Submodule K L) (ha : A≠⊥) (hb : B≠⊥) (ht : A≠⊤)
    (hstop : ∀ x : L, x≠0 → A ⊓ scaled x B≠⊥ → scaled x B ≤ A) :
    finrank K B ≤ 1 := by
  obtain ⟨b,hb',hz⟩ := B.ne_bot_iff.mp hb
  have hsub : B ≤ Submodule.span K ({b} : Set L) := by
    intro v hv
    have hs : v/b ∈ stabilizer A := by
      intro a ha'
      by_cases ha0 : a=0
      · simp [ha0]
      have hn : A ⊓ scaled (a/b) B≠⊥ :=
        (A ⊓ scaled (a/b) B).ne_bot_iff.mpr
          ⟨a,⟨ha',(scale_mem _ _ _).mpr ⟨b,hb',div_mul_cancel₀ _ hz⟩⟩,ha0⟩
      apply hstop (a/b) (div_ne_zero ha0 hz) hn
      exact (scale_mem _ _ _).mpr ⟨v,hv,by ring⟩
    rw [stabilizer_bot h A ha ht] at hs
    obtain ⟨t,ht'⟩ := Algebra.mem_bot.mp hs
    exact Submodule.mem_span_singleton.mpr ⟨t,by
      rw [Algebra.smul_def,ht',div_mul_cancel₀ _ hz]⟩
  exact (Submodule.finrank_mono hsub).trans_eq (finrank_span_singleton hz)

theorem product_dimension (h : ∀ F : IntermediateField K L, F=⊥ ∨ F=⊤)
    (A B C : Submodule K L) (ha : A≠⊥) (hb : B≠⊥)
    (hp : ∀ a ∈ A, ∀ b ∈ B, a*b ∈ C) :
    min (finrank K L) (finrank K A + finrank K B - 1) ≤ finrank K C := by
  classical
  induction hB : finrank K B using Nat.strong_induction_on generalizing A B C with
  | h n ih =>
    obtain ⟨b,hb',hz⟩ := B.ne_bot_iff.mp hb
    have hle : scaled b A ≤ C := by
      intro v hv
      obtain ⟨a,ha',rfl⟩ := (scale_mem _ _ _).mp hv
      rw [mul_comm]
      exact hp a ha' b hb'
    have hl := Submodule.finrank_mono hle
    rw [scale_rank b hz] at hl
    by_cases ht : A=⊤
    · rw [ht,finrank_top] at hl
      exact (min_le_left _ _).trans hl
    by_cases hstop : ∀ x : L, x≠0 → A ⊓ scaled x B≠⊥ → scaled x B ≤ A
    · have := terminal h A B ha hb ht hstop
      omega
    push Not at hstop
    obtain ⟨x,hx,hn,hs⟩ := hstop
    have hd := Submodule.finrank_sup_add_finrank_inf_eq A (scaled x B)
    have hr : A ⊓ scaled x B < scaled x B :=
      lt_of_le_not_ge inf_le_right (fun z => hs (z.trans inf_le_left))
    have hh := Submodule.finrank_lt_finrank_of_lt hr
    rw [scale_rank x hx] at hd hh
    have hm : A ⊔ scaled x B ≠ ⊥ := fun h0 => ha (bot_unique (le_sup_left.trans_eq h0))
    have hi := ih _ (hh.trans_eq hB) _ _ _ hm hn (transform A B C x hp) rfl
    rw [scale_rank x hx] at hi
    omega

end Spaces


section Filtration
open Finset

theorem mixed_norm (a r s : ℤ) :
    (r+a*s)^2+(a*r-s)^2=(1+a^2)*(r^2+s^2) := by ring

theorem paired_odd_norm (x y : ℤ) : (x-y)^2+(x+y)^2=2*(x^2+y^2) := by ring

theorem adjustment (x : ℤ) : x^2+(x-1)^2=2*x*(x-1)+1 := by ring

theorem primitive_ratio (d a x y : ℤ) (h : d∣1+a^2) (hc : d∣y-a*x) :
    d∣x^2+y^2 := by
  have e : x^2+y^2=(1+a^2)*x^2+(y-a*x)*(y+a*x) := by ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left hc _)

theorem degree_prime (l : ℤ) : (l^2-1)-2*(l-1)=(l-1)^2 := by ring

theorem prefix_ranks (D h : ℤ) :
    2*(D*h+1) - (2*D*(h+1)-D*(D-1)) = (D-1)*(D-2) := by ring

theorem min_product_iteration (a b D m : ℕ)
    (h : min D (a+b-1) ≤ m) (ha : 1≤a) (hb : 1≤b) (hm : m<D) :
    a-1 + (b-1) ≤ m-1 := by omega

theorem central_sum (M C k : ℕ) (S : Finset ℕ)
    (hs : (range (M+1) \ S).card≤C)
    (lo : 2*C≤k) (hi : k+2*C≤2*M) :
    ∃ a ∈ S, ∃ b ∈ S, a+b=k := by
  let U := range (M+1) \ S
  let V := U ∪ U.image (fun x => k-x)
  have hV : V.card≤2*C := by
    have := card_union_le U (U.image (fun x => k-x))
    have h' := card_image_le (f:=fun x => k-x) (s:=U)
    change U.card≤C at hs
    unfold V
    omega
  let W := (range (2*C+1)).image (fun x => k-M+x)
  have hW : W.card=2*C+1 := by
    unfold W
    rw [card_image_of_injective _ (fun x y eq => Nat.add_left_cancel eq),card_range]
  have hn : ¬W⊆V := fun h0 => (show ¬W.card≤V.card by omega) (card_le_card h0)
  obtain ⟨a,ha,hv⟩ := not_subset.mp hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  rw [mem_range] at hx
  let a := k-M+x
  have ha₁ : a≤k := by unfold a; omega
  have ha₂ : a≤M := by unfold a; omega
  have hb : k-a≤M := by unfold a; omega
  have haS : a∈S := by
    by_contra hc
    exact hv (mem_union_left _ (mem_sdiff.mpr ⟨mem_range.mpr (by omega),hc⟩))
  have hbS : k-a∈S := by
    by_contra hc
    have hm : k-a∈U := mem_sdiff.mpr ⟨mem_range.mpr (by omega),hc⟩
    exact hv (mem_union_right _ (mem_image.mpr ⟨k-a,hm,by change k-(k-a)=a; omega⟩))
  exact ⟨a,haS,k-a,hbS,by omega⟩

theorem interval_overlap (j L d e R : ℕ)
    (h : L*(1+R)≤j) (he : e≤R*d) :
    2*L*e≤(2*j-2*L)*d := by
  have h' : 2*L*R≤2*j-2*L := by rw [mul_add,mul_one] at h; rw [Nat.mul_assoc]; omega
  exact (Nat.mul_le_mul_left (2*L) he).trans
    ((Nat.mul_assoc (2*L) R d).symm.le.trans (Nat.mul_le_mul_right d h'))

theorem cutoff_interval (h j L D m : ℕ) (he : h≤2*j+2)
    (hu : (2*j-2*L)*D<m) :
    h*D<m+(2*L+2)*D := by
  have ht : h≤(2*j-2*L)+(2*L+2) := by omega
  have := Nat.mul_le_mul_right D ht
  rw [add_mul] at this
  omega

end Filtration

#print axioms mixed_norm
#print axioms paired_odd_norm
#print axioms adjustment
#print axioms primitive_ratio
#print axioms degree_prime
#print axioms prefix_ranks
#print axioms min_product_iteration
#print axioms central_sum
#print axioms interval_overlap
#print axioms cutoff_interval

#print axioms scale_mem
#print axioms scale_rank
#print axioms scale_ne_bot
#print axioms transform
#print axioms stabilizer_bot
#print axioms terminal
#print axioms product_dimension
end ECIdentity.ShellRank
