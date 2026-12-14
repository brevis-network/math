import BinaryHecke.KernelOutside

/-!
# The sum of secants and the odd translation

For an ordinary binary curve and a point Q of order 2n, the sum of the
slopes from U to the nonzero points of the kernel agrees with the
Artin-Schreier expression for the target coordinate. Translating U by Q
adds one. This is proved by reflecting the interior indices and keeping
the one boundary pair.
-/

namespace BinaryHecke.SlopeOrbit

open BinaryHecke.Model BinaryHecke.PairedSum BinaryHecke.SecantCocycle
  BinaryHecke.KernelOutside BinaryHecke.QuotientCoordinates Finset

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharP K 2] [DecidableEq K]
  {A C : k} {n : ℕ} {Q U V : Point K A C}

omit [DecidableEq K] in
private theorem reflect (m : ℕ) (g : ℕ → K) (h : ∀ i < m+m, g i=g (m+m-1-i)) :
    ∑ i ∈ range (m+m), g i = 0 := by
  rw [sum_range_add,← sum_range_reflect (fun i => g (m+i)) m,← sum_add_distrib]
  apply sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  rw [show m+(m-1-i)=m+m-1-i by omega,h i (by omega),CharTwo.add_self_eq_zero]

variable (hn : 0 < n) (hQ : addOrderOf Q = 2*n)

include hn hQ in
theorem sum_slope (P : Point K A C) :
    slopeSum Q n P = ∑ i ∈ range (2*n-1), slope P ((i+1) • Q) := by
  have hp := cosetSum_pairs (slope P) Q 0 hn hQ
  have hs := sum_range_succ' (fun i => slope P (i • Q)) (2*n-1)
  rw [Nat.sub_add_cancel (by omega),zero_smul] at hs
  unfold cosetSum at hp
  simp only [zero_add,zero_sub,paired] at hp
  rw [hs,add_comm,add_assoc,add_right_inj] at hp
  obtain ⟨_,hx,hy⟩ := midpoint Q hn hQ
  rw [hp,slope,hx,hy,add_zero]
  rfl

include hn hQ in
theorem slope_add (h : Apart Q U V) :
    slopeSum Q n (U+V)+slopeSum Q n U =
      cosetSum (fun W => slope W V) (2*n) Q U := by
  have hh := sum_range_succ' (fun i => slope (U+i • Q) V) (2*n-1)
  rw [Nat.sub_add_cancel (by omega),zero_smul,add_zero] at hh
  rw [sum_slope hn hQ (U+V),sum_slope hn hQ U,← sum_add_distrib,cosetSum,hh]
  have hr (i : ℕ) (hi : i ∈ range (2*n-1)) :
      slope (U+V) ((i+1) • Q)+slope U ((i+1) • Q) =
      slope (U+(i+1) • Q) V+slope U V := by
    have hi' := mem_range.mp hi
    have hc := h.cocycle hQ (i:=i+1) (by omega) (by omega)
    grind
  rw [sum_congr rfl hr,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have hc : ((2*n-1:ℕ):K)=1 := by
    rw [show 2*n-1=2*(n-1)+1 by omega,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      CharTwo.two_eq_zero,zero_mul,zero_add,Nat.cast_one]
  rw [hc,one_mul]

include hn hQ in
private theorem mirrored (hu : Outside Q U) {i : ℕ} (hi : 0 < i) (hi' : i+1 < 2*n) :
    slope (U+Q) (i • Q) + slope U ((i+1) • Q) =
      slope (U+Q) ((2*n-(i+1)) • Q)+slope U ((2*n-i) • Q) := by
  have hp := hu.minus (by omega) hQ i
  have h1 := hp.reverse hQ hi (by omega)
  have h2 := hp.reverse hQ (i:=i+1) (by omega) hi'
  have h3 := hp.cocycle hQ hi (by omega) (j:=i+1) (by omega) hi'
  have he1 : U-i • Q+i • Q=U := sub_add_cancel _ _
  have he2 : U-i • Q+(i+1) • Q=U+Q := by rw [succ_nsmul,← add_assoc,he1]
  have he3 : (2*n-i) • Q = -(i • Q) := by
    rw [← add_eq_zero_iff_eq_neg,← add_nsmul,Nat.sub_add_cancel (by omega),← hQ,
      addOrderOf_nsmul_eq_zero]
  have he4 : (2*n-(i+1)) • Q = -((i+1) • Q) := by
    rw [← add_eq_zero_iff_eq_neg,← add_nsmul,Nat.sub_add_cancel (by omega),← hQ,
      addOrderOf_nsmul_eq_zero]
  rw [he1] at h1
  rw [he2] at h2
  rw [he1,he2] at h3
  rw [he3,he4]
  grind

include hn hQ in
theorem slope_next (hu : Outside Q U) :
    slopeSum Q n (U+Q) = slopeSum Q n U + 1 := by
  let g := fun i : ℕ => slope (U+Q) ((i+1) • Q) + slope U ((i+2) • Q)
  have hmir (i : ℕ) (hi : i < n-1+(n-1)) : g i = g (n-1+(n-1)-1-i) := by
    dsimp [g]
    rw [show n-1+(n-1)-1-i+1=2*n-(i+1+1) by omega,
      show n-1+(n-1)-1-i+2=2*n-(i+1) by omega]
    exact mirrored hn hQ hu (i:=i+1) (by omega) (by omega)
  have href := reflect _ g hmir
  dsimp [g] at href
  rw [sum_add_distrib,CharTwo.add_eq_zero] at href
  have hlast : (2*n-1) • Q = -Q := by
    rw [← add_eq_zero_iff_eq_neg,← succ_nsmul,Nat.sub_add_cancel (by omega),← hQ,
      addOrderOf_nsmul_eq_zero]
  have hr := hu.reverse hQ (i:=1) (by decide) (by omega)
  rw [one_smul] at hr
  rw [sum_slope hn hQ (U+Q),sum_slope hn hQ U,show 2*n-1=n-1+(n-1)+1 by omega,
    sum_range_succ,sum_range_succ' (fun i => slope U ((i+1) • Q)),href,
    show n-1+(n-1)+1=2*n-1 by omega,hlast,zero_add,one_smul]
  rw [add_assoc,add_comm (slope U Q),← add_assoc]
  grind

include hn hQ in
theorem slope_shift (hu : Outside Q U) (i : ℕ) :
    slopeSum Q n (U+i • Q) = slopeSum Q n U + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [succ_nsmul,← add_assoc,slope_next hn hQ (hu.shift i),ih,Nat.cast_succ,add_assoc]

end BinaryHecke.SlopeOrbit
