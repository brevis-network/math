import BinaryPT.Task
import BinaryPT.Nat

/-!
# Uniform computation of the curve-branch parameters

The input gives the degree in binary, together with vectors of that
length. On legal inputs the degree is small in value. The field sizes
q and q² can therefore be enumerated. The input and ambient orders are
only bounded in binary width.
-/

namespace BinaryPT

open BinaryTwo.Parameters (q s k size_input q_bound_input s_upper)

/-- The uniform standard size conditions in a reindexable context. -/
structure Params {I : Type} (X : I → Tree) (n : I → ℕ) : Prop where
  degree : P X n
  small : Small X n
  four : ∀ i, 4 ≤ n i

namespace Params

variable {I J : Type} {X : I → Tree} {n : I → ℕ} (p : Params X n)

include p

theorem pull {Y : J → Tree} {σ : J → I} (h : Sub X Y σ) : Params Y (fun j => n (σ j)) :=
  ⟨p.degree.pull h,p.small.pull h,fun _ => p.four _⟩

theorem d : P X (fun i => 2*n i) := (P.const X 2).nmul p.degree

theorem dsmall : Small X (fun i => 2*n i) := (Small.const X 2).mul p.small

theorem a : P X (fun i => k (2*n i)) := ((P.const X 32).nmul p.d).clog_two

theorem asmall : Small X (fun i => k (2*n i)) := ((P.const X 32).nmul p.d).small_clog_two

theorem radix : P X (fun i => s (2*n i)) := (P.const X 2).npow p.a p.asmall

theorem ssmall : Small X (fun i => s (2*n i)) :=
  ((Small.const X 64).mul p.dsmall).mono fun i =>
    (s_upper (by have := p.four i; omega : 2 ≤ 2*n i)).le

theorem cardinal : P X (fun i => q (2*n i)) := p.radix.nmul p.radix

theorem qsmall : Small X (fun i => q (2*n i)) := p.ssmall.mul p.ssmall

theorem order : P X (fun i => BinarySecant.Parameters.order (2*n i) (q (2*n i))) :=
  let t := (P.const X 4).nmul p.d
  t.nmul ((p.cardinal.ndiv t).nadd (P.const X 1))

theorem order_small : Small X (fun i => BinarySecant.Parameters.order (2*n i) (q (2*n i))) :=
  ((Small.const X 2).mul p.qsmall).mono fun i =>
    BinarySecant.Parameters.order_le_twice (size_input (p.four i))

theorem input_card : P X (fun i => 2^n i) := (P.const X 2).npow p.degree p.small

theorem input_order : P X (fun i => 2^n i - 1) := p.input_card.nsub (P.const X 1)

theorem ambient_card : P X (fun i => q (2*n i)^(2*n i)) :=
  p.cardinal.npow p.d p.dsmall

theorem ambient_order : P X (fun i => q (2*n i)^(2*n i)-1) :=
  p.ambient_card.nsub (P.const X 1)

theorem ambient_bits : P X (fun i => (q (2*n i)).log2*(2*n i)) :=
  p.cardinal.log2.nmul p.d

theorem ambient_bits_small : Small X (fun i => (q (2*n i)).log2*(2*n i)) :=
  p.cardinal.small_log2.mul p.dsmall

end Params

namespace Request

theorem degree : P word Request.n := (P.input word).left

theorem modulus : P word Request.cs := (P.input word).right.left

theorem base : P word Request.xs := (P.input word).right.right.left

theorem target : P word Request.ys := (P.input word).right.right.right

end Request

namespace Task

theorem degree : P word Task.n := Request.degree.reindex raw

theorem modulus : P word (fun i => i.M.cs) := Request.modulus.reindex raw

theorem base : P word (fun i => i.raw.xs) := Request.base.reindex raw

theorem target : P word (fun i => i.raw.ys) := Request.target.reindex raw

theorem small : Small word Task.n := (Small.width word).mono fun i => i.width.1

theorem params (p : Task → Prop) (h : ∀ i, p i → 4 ≤ i.n) :
    Params (fun i : Subtype p => i.val.word) (fun i => i.val.n) :=
  ⟨degree.restrict p,small.pull (.reindex _ Subtype.val),fun i => h i.val i.property⟩

theorem large_params : Params largeWord (fun i => i.val.n) :=
  params _ (fun _ h => h.1)

theorem smooth_params : Params smoothWord (fun i => i.val.n) :=
  params _ (fun _ h => h.1)

end Task
end BinaryPT
