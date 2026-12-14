import BinaryPT.Nat
import BinaryPT.Pack

/-!
# Lowering arithmetic to a fixed set of operations

These programs are only allowed the four elementary operations on
binary words, along with the structural operations on trees. The
budget parameter is external to the program. It allows the cost of a
large power to be estimated relative to its output as well as its input.
-/

namespace BinaryPT

inductive Wire : Prim → Prop where
  | copy : Wire .copy
  | lit (t : Tree) : Wire (.lit t)
  | left : Wire .left
  | right : Wire .right
  | isPair : Wire .isPair
  | eq : Wire .eq
  | width : Wire .width
  | add : Wire (.op .add)
  | sub : Wire (.op .sub)
  | lt : Wire (.op .lt)
  | le : Wire (.op .le)

inductive Verified : Prog → Prop where
  | prim {p : Prim} : Wire p → Verified (.prim p)
  | pair {p q : Prog} : Verified p → Verified q → Verified (.pair p q)
  | seq {p q : Prog} : Verified p → Verified q → Verified (.seq p q)
  | branch {c p q : Prog} : Verified c → Verified p → Verified q → Verified (.branch c p q)
  | loop {c p q : Prog} : Verified c → Verified p → Verified q → Verified (.loop c p q)

variable {I J : Type}

def BP (B X : I → Tree) {A : I → Type} [∀ i, Pack (A i)] (x : ∀ i, A i) : Prop :=
  ∃ p : Prog, ∃ k : ℕ, Verified p ∧
    ∀ i, Run (((B i).width + 2)^k) p (X i) (encode (x i))

def BSub (B X : I → Tree) (Y : J → Tree) (σ : J → I) :=
  BP (fun j => B (σ j)) Y (fun j => X (σ j))

variable {B X : I → Tree} {Y : J → Tree} {σ : J → I}
  {A D : I → Type} [∀ i, Pack (A i)] [∀ i, Pack (D i)]
  {x : ∀ i, A i} {y : ∀ i, D i}

theorem Run.in_width {b : ℕ} {p : Prog} {u v : Tree} (h : Run b p u v) : u.width ≤ b := by
  induction h with
  | prim _ hu _ => exact hu
  | pair _ _ _ hu _ => exact hu
  | seq _ _ hu _ => exact hu
  | yes _ _ hu _ => exact hu
  | no _ _ hu _ => exact hu
  | loop _ _ _ _ _ hu _ _ => exact hu

theorem Small.reindex {t : I → ℕ} (h : Small B t) (σ : J → I) :
    Small (fun j => B (σ j)) (fun j => t (σ j)) := h.pull (.reindex B σ)

theorem BP.base (h : BP B X x) : Small B (fun i => (X i).width) := by
  obtain ⟨p,k,_,hp⟩ := h
  exact ⟨k,fun i => (hp i).in_width⟩

theorem BP.width (h : BP B X x) : Small B (fun i => (encode (x i)).width) := by
  obtain ⟨p,k,_,hp⟩ := h
  exact ⟨k,fun i => (hp i).out⟩

theorem BP.bitSize {n : I → ℕ} (h : BP B X n) : Small B (fun i => (n i).size) :=
  h.width.mono fun _ => Nat.le_add_right _ _

theorem BP.raw (h : BP B X x) : BP B X (fun i => encode (x i)) := h

theorem BP.of_raw (h : BP B X (fun i => encode (x i))) : BP B X x := h

theorem BP.of_encode (h : BP B X x) (he : ∀ i, encode (x i) = encode (y i)) : BP B X y := by
  obtain ⟨p,k,v,hp⟩ := h
  exact ⟨p,k,v,fun i => by rw [← he i]; exact hp i⟩

theorem BP.congr {z : ∀ i, A i} (h : BP B X x) (he : ∀ i, x i = z i) : BP B X z :=
  (funext he : x = z) ▸ h

theorem BP.input (hX : Small B (fun i => (X i).width)) : BP B X X := by
  obtain ⟨k,hk⟩ := hX
  exact ⟨.prim .copy,k,.prim .copy,fun i => .prim _ (hk i) (hk i)⟩

theorem BP.const {α : Type} [Pack α] (hX : Small B (fun i => (X i).width)) (a : α) :
    BP B X (fun _ => a) := by
  obtain ⟨k,hk⟩ := hX.max (Small.const B (encode a).width)
  exact ⟨.prim (.lit (encode a)), k, .prim (.lit _), fun i =>
    .prim _ ((le_max_left _ _).trans (hk i)) ((le_max_right _ _).trans (hk i))⟩

theorem BSub.data (h : BSub B X Y σ) : BP (fun j => B (σ j)) Y (fun j => X (σ j)) := h

theorem BP.pull (hx : BP B X x) (h : BSub B X Y σ) :
    BP (fun j => B (σ j)) Y (fun j => x (σ j)) := by
  obtain ⟨p,k,v,hp⟩ := hx
  obtain ⟨a,b,w,ha⟩ := h
  exact ⟨.seq a p, max b k, .seq w v, fun j =>
    .seq ((ha j).mono (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      ((hp (σ j)).mono (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))⟩

theorem BP.reindex (h : BP B X x) (σ : J → I) :
    BP (fun j => B (σ j)) (fun j => X (σ j)) (fun j => x (σ j)) := by
  obtain ⟨p,k,v,hp⟩ := h
  exact ⟨p,k,v,fun j => hp (σ j)⟩

theorem BP.restrict (hx : BP B X x) (p : I → Prop) :
    BP (fun i : Subtype p => B i.1) (fun i => X i.1) (fun i => x i.1) := hx.reindex Subtype.val

theorem BP.prim (h : BP B X x) {p : Prim} (hw : Wire p)
    (hb : Small B (fun i => (p.act (encode (x i))).width)) :
    BP B X (fun i => p.act (encode (x i))) := by
  obtain ⟨q,k,v,hq⟩ := h
  obtain ⟨d,hd⟩ := ((Small.width B).cap k).max hb
  refine ⟨.seq q (.prim p), d, .seq v (.prim hw), fun i => ?_⟩
  have hl := (le_max_left _ _).trans (hd i)
  exact .seq ((hq i).mono hl) (.prim p ((hq i).out.trans hl)
    ((le_max_right _ _).trans (hd i)))

theorem BP.treePair {u v : I → Tree} (h : BP B X u) (g : BP B X v) :
    BP B X (fun i => Tree.pair (u i) (v i)) := by
  obtain ⟨p,a,vp,hp⟩ := h
  obtain ⟨q,b,vq,hq⟩ := g
  obtain ⟨k,hk⟩ := ((((Small.width B).cap a).add ((Small.width B).cap b)).add (Small.const B 1))
  refine ⟨.pair p q, k, .pair vp vq, fun i => ?_⟩
  have hl := hk i
  dsimp only at hl
  have h1 := (hp i).out
  have h2 := (hq i).out
  simp only [encode_tree] at h1 h2
  exact .pair ((hp i).mono (by omega)) ((hq i).mono (by omega))
    (by simp only [Tree.width]; omega)

theorem BP.pair (h : BP B X x) (g : BP B X y) :
    BP B X (fun i => (x i,y i)) := h.raw.treePair g.raw


theorem BP.left {u : I → Tree} (h : BP B X u) : BP B X (fun i => (u i).left) := by
  apply h.prim .left
  apply (h.width.add (Small.const B 1)).mono
  intro i
  cases he : u i <;> simp [Tree.left, Tree.width, Prim.act]
  omega

theorem BP.right {u : I → Tree} (h : BP B X u) : BP B X (fun i => (u i).right) := by
  apply h.prim .right
  apply (h.width.add (Small.const B 1)).mono
  intro i
  cases he : u i <;> simp [Tree.right, Tree.width, Prim.act]
  omega

theorem BP.fst {v : ∀ i, A i × D i} (h : BP B X v) : BP B X (fun i => (v i).1) :=
  h.raw.left

theorem BP.snd {v : ∀ i, A i × D i} (h : BP B X v) : BP B X (fun i => (v i).2) :=
  h.raw.right

theorem BP.isPair {v : I → Tree} (h : BP B X v) : BP B X (fun i => (v i).isPair) := by
  apply BP.of_raw
  apply h.prim .isPair
  apply (Small.const B 2).mono
  intro i
  change ((v i).isPair.toNat.size + 1) ≤ 2
  cases (v i).isPair <;> decide

theorem BP.widthCode (h : BP B X x) : BP B X (fun i => (encode (x i)).width) := by
  apply BP.of_raw
  apply h.prim .width
  apply (h.width.add (Small.const B 1)).mono
  intro i
  exact Nat.add_le_add (Nat.size_le.mpr Nat.lt_two_pow_self) le_rfl


theorem BP.branch {b : I → Bool} (hb : BP B X b)
    (ht : BP (fun i : {i // b i = true} => B i.1) (fun i => X i.1) (fun i => x i.1))
    (hf : BP (fun i : {i // b i = false} => B i.1) (fun i => X i.1) (fun i => x i.1)) :
    BP B X x := by
  obtain ⟨p, a, vp, hp⟩ := hb
  obtain ⟨q, c, vq, hq⟩ := ht
  obtain ⟨r, d, vr, hr⟩ := hf
  refine ⟨.branch p q r,a+c+d,.branch vp vq vr,fun i => ?_⟩
  have lift {e : ℕ} (he : e ≤ a+c+d) : ((B i).width + 2)^e ≤ ((B i).width + 2)^(a+c+d) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) he
  have h := (hp i).mono (lift (by omega))
  cases hi : b i with
  | false =>
    rw [hi] at h
    exact .no h ((hr ⟨i,hi⟩).mono (lift (by omega)))
  | true =>
    rw [hi] at h
    exact .yes h ((hq ⟨i,hi⟩).mono (lift (by omega)))

variable {b c : I → Bool} {z : ∀ i, A i}

theorem BP.bite (hb : BP B X b) (hx : BP B X x) (hz : BP B X z) :
    BP B X (fun i => if b i then x i else z i) := by
  apply hb.branch
  · exact (hx.restrict _).congr fun i => (if_pos i.2).symm
  · exact (hz.restrict _).congr fun i => (if_neg (by simp [i.2])).symm

theorem BP.ite {p : I → Prop} [∀ i, Decidable (p i)]
    (hp : BP B X (fun i => decide (p i))) (hx : BP B X x) (hz : BP B X z) :
    BP B X (fun i => if p i then x i else z i) :=
  (hp.bite hx hz).congr fun i => by simp

theorem BP.eq [∀ i, FaithfulPack (A i)] [∀ i, DecidableEq (A i)]
    (hx : BP B X x) (hz : BP B X z) : BP B X (fun i => decide (x i = z i)) := by
  have hh : BP B X (fun i => decide (encode (x i) = encode (z i))) := by
    apply BP.of_raw
    apply (hx.pair hz).prim .eq
    apply (Small.const B 2).mono
    intro i
    change (decide (encode (x i) = encode (z i))).toNat.size + 1 ≤ 2
    cases decide (encode (x i) = encode (z i)) <;> decide
  exact hh.congr fun i => by simp [FaithfulPack.inj.eq_iff]

theorem BP.bnot (hb : BP B X b) : BP B X (fun i => !(b i)) :=
  (hb.bite (BP.const hb.base false) (BP.const hb.base true)).congr fun i => by cases b i <;> rfl

theorem BP.band (hb : BP B X b) (hc : BP B X c) : BP B X (fun i => b i && c i) :=
  (hb.bite hc (BP.const hb.base false)).congr fun i => by cases b i <;> rfl

theorem BP.bor (hb : BP B X b) (hc : BP B X c) : BP B X (fun i => b i || c i) :=
  (hb.bite (BP.const hb.base true) hc).congr fun i => by cases b i <;> rfl


variable {u v : I → ℕ}

theorem BP.nwire {op : Op} (hw : Wire (.op op)) (hu : BP B X u) (hv : BP B X v)
    (hn : op ≠ .pow) : BP B X (fun i => op.act (u i) (v i)) :=
  (hu.pair hv).prim hw ((op.small_size hu.bitSize hv.bitSize (fun h =>
    (hn h).elim)).add (Small.const B 1))

theorem BP.nadd (hu : BP B X u) (hv : BP B X v) : BP B X (fun i => u i + v i) :=
  nwire .add hu hv (by intro h; cases h)

theorem BP.nsub (hu : BP B X u) (hv : BP B X v) : BP B X (fun i => u i - v i) :=
  nwire .sub hu hv (by intro h; cases h)

theorem BP.nlt (hu : BP B X u) (hv : BP B X v) : BP B X (fun i => decide (u i < v i)) :=
  nwire .lt hu hv (by intro h; cases h)

theorem BP.nle (hu : BP B X u) (hv : BP B X v) : BP B X (fun i => decide (u i ≤ v i)) :=
  nwire .le hu hv (by intro h; cases h)

theorem BP.size (hu : BP B X u) : BP B X (fun i => (u i).size) :=
  (hu.widthCode.nsub (BP.const hu.base 1)).congr fun _ => Nat.add_sub_cancel _ _

theorem BP.log2 (hu : BP B X u) : BP B X (fun i => (u i).log2) := by
  apply (hu.size.nsub (BP.const hu.base 1)).congr
  intro i
  by_cases he : u i = 0
  · rw [he]; rfl
  have h₁ := Nat.lt_size.mpr (Nat.log2_self_le he)
  have h₂ := Nat.size_le.mpr (Nat.lt_log2_self (n := u i))
  omega

end BinaryPT

