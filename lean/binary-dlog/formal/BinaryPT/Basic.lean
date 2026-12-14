import BinaryPT.Small

/-! Primitive closure and change of input for uniform computations. -/
namespace BinaryPT

variable {I J K : Type} {X : I → Tree} {Y : J → Tree} {Z : K → Tree}
  {σ : J → I} {τ : K → J}
  {A B : I → Type} [∀ i, Pack (A i)] [∀ i, Pack (B i)]
  {x : ∀ i, A i} {y : ∀ i, B i}

theorem P.width (h : P X x) : Small X (fun i => (encode (x i)).width) := by
  obtain ⟨p,k,hp⟩ := h
  exact ⟨k,fun i => (hp i).out⟩

theorem P.bitSize {n : I → ℕ} (h : P X n) : Small X (fun i => (n i).size) :=
  h.width.mono fun _ => Nat.le_add_right _ _

theorem P.raw (h : P X x) : P X (fun i => encode (x i)) := h

theorem P.of_raw (h : P X (fun i => encode (x i))) : P X x := h

theorem P.of_encode (h : P X x) (he : ∀ i, encode (x i) = encode (y i)) : P X y := by
  obtain ⟨p,k,hp⟩ := h
  exact ⟨p,k,fun i => by rw [← he i]; exact hp i⟩

theorem P.congr {z : ∀ i, A i} (h : P X x) (he : ∀ i, x i = z i) : P X z :=
  (funext he : x = z) ▸ h

theorem P.input (X : I → Tree) : P X X :=
  ⟨.prim .copy,1,fun _ => .prim _ (by rw [pow_one]; omega) (by rw [pow_one]; exact Nat.le_add_right _ _)⟩

theorem P.const {α : Type} [Pack α] (X : I → Tree) (a : α) : P X (fun _ => a) := by
  obtain ⟨k,hk⟩ := (Small.width X).max (Small.const X (encode a).width)
  exact ⟨.prim (.lit (encode a)), k, fun i =>
    .prim _ ((le_max_left _ _).trans (hk i)) ((le_max_right _ _).trans (hk i))⟩

theorem Sub.self (X : I → Tree) : Sub X X id := P.input X

theorem Sub.data (h : Sub X Y σ) : P Y (fun j => X (σ j)) := h

theorem Small.pull {v : I → ℕ} (hv : Small X v) (h : Sub X Y σ) :
    Small Y (fun j => v (σ j)) := by
  obtain ⟨k,hk⟩ := hv
  exact (h.data.width.cap k).mono fun j => hk (σ j)

theorem Bounded.pull (hb : Bounded X A) (h : Sub X Y σ) : Bounded Y (fun j => A (σ j)) := by
  obtain ⟨k,hk⟩ := hb
  obtain ⟨d,hd⟩ := h.data.width.cap k
  exact ⟨d, fun j a => (hk (σ j) a).trans (hd j)⟩

theorem Bounded.apply (hb : Bounded X A) (v : ∀ i, A i) :
    Small X (fun i => (encode (v i)).width) := by
  obtain ⟨k,hk⟩ := hb
  exact ⟨k,fun i => hk i (v i)⟩

theorem P.pull (hx : P X x) (h : Sub X Y σ) : P Y (fun j => x (σ j)) := by
  obtain ⟨p,k,hp⟩ := hx
  have hs := h.data.width.cap k
  obtain ⟨a,b,ha⟩ := h.data
  obtain ⟨d,hd⟩ := (((Small.width Y).cap b).max hs)
  exact ⟨.seq a p, d, fun j => .seq ((ha j).mono ((le_max_left _ _).trans (hd j)))
    ((hp (σ j)).mono ((le_max_right _ _).trans (hd j)))⟩

theorem Sub.trans (h : Sub X Y σ) (h' : Sub Y Z τ) : Sub X Z (fun k => σ (τ k)) :=
  h.data.pull h'

theorem Sub.reindex (X : I → Tree) (σ : J → I) : Sub X (fun j => X (σ j)) σ :=
  P.input _

theorem P.reindex (hx : P X x) (σ : J → I) :
    P (fun j => X (σ j)) (fun j => x (σ j)) := hx.pull (.reindex X σ)

theorem P.restrict (hx : P X x) (p : I → Prop) :
    P (fun i : Subtype p => X i.1) (fun i => x i.1) := hx.reindex Subtype.val

theorem P.prim (h : P X x) (p : Prim)
    (hb : Small X (fun i => (p.act (encode (x i))).width)) :
    P X (fun i => p.act (encode (x i))) := by
  obtain ⟨q,k,hq⟩ := h
  obtain ⟨d,hd⟩ := ((Small.width X).cap k).max hb
  refine ⟨.seq q (.prim p), d, fun i => ?_⟩
  have hl := (le_max_left _ _).trans (hd i)
  exact .seq ((hq i).mono hl) (.prim p ((hq i).out.trans hl)
    ((le_max_right _ _).trans (hd i)))

theorem P.treePair {u v : I → Tree} (h : P X u) (g : P X v) :
    P X (fun i => Tree.pair (u i) (v i)) := by
  obtain ⟨p,a,hp⟩ := h
  obtain ⟨q,b,hq⟩ := g
  obtain ⟨k,hk⟩ := ((((Small.width X).cap a).add ((Small.width X).cap b)).add (Small.const X 1))
  refine ⟨.pair p q, k, fun i => ?_⟩
  have hl := hk i
  dsimp only at hl
  have h1 := (hp i).out
  have h2 := (hq i).out
  simp only [encode_tree] at h1 h2
  exact .pair ((hp i).mono (by omega)) ((hq i).mono (by omega))
    (by simp only [Tree.width]; omega)

theorem P.pair (h : P X x) (g : P X y) : P X (fun i => (x i,y i)) := h.raw.treePair g.raw

theorem P.left {u : I → Tree} (h : P X u) : P X (fun i => (u i).left) := by
  apply h.prim .left
  apply (h.width.add (Small.const X 1)).mono
  intro i
  cases he : u i <;> simp [Tree.left, Tree.width, Prim.act]
  omega

theorem P.right {u : I → Tree} (h : P X u) : P X (fun i => (u i).right) := by
  apply h.prim .right
  apply (h.width.add (Small.const X 1)).mono
  intro i
  cases he : u i <;> simp [Tree.right, Tree.width, Prim.act]
  omega

theorem P.fst {v : ∀ i, A i × B i} (h : P X v) : P X (fun i => (v i).1) :=
  h.raw.left

theorem P.snd {v : ∀ i, A i × B i} (h : P X v) : P X (fun i => (v i).2) :=
  h.raw.right

theorem P.isPair {v : I → Tree} (h : P X v) : P X (fun i => (v i).isPair) := by
  apply P.of_raw
  apply h.prim .isPair
  apply (Small.const X 2).mono
  intro i
  change ((v i).isPair.toNat.size + 1) ≤ 2
  cases (v i).isPair <;> decide

theorem P.nat_op (op : Op) {a b : I → ℕ} (ha : P X a) (hb : P X b)
    (hs : Small X (fun i => (op.act (a i) (b i)).size)) :
    P X (fun i => op.act (a i) (b i)) :=
  (ha.pair hb).prim (.op op) (hs.add (Small.const X 1))

theorem P.widthCode (h : P X x) : P X (fun i => (encode (x i)).width) := by
  apply P.of_raw
  apply h.prim .width
  apply (h.width.add (Small.const X 1)).mono
  intro i
  exact Nat.add_le_add (Nat.size_le.mpr Nat.lt_two_pow_self) le_rfl



theorem Sub.restrict (X : I → Tree) (p : I → Prop) :
    Sub X (fun i : Subtype p => X i.1) Subtype.val := .reindex X _

theorem P.branch {b : I → Bool} (hb : P X b)
    (ht : P (fun i : {i // b i = true} => X i.1) (fun i => x i.1))
    (hf : P (fun i : {i // b i = false} => X i.1) (fun i => x i.1)) :
    P X x := by
  obtain ⟨p, a, hp⟩ := hb
  obtain ⟨q, c, hq⟩ := ht
  obtain ⟨r, d, hr⟩ := hf
  refine ⟨.branch p q r,a+c+d,fun i => ?_⟩
  have lift {e : ℕ} (he : e ≤ a+c+d) : ((X i).width + 2)^e ≤ ((X i).width + 2)^(a+c+d) :=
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

theorem P.bite (hb : P X b) (hx : P X x) (hz : P X z) :
    P X (fun i => if b i then x i else z i) := by
  apply hb.branch
  · exact (hx.restrict _).congr fun i => (if_pos i.2).symm
  · exact (hz.restrict _).congr fun i => (if_neg (by simp [i.2])).symm

theorem P.ite {p : I → Prop} [∀ i, Decidable (p i)]
    (hp : P X (fun i => decide (p i))) (hx : P X x) (hz : P X z) :
    P X (fun i => if p i then x i else z i) :=
  (hp.bite hx hz).congr fun i => by simp

theorem P.eq [∀ i, FaithfulPack (A i)] [∀ i, DecidableEq (A i)]
    (hx : P X x) (hz : P X z) : P X (fun i => decide (x i = z i)) := by
  have hh : P X (fun i => decide (encode (x i) = encode (z i))) := by
    apply P.of_raw
    apply (hx.pair hz).prim .eq
    apply (Small.const X 2).mono
    intro i
    change (decide (encode (x i) = encode (z i))).toNat.size + 1 ≤ 2
    cases decide (encode (x i) = encode (z i)) <;> decide
  exact hh.congr fun i => by simp [FaithfulPack.inj.eq_iff]

theorem P.bnot (hb : P X b) : P X (fun i => !(b i)) :=
  (hb.bite (P.const X false) (P.const X true)).congr fun i => by cases b i <;> rfl

theorem P.band (hb : P X b) (hc : P X c) : P X (fun i => b i && c i) :=
  (hb.bite hc (P.const X false)).congr fun i => by cases b i <;> rfl

theorem P.bor (hb : P X b) (hc : P X c) : P X (fun i => b i || c i) :=
  (hb.bite (P.const X true) hc).congr fun i => by cases b i <;> rfl

variable {C : I → Type} [∀ i, Pack (C i)] {f : ∀ i, A i → B i}
  {g : ∀ i, A i → B i → C i}

theorem PF.pull (hf : PF X f) (h : Sub X Y σ) :
    PF Y (fun j => f (σ j)) :=
  fun {_ _ _} h' {_} hx => hf (h.trans h') hx

theorem PF₂.pull (hg : PF₂ X g) (h : Sub X Y σ) :
    PF₂ Y (fun j => g (σ j)) :=
  fun {_ _ _} h' {_ _} hx hy => hg (h.trans h') hx hy

theorem PF.apply (hf : PF X f) (hx : P X x) : P X (fun i => f i (x i)) :=
  hf (.self X) hx

theorem PF₂.apply (hg : PF₂ X g) (hx : P X x) (hy : P X y) :
    P X (fun i => g i (x i) (y i)) := hg (.self X) hx hy

end BinaryPT

