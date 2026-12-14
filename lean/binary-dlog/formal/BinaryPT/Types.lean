import BinaryPT.Syntax

/-! The input space is an arbitrary indexed family of trees. Data types can
depend on the index. Their encoders need no implementation if their use is
confined to proofs. A program realizing an output has to compute its code. -/
namespace BinaryPT

class Pack (A : Type) where
  encode : A → Tree

export Pack (encode)

class FaithfulPack (A : Type) [Pack A] : Prop where
  inj : Function.Injective (encode (A := A))

instance : Pack Tree := ⟨id⟩
instance : Pack ℕ := ⟨Tree.num⟩
instance : Pack Bool := ⟨fun b => Tree.num b.toNat⟩
instance : Pack Unit := ⟨fun _ => Tree.num 0⟩
instance : Pack ℤ := ⟨fun z => .pair (.num (decide (z < 0)).toNat) (.num z.natAbs)⟩
instance {n : ℕ} : Pack (Fin n) := ⟨fun u => .num u.val⟩
instance {n : ℕ} : Pack (ZMod n) := ⟨fun u => .num u.val⟩

variable {A B : Type}

instance [Pack A] [Pack B] : Pack (A × B) :=
  ⟨fun p => .pair (encode p.1) (encode p.2)⟩

instance [Pack A] : Pack (Option A) :=
  ⟨fun o => match o with
    | none => .num 0
    | some a => .pair (encode a) (.num 0)⟩

instance [Pack A] [Pack B] : Pack (A ⊕ B) :=
  ⟨fun o => match o with
    | .inl a => .pair (.num 0) (encode a)
    | .inr b => .pair (.num 1) (encode b)⟩

def listCode [Pack A] : List A → Tree
  | [] => .num 0
  | a :: xs => .pair (encode a) (listCode xs)
instance [Pack A] : Pack (List A) := ⟨listCode⟩

instance [Pack A] {p : A → Prop} : Pack (Subtype p) := ⟨fun x => encode x.val⟩

@[simp] theorem encode_tree (a : Tree) : encode a = a := rfl
@[simp] theorem encode_nat (a : ℕ) : encode a = .num a := rfl
@[simp] theorem encode_bool (a : Bool) : encode a = .num a.toNat := rfl
@[simp] theorem encode_prod [Pack A] [Pack B] (a : A) (b : B) :
    encode (a,b) = .pair (encode a) (encode b) := rfl
@[simp] theorem encode_nil [Pack A] : encode ([] : List A) = .num 0 := rfl
@[simp] theorem encode_cons [Pack A] (a : A) (as : List A) :
    encode (a :: as) = .pair (encode a) (encode as) := rfl
@[simp] theorem encode_none [Pack A] : encode (none : Option A) = .num 0 := rfl
@[simp] theorem encode_some [Pack A] (a : A) :
    encode (some a) = .pair (encode a) (.num 0) := rfl
@[simp] theorem encode_inl [Pack A] [Pack B] (a : A) :
    encode (Sum.inl a : A ⊕ B) = .pair (.num 0) (encode a) := rfl
@[simp] theorem encode_inr [Pack A] [Pack B] (b : B) :
    encode (Sum.inr b : A ⊕ B) = .pair (.num 1) (encode b) := rfl
@[simp] theorem encode_fin {n : ℕ} (u : Fin n) : encode u = .num u.val := rfl
@[simp] theorem encode_zmod {n : ℕ} (u : ZMod n) : encode u = .num u.val := rfl
@[simp] theorem encode_subtype [Pack A] {p : A → Prop} (u : Subtype p) :
    encode u = encode u.val := rfl

variable {I J : Type}

/-- A numerical, as opposed to bit-length, polynomial bound. -/
def Small (X : I → Tree) (t : I → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, t i ≤ ((X i).width + 2)^k

/-- A single uniform program with all intermediate widths and loop counts
bounded by a single polynomial of the initial tree's binary width. -/
def P (X : I → Tree) {A : I → Type} [∀ i, Pack (A i)] (v : ∀ i, A i) : Prop :=
  ∃ p : Prog, ∃ k : ℕ, ∀ i, Run (((X i).width + 2)^k) p (X i) (encode (v i))

/-- A reindexing where the old input can be computed from the new one. -/
def Sub (X : I → Tree) (Y : J → Tree) (σ : J → I) : Prop :=
  P Y (fun j => X (σ j))

/-- A polynomial width bound on every value of a varying type. -/
def Bounded (X : I → Tree) (A : I → Type) [∀ i, Pack (A i)] : Prop :=
  ∃ k : ℕ, ∀ i (x : A i), (encode x).width ≤ ((X i).width + 2)^k

/-- Functional interfaces are used for algebraic operations and for
querying polynomially many entries. No table of an exponential domain
has to be built. -/
def PF (X : I → Tree) {A B : I → Type} [∀ i, Pack (A i)] [∀ i, Pack (B i)]
    (f : ∀ i, A i → B i) : Prop :=
  ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
    ∀ {x : ∀ j, A (σ j)}, P Y x → P Y (fun j => f (σ j) (x j))

def PF₂ (X : I → Tree) {A B C : I → Type}
    [∀ i, Pack (A i)] [∀ i, Pack (B i)] [∀ i, Pack (C i)]
    (f : ∀ i, A i → B i → C i) : Prop :=
  ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
    ∀ {x : ∀ j, A (σ j)} {y : ∀ j, B (σ j)}, P Y x → P Y y →
      P Y (fun j => f (σ j) (x j) (y j))

end BinaryPT

