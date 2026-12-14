import BinaryHecke.KummerRadical
import BinaryHecke.KummerBridge

/-!
# Geometric hypotheses for the Kummer readout

The local input is stated for roots of rational functions, independently
of the representation and its first variations. The finite-field
logarithm, the choice of a Kummer representative, and the removal of
the other closed points in the product are proved here.
-/

noncomputable section

namespace BinaryHecke.KummerRadical

variable {r q m : ℕ}

section Finite

variable {K H : Type*} [Field K] [Fintype K] [CommGroup H]

theorem zeta_pow {ζ : ZMod r → H} (hz : ∀ x y, ζ (x+y) = ζ x * ζ y)
    (x : ZMod r) (n : ℕ) : ζ ((n : ZMod r)*x) = (ζ x)^n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, character_zero hz, pow_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hz, ih, pow_succ]

theorem zeta_nat {ζ : ZMod r → H} (hz : ∀ x y, ζ (x+y) = ζ x * ζ y)
    (n : ℕ) : ζ (n : ZMod r) = (ζ 1)^n := by
  simpa only [mul_one] using zeta_pow hz 1 n

omit [Fintype K] in
theorem zeta_order [NeZero r] {ζ : ZMod r → Kˣ}
    (hi : Function.Injective ζ) (hz : ∀ x y, ζ (x+y) = ζ x * ζ y) :
    orderOf (ζ 1).val = r := by
  rw [orderOf_units, orderOf_eq_iff (Nat.pos_of_ne_zero (NeZero.ne r))]
  refine ⟨character_pow hz _, fun n hn hn' he => ?_⟩
  rw [← zeta_nat hz, ← character_zero hz] at he
  exact (Nat.not_dvd_of_pos_of_lt hn' hn) ((ZMod.natCast_eq_zero_iff _ _).mp (hi he))

/-- The tame generator specifies the primitive root. The logarithm is
constructed for this prescribed root, so no change of generator at
inertia is required. -/
theorem finite_log [NeZero r] {ζ : ZMod r → Kˣ}
    (hi : Function.Injective ζ) (hz : ∀ x y, ζ (x+y) = ζ x * ζ y)
    {M : ℕ} (hK : Fintype.card K - 1 = M) (hd : r ∣ M) :
    ∃ L : Kˣ → ZMod r, (∀ x y, L (x*y) = L x + L y) ∧ Function.Surjective L ∧
      ∀ x, ζ (L x) = x^(M/r) := by
  classical
  have hm : 0 < M := by rw [← hK]; exact Nat.sub_pos_of_lt Fintype.one_lt_card
  have hζ : IsPrimitiveRoot (ζ 1).val r := IsPrimitiveRoot.iff_orderOf.mpr (zeta_order hi hz)
  have ex (x : Kˣ) : ∃ t : ZMod r, ζ t = x^(M/r) := by
    have hx : (x.val^(M/r))^r = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hd, ← hK, FiniteField.pow_card_sub_one_eq_one _ x.ne_zero]
    obtain ⟨n,_,he⟩ := hζ.eq_pow_of_pow_eq_one hx
    refine ⟨n, Units.ext ?_⟩
    rw [zeta_nat hz, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, he]
  choose L hL using ex
  refine ⟨L, ?_, ?_, hL⟩
  · intro x y
    exact hi (by rw [hz, hL, hL, hL, mul_pow])
  · obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
    have hg' : orderOf g.val = M := by
      rw [orderOf_units, hg, Nat.card_units, Nat.card_eq_fintype_card, hK]
    have hp : IsPrimitiveRoot (g.val^(M/r)) r := by
      rw [IsPrimitiveRoot.iff_orderOf, ← hg']
      exact orderOf_pow_orderOf_div (by rw [hg']; exact hm.ne') (by rw [hg']; exact hd)
    intro t
    have ht : (ζ t).val^r = 1 := by
      rw [← Units.val_pow_eq_pow_val, character_pow hz, Units.val_one]
    obtain ⟨n,_,he⟩ := hp.eq_pow_of_pow_eq_one ht
    refine ⟨g^n, hi ?_⟩
    rw [hL, pow_right_comm]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, he])

/-- Norm factors from all other closed points contribute an r-th power.
The exponents may be negative. -/
theorem power_tail {I : Type*} (mult : ℕ → ℤ) (h : ∀ j, (r:ℤ) ∣ mult j)
    (vals : I → ℕ → H) (l : ℕ) :
    ∃ tail : I → H, ∀ i, (∏ j ∈ Finset.range l, vals i j ^ (mult j)) = tail i ^ r := by
  choose n hn using h
  refine ⟨fun i => ∏ j ∈ Finset.range l, vals i j ^ (n j), fun i => ?_⟩
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hn, mul_comm, zpow_mul, zpow_natCast]

end Finite

section Geometry

open GaloisBound Cocycle

variable {F Ω K E B G : Type*} [Field F] [Field Ω] [Algebra F Ω]
  [Field K] [AddCommGroup E] [Group B] [Group G] [TopologicalSpace G]
  [MulDistribMulAction G Ωˣ]

/-- A root w with w^r rational on the extended cover. The integers
p and n are the orders of this rational function at the two orbits.
They are used both in the action on a radical and in the Weil product.
The action on the transforms of the root records the permutation of
the points by translation and inverse arithmetic Frobenius.

At the remaining places the entries of `norm` are residue norms of the
test functions, and `mult` records the corresponding orders. -/
structure LocalValues (ζ : ZMod r → Ωˣ) (h s : G) (zp zn : ℕ → G)
    (w : Ωˣ) (embed : Kˣ →* Ωˣ) (q m : ℕ)
    (frob : E → G) (test : {x : E // x ≠ 0} → Kˣ) where
  p : ℕ → ℤ
  n : ℕ → ℤ
  pos : ∀ j, zp j • w = ζ (p j) * w
  neg : ∀ j, zn j • w = ζ (n j) * w
  pos_h : ∀ j, zp j • h • w = ζ (p (j+1)) * (h • w)
  neg_h : ∀ j, zn j • h • w = ζ (n (j+1)) * (h • w)
  neg_s : ∀ j, zn j • s • w = ζ (n (j+2)) * (s • w)
  a : E → Kˣ
  ev : E → Ωˣ → Ωˣ
  root : ∀ U, (ev U w)^r = embed (a U)
  roots_of_unity : ∀ U x, ev U (ζ x * w) = ζ x * ev U w
  arithmetic : ∀ U, ev U (((frob U)^(2*m)) • w) = (ev U w)^(q^(2*m))
  other : {x : E // x ≠ 0} → ℕ → Kˣ
  l : ℕ
  mult : ℕ → ℤ
  norm : {x : E // x ≠ 0} → ℕ → Kˣ
  unramified : ∀ j, (r:ℤ) ∣ mult j
  weil : ∀ x : {x : E // x ≠ 0},
    a x.val * a (-x.val) / a 0 ^ 2 =
      (∏ j ∈ Finset.range (2*m), ((test x)^(q^j))^(p j) * (other x j)^(n j)) *
      (∏ j ∈ Finset.range l, (norm x j)^(mult j))

/-- Geometric data on the cover with its two sets of marked points.
The field F is the function field of the cover after extending the
constants to K. The kernel of π is identified with Gal(Ω/F).

The last field is the local input. Multiply w by a rational function
c to make w^r regular and nonzero at the required points. Supply the
valuation action, specialization rules and Weil identity for this
adjusted radical. This statement quantifies only over field elements.
No Hecke derivative, Galois cocycle or logarithm occurs in it. -/
structure Geometry (π : G →* B) (ρ : G →* (M (ZMod r))ˣ) (z : G) (q m : ℕ)
    (test : {x : E // x ≠ 0} → Kˣ)
    (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω] [MulDistribMulAction G Ωˣ] where
  model : Model π F Ω
  trivial : ∀ g, π g = 1 → ρ g = 1
  u : (ZMod r)ˣ
  square : u.val^2 = (q : ZMod r)
  h : G
  s : G
  translation : (ρ h).val = diag u
  constants : ρ s = 1
  embed : Kˣ →* Ωˣ
  injective : Function.Injective embed
  fixes : ∀ g, π g = 1 → ∀ x, g • embed x = embed x
  deck : ∀ x, h • embed x = embed x
  arithmetic : ∀ x, s • embed x = embed (x^(q^2))
  μ : ZMod r → Kˣ
  faithful : Function.Injective μ
  character : ∀ x y, μ (x+y) = μ x * μ y
  zp : ℕ → G
  zn : ℕ → G
  kp : ∀ j, π (zp j) = 1
  kn : ∀ j, π (zn j) = 1
  origin : zp 0 = z
  frob : E → G
  exchange : ∀ x, (ρ (frob x)).val = swap (ZMod r)
  degree : ∀ x, π ((frob x)^(2*m)) = 1
  move : ∀ w : Ωˣ, (∀ g, π g = 1 → g • (w^r) = w^r) →
    ∃ c : Ωˣ, (∀ g, π g = 1 → g • c = c) ∧
      Nonempty (LocalValues (embed ∘ μ) h s zp zn (c*w) embed q m frob test)

variable {π : G →* B} {ρ : G →* (M (ZMod r))ˣ} {z : G}
  {test : {x : E // x ≠ 0} → Kˣ} [NeZero r] [Fintype K] [IsGalois F Ω]

/-- Construct the geometric evidence for the prime-power matrix bridge.
The arithmetic hypotheses concern only the finite field constants. -/
def Geometry.evidence (X : Geometry π ρ z q m test F Ω)
    (hK : Fintype.card K = q^(2*m)) (hd : r ∣ q^(2*m)-1) :
    Bridge.KummerEvidence π ρ z q m test Ωˣ where
  deck := X.h
  frob := X.frob
  realize := by
    intro D hD hc
    let ζ : ZMod r → Ωˣ := X.embed ∘ X.μ
    have hz : ∀ x y, ζ (x+y) = ζ x * ζ y := by
      intro x y
      simp only [ζ, Function.comp_apply, X.character, map_mul]
    have hfix : ∀ g, π g = 1 → ∀ x, g • ζ x = ζ x :=
      fun g hg x => X.fixes g hg (X.μ x)
    have hadd : AddOn π (upper ρ D) := fun g t hg _ => hD.upper_add g t (X.trivial g hg)
    obtain ⟨w,hw,hwfix⟩ := X.model.radical ζ hz hfix (upper ρ D)
      (hc.comp (fun Y => Y 0 1)) hadd
    obtain ⟨c,hcfix,⟨P⟩⟩ := X.move w hwfix
    let T : Reciprocity.Roots π ρ D q Ωˣ :=
      { trivial := X.trivial
        u := X.u
        square := X.square
        h := X.h
        s := X.s
        translation := X.translation
        constants := X.constants
        ζ := ζ
        inj := X.injective.comp X.faithful
        fixed := fun x => X.deck (X.μ x)
        twist := fun x => by
          simp only [ζ, Function.comp_apply, X.arithmetic, ← Nat.cast_pow,
            zeta_pow X.character]
        w := c*w
        radical := fun g hg => by
          rw [smul_mul', hcfix g hg, hw g hg]
          ac_rfl
        zp := X.zp
        zn := X.zn
        kp := X.kp
        kn := X.kn
        p := P.p
        n := P.n
        pos := P.pos
        neg := P.neg
        pos_h := P.pos_h
        neg_h := P.neg_h
        neg_s := P.neg_s }
    obtain ⟨L,hL,onto,power⟩ := finite_log X.faithful X.character (by rw [hK]) hd
    have size : q^(2*m) = r*((q^(2*m)-1)/r) + 1 := by
      rw [Nat.mul_div_cancel' hd, ← hK]
      exact (Nat.sub_add_cancel (le_of_lt Fintype.one_lt_card)).symm
    let S : Reciprocity.Specializations T m (fun x => dtrace D (X.frob x)) Kˣ :=
      { r := r
        k := (q^(2*m)-1)/r
        char := ZMod.natCast_self _
        size := size
        embed := X.embed
        log := L
        log_mul := hL
        onto := onto
        power := fun x => by
          change X.embed (X.μ (L x)) = (X.embed x)^_
          rw [power, map_pow]
        frob := X.frob
        exchange := X.exchange
        degree := X.degree
        trace := fun _ => rfl
        a := P.a
        ev := P.ev
        root := P.root
        roots_of_unity := P.roots_of_unity
        arithmetic := P.arithmetic }
    obtain ⟨tail,htail⟩ := power_tail P.mult P.unramified P.norm P.l
    refine ⟨T,rfl,X.origin,S,rfl,⟨?_⟩⟩
    refine { pos := fun x j => (test x)^(q^j)
             neg := P.other
             start := fun x => by rw [pow_zero, pow_one]
             orbit := fun x j => by rw [pow_succ, pow_mul]
             rest := tail
             equality := fun x => ?_ }
    exact (P.weil x).trans (by rw [htail])

open Parameters

/-- For the parameters used by the matrix component the divisibility
follows from retention. -/
def Geometry.retained (X : Geometry π ρ z q m test F Ω)
    {a s N C : ℕ} (P : Good m a s q N C) (hK : Fintype.card K = q^N)
    (hd : r ∣ remaining m q C) : Bridge.KummerEvidence π ρ z q m test Ωˣ :=
  X.evidence (by rw [← P.N_eq, hK]) (by rw [← P.N_eq]; exact hd.trans P.full_order_dvd)

end Geometry

end BinaryHecke.KummerRadical
