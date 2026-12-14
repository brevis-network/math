import BinaryPT.PublicStatement
import BinaryPT.Main

/-! Agreement with the standalone coefficient and divisibility formulation. -/
namespace BinaryDLP

open BinaryPT
open BinaryCircle.VectorField (equivalence)
open BinaryCircle.BinaryInput (WellFormed wellFormed_iff)
open Polynomial

private theorem poly_eq (v : List Bool) :
    poly v = BinaryTwo.Synthetic.poly (Raw.pack v) := by
  induction v with
  | nil => rfl
  | cons b bs ih =>
    simp only [poly, ih, Raw.pack, List.map_cons, BinaryTwo.Synthetic.poly]

private theorem one_pack (v : List Bool) :
    (1 : ZMod 2) ∈ Raw.pack v ↔ true ∈ v := by
  induction v with
  | nil => simp [Raw.pack]
  | cons b bs ih =>
    change (1 : ZMod 2) ∈ (if b then 1 else 0) :: Raw.pack bs ↔ _
    cases b <;> simp [ih]

private theorem valid_iff {n : ℕ} {cs xs ys : List Bool} :
    Valid n cs xs ys ↔ WellFormed n (Raw.pack cs) (Raw.pack xs) (Raw.pack ys) := by
  have hl (v : List Bool) : (Raw.pack v).length = v.length := List.length_map _
  rw [Valid,poly_eq,← one_pack xs,← one_pack ys,← hl cs,← hl xs,← hl ys]
  constructor
  · rintro ⟨_,a,b,c,d,e,f,g,h⟩
    exact ⟨a,b,c,d,e,f,g,h⟩
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨e ▸ List.length_pos_of_mem f,a,b,c,d,e,f,g,h⟩

private theorem raw_message (cs xs ys : List Bool) :
    Raw.message (Raw.pack cs) (Raw.pack xs) (Raw.pack ys) = cs ++ xs ++ ys := by
  have hu (v w : Bits) : Raw.unpack (v ++ w) = Raw.unpack v ++ Raw.unpack w :=
    List.map_append
  simp only [Raw.message, hu, Raw.unpack_pack, List.append_assoc]

private theorem raw_valid (w : List Bool) :
    (∃ n cs xs ys, WellFormed n cs xs ys ∧ w = Raw.message cs xs ys) ↔
    ∃ n cs xs ys, Valid n cs xs ys ∧ w = cs ++ xs ++ ys := by
  constructor
  · rintro ⟨n,cs,xs,ys,h,rfl⟩
    refine ⟨n, Raw.unpack cs, Raw.unpack xs, Raw.unpack ys, valid_iff.mpr ?_, ?_⟩
    · simpa only [Raw.pack_unpack] using h
    · rw [← raw_message, Raw.pack_unpack, Raw.pack_unpack, Raw.pack_unpack]
  · rintro ⟨n,cs,xs,ys,h,rfl⟩
    exact ⟨n,_,_,_,valid_iff.mp h, (raw_message cs xs ys).symm⟩

private theorem number_eq (n : ℕ) : Tree.digits n.bits = number n := by
  unfold number
  generalize n.bits = xs
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [Tree.digits, ih, List.flatMap_cons, List.cons_append,
      List.nil_append]

private theorem order_positive {n : ℕ} {cs xs ys : Bits} (hp : 0 < n)
    (h : WellFormed n cs xs ys) :
    0 < orderOf (AdjoinRoot.mk (BinaryTwo.Synthetic.poly cs) (BinaryTwo.Synthetic.poly xs)) := by
  obtain ⟨M,x,y,rfl,rfl,hx,rfl,hy⟩ := wellFormed_iff.mp h
  let i : Task := ⟨n,M,x,y,hx,hy⟩
  have hg := i.input_power (equivalence M.cs n).toRingEquiv.toRingHom x hx
  have hb : 0 < 2^n-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hp.ne')
  exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hg) hb

private theorem power_dvd {f g h : Polynomial (ZMod 2)} {j : ℕ} :
    f ∣ g^j-h ↔ AdjoinRoot.mk f g ^j = AdjoinRoot.mk f h := by
  rw [← AdjoinRoot.mk_eq_mk, map_pow]

private theorem period_dvd {f g : Polynomial (ZMod 2)} {j : ℕ} :
    f ∣ g^j-1 ↔ AdjoinRoot.mk f g ^j = 1 := by
  rw [power_dvd, map_one]

theorem arithmetic_correct (w : List Bool) : Correct w (Raw.result w) := by
  refine ⟨(Raw.reject w).trans (not_congr (raw_valid w)),?_⟩
  rintro n cs xs ys hv rfl
  have hv' := valid_iff.mp hv
  have hp := order_positive hv.1 hv'
  obtain ⟨r,hr,_,_,ho,ha⟩ := Raw.correct hv'
  rw [raw_message] at hr
  rw [poly_eq,poly_eq,poly_eq,hr]
  refine ⟨r.period,ho.symm ▸ hp,period_dvd.mpr ?_,?_,?_⟩
  · rw [ho, pow_orderOf_eq_one]
  · intro a h hd
    rw [ho]
    exact Nat.le_of_dvd h (orderOf_dvd_of_pow_eq_one (period_dvd.mp hd))
  · obtain ⟨e,a⟩ := r
    cases a with
    | none =>
      exact Or.inr ⟨fun j h => ha.1 ⟨j,power_dvd.mp h⟩,
        fun h => ha.2.2 (period_dvd.mp h), by rw [Raw.negative_code,number_eq]⟩
    | some j =>
      refine Or.inl ⟨j,?_,power_dvd.mpr ha.1,fun u h => ha.2 u (power_dvd.mp h),?_⟩
      · rw [ho]
        exact lt_of_le_of_lt (ha.2 _ ((pow_mod_orderOf _ _).trans ha.1))
          (Nat.mod_lt _ hp)
      · rw [Raw.positive_code, number_eq, number_eq]

end BinaryDLP

