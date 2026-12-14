import BinaryKummer.FamilySplit
import BinaryLog.Main

/-!
# Converting a Kummer linear table to quadratic common-power data

All searches in this module run through the coefficient field or a list
of at most `q² - 1` integers. Integer division by the subgroup index is
justified on the actual logarithm exponent, without requiring this index
to be coprime to the subgroup order.
-/

namespace BinaryKummer.Family

open BinaryLog

variable {a s q b j : ℕ} {I L K : Type*} [Field I] [Field L] [Field K]

/-- The input table produced by the Kummer relation step. The coefficient
field `L` of size `q²` embeds in `K`. The sampling field `I` of size `q`
embeds in `L`. -/
structure Table (I L K : Type*) [Field I] [Field L] [Field K] where
  g : I →+* L
  f : L →+* K
  θ : K
  ω : L
  γ : K
  logs : L → ℕ

/-- Exact hypotheses required from the linear table and field presentations. -/
structure CorrectTable [Fintype I] [Fintype L] (q : ℕ) (T : Table I L K) : Prop where
  index_card : Fintype.card I = q
  coeff_card : Fintype.card L = q^2
  hθ : orderOf (T.θ^(q-1)) = q-1
  hω : T.ω^q ≠ T.ω
  hγ : orderOf T.γ = big q
  hlogs : ∀ w, T.γ ^ T.logs w = T.θ + T.f w

def invLog (D x : ℕ) : ℕ := D - x%D

theorem pow_invLog {γ : K} {D : ℕ} (hD : 0 < D) (hγ : orderOf γ = D) (x : ℕ) :
    γ ^ invLog D x = (γ^x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  have he : γ ^ (x % D) = γ ^ x := by rw [← hγ, pow_mod_orderOf]
  rw [← he, ← pow_add, invLog, Nat.add_sub_cancel' (Nat.mod_lt x hD).le,
    ← hγ, pow_orderOf_eq_one]

theorem order_subgroup {γ : K} {D n : ℕ} (hD : 0 < D)
    (hγ : orderOf γ = D) (hdiv : n ∣ D) : orderOf (γ^(D/n)) = n := by
  subst D
  exact orderOf_pow_orderOf_div hD.ne' hdiv

theorem log_subgroup (p : Parameters a s q b j) {γ x : K} {v : ℕ}
    (hγ : orderOf γ = big q) (he : γ^v = x) (hx : x^(small s b) = 1) :
    cut s q b ∣ v ∧ (γ^(cut s q b))^(v / cut s q b) = x := by
  have hdiv : orderOf γ ∣ v * small s b :=
    orderOf_dvd_of_pow_eq_one (by rw [pow_mul, he, hx])
  rw [hγ, ← p.cut_mul] at hdiv
  have hv := Nat.dvd_of_mul_dvd_mul_right p.small_pos hdiv
  exact ⟨hv, by rw [← pow_mul, Nat.mul_div_cancel' hv, he]⟩

/-- A bounded search for a logarithm in the small coefficient field. -/
def constantLog [DecidableEq K] (q : ℕ) (γ x : K) : ℕ :=
  let stride := big q / (q^2-1)
  let find := (List.range (q^2-1)).find? fun i => decide ((γ^stride)^i = x)
  stride * find.getD 0

theorem constantLog_correct [DecidableEq K] (p : Parameters a s q b j)
    {γ x : K} (hγ : orderOf γ = big q) (hx : x^(q^2-1) = 1) :
    γ ^ constantLog q γ x = x := by
  let stride := big q / (q^2-1)
  let _ : NeZero (q^2-1) := ⟨p.base_pos.ne'⟩
  have hp : IsPrimitiveRoot (γ^stride) (q^2-1) :=
    IsPrimitiveRoot.iff_orderOf.mpr (order_subgroup p.big_pos hγ p.base_dvd)
  obtain ⟨i,hi,he⟩ := hp.eq_pow_of_pow_eq_one hx
  let test := fun i : ℕ => decide ((γ^stride)^i = x)
  have hs : ((List.range (q^2-1)).find? test).isSome = true :=
    List.find?_isSome.mpr ⟨i,List.mem_range.mpr hi,decide_eq_true he⟩
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hs
  change γ ^ (stride * (((List.range (q^2-1)).find? test).getD 0)) = x
  rw [hy, Option.getD_some, pow_mul]
  have heq := List.find?_some hy
  exact of_decide_eq_true heq

namespace Table

def embedding (T : Table I L K) := T.f.comp T.g

def eta (T : Table I L K) (q j : ℕ) := (beta q j T.θ (T.f T.ω))⁻¹

def generator (T : Table I L K) (s q b : ℕ) := T.γ ^ cut s q b

variable [Fintype L] [DecidableEq L] [DecidableEq K]

/-- A large-field logarithm of `β + Y`. -/
def shiftLog (T : Table I L K) (q j : ℕ) (Y : I) : ℕ :=
  (constantLog q T.γ (T.f (T.g Y + T.ω^q)) +
    rootSum j T.logs (ratio q T.ω (T.g Y)) +
    invLog (big q) (rootSum j T.logs 1)) % big q

/-- Logarithm of `1+Y/β`, including the denominator at `Y=0`. -/
def oneLog (T : Table I L K) (q j : ℕ) (Y : I) : ℕ :=
  T.shiftLog q j Y + invLog (big q) (T.shiftLog q j 0)

/-- A large-field logarithm of the base of the common-power sample. -/
def normLog (T : Table I L K) (s q j : ℕ) (Y : I) : ℕ :=
  (T.oneLog q j Y + T.oneLog q j (Y^s)) % big q

/-- The index `cut` is divided out as a natural number. -/
def converted (T : Table I L K) (s q b j : ℕ) (Y : I) : ℕ :=
  T.normLog s q j Y / cut s q b

end Table

namespace CorrectTable

variable [Fintype I] [Fintype L] {T : Table I L K}

theorem omega_fixed (h : CorrectTable q T) : T.ω^(q^2) = T.ω := by
  rw [← h.coeff_card,FiniteField.pow_card]

theorem pair (h : CorrectTable q T) : Pair q T.θ (T.f T.ω) := by
  refine ⟨h.hθ, ?_, ?_⟩
  · rw [← map_pow,h.omega_fixed]
  · rw [← map_pow]
    exact fun he => h.hω (T.f.injective he)

theorem y_fixed (h : CorrectTable q T) (Y : I) : (T.g Y)^q = T.g Y := by
  rw [← map_pow,← h.index_card,FiniteField.pow_card]

theorem generator_order (h : CorrectTable q T) (p : Parameters a s q b j) :
    orderOf (T.generator s q b) = small s b :=
  order_subgroup p.big_pos h.hγ p.sub_dvd

variable [CharP L 2] [CharP K 2] [DecidableEq L] [DecidableEq K]

theorem shiftLog_correct (h : CorrectTable q T) (p : Parameters a s q b j)
    (Y : I) :
    T.γ ^ T.shiftLog q j Y = beta q j T.θ (T.f T.ω) + T.embedding Y := by
  have hden := ratio_denom h.omega_fixed h.hω (h.y_fixed Y)
  have hconst : (T.f (T.g Y + T.ω^q))^(q^2-1) = 1 := by
    rw [← map_pow,← h.coeff_card,FiniteField.pow_card_sub_one_eq_one _ hden, map_one]
  have hr := ratio_norm p h.omega_fixed h.hω (h.y_fixed Y)
  have hmod (x : ℕ) : T.γ^(x % big q) = T.γ^x := by
    rw [← h.hγ,pow_mod_orderOf]
  rw [Table.shiftLog, hmod, pow_add, pow_add, pow_invLog p.big_pos h.hγ,
    constantLog_correct p h.hγ hconst,
    rootSum_correct p T.f h.coeff_card h.hlogs hr,
    rootSum_correct p T.f h.coeff_card h.hlogs (one_pow (q+1) : (1:L)^(q+1) = 1),map_one]
  rw [Table.embedding, RingHom.comp_apply,
    beta_shift p T.f h.pair h.omega_fixed h.hω (h.y_fixed Y), div_eq_mul_inv]

theorem oneLog_correct (h : CorrectTable q T) (p : Parameters a s q b j)
    (Y : I) : T.γ ^ T.oneLog q j Y = 1 + T.eta q j * T.embedding Y := by
  rw [Table.oneLog, pow_add, pow_invLog p.big_pos h.hγ, h.shiftLog_correct p,
    h.shiftLog_correct p, map_zero,add_zero,add_mul,mul_inv_cancel₀ (h.pair.beta_ne_zero p),
    Table.eta, mul_comm (T.embedding Y)]

theorem normLog_correct (h : CorrectTable q T) (p : Parameters a s q b j)
    (Y : I) :
    T.γ ^ T.normLog s q j Y = normBase s T.embedding (T.eta q j) Y := by
  have hmod (x : ℕ) : T.γ^(x % big q) = T.γ^x := by
    rw [← h.hγ,pow_mod_orderOf]
  rw [Table.normLog,hmod,pow_add,h.oneLog_correct p,h.oneLog_correct p,
    map_pow,normBase]

omit [CharP L 2] [DecidableEq L] [DecidableEq K] in
theorem base_period (h : CorrectTable q T) (p : Parameters a s q b j) (Y : I) :
    (normBase s T.embedding (T.eta q j) Y)^(small s b) = 1 := by
  have hbig : T.eta q j ^ (s^2) ≠ T.eta q j := by
    intro he
    have hd := p.hd
    have hh : (⟨2,by omega⟩ : Fin (4*b)) = ⟨0,by omega⟩ :=
      h.pair.inverse_orbit p (by simpa [Table.eta] using he)
    exact (by decide : (2:ℕ) ≠ 0) (congrArg Fin.val hh)
  have hy : (T.embedding Y)^(s^2) = T.embedding Y := by
    rw [← map_pow,← p.hq,← h.index_card,FiniteField.pow_card]
  exact Moment.pairFactor_period _ _ p.hs (h.pair.inverse_fixed p) hbig hy

theorem converted_correct (h : CorrectTable q T) (p : Parameters a s q b j)
    (Y : I) :
    cut s q b ∣ T.normLog s q j Y ∧
    T.generator s q b ^ T.converted s q b j Y =
      normBase s T.embedding (T.eta q j) Y ∧
    T.converted s q b j Y < small s b := by
  obtain ⟨hdiv,he⟩ := log_subgroup p h.hγ (h.normLog_correct p Y) (h.base_period p Y)
  refine ⟨hdiv,he,?_⟩
  rw [Table.converted,Nat.div_lt_iff_lt_mul p.cut_pos, mul_comm (small s b), p.cut_mul]
  exact Nat.mod_lt _ p.big_pos

end CorrectTable

end BinaryKummer.Family
