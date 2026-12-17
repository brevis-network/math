import Sqrt12.OuterGroupPT
import Sqrt12.InnerStepPT
import Sqrt12.ShortBoxPTCore
import Mathlib.Tactic

/-!
# `BinaryPT.P` Builder for `GroupSpec` & `buildNodeInput` (`OuterNodeBuildPT`)

Proves that constructing the complete padded `NodeInput` from `GroupData` (a `Pack`-able
representation of `GroupSpec` with `σCodes : List ℕ`), `(p, e_w, m, fRem, constPoly, basePairs)`,
and `mask : ℕ` lies in `BinaryPT.P` whenever `A, g, dim, J_sh, V_top, requiredPadLen` are `Small X`
(all of which hold on `X_pad` by `OuterParams` and `OuterBudgets`)!
-/

namespace Sqrt12.OuterNodeBuildPT

open Finset BigOperators
open ECSolve ECSolve.TraceCRT.BinaryPT
open ECIdentity.Sector
open Sqrt12.PTKit Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.GroupLayout
open Sqrt12.ShellWeightPT Sqrt12.SphereGroupExp Sqrt12.NodeInputBridge
open Sqrt12.ShortBoxPT Sqrt12.OuterGroupPT

/-! ## Section 1: `Pack` Instances & `GroupData` -/

section PackGroup

instance : Pack CoordInfo where
  encode c := encode (c.levels, c.isFrontL)

theorem P_mkCoordInfo {I : Type} {X : I → Tree} {lv : I → ℕ} {fr : I → Bool}
    (hlv : P X lv) (hfr : P X fr) : P X (fun i => CoordInfo.mk (lv i) (fr i)) :=
  hlv.pair hfr

theorem P_ci_levels {I : Type} {X : I → Tree} {c : I → CoordInfo} (h : P X c) :
    P X (fun i => (c i).levels) := P.of_raw h.raw.left

theorem P_ci_isFrontL {I : Type} {X : I → Tree} {c : I → CoordInfo} (h : P X c) :
    P X (fun i => (c i).isFrontL) := P.of_raw h.raw.right

/-- `Pack`-able mirror of `GroupSpec` storing `σ` as `σCodes : List ℕ`. -/
structure GroupData where
  k₀ : ℕ
  J_sh : ℕ
  h₀ : ℕ
  h₁ : ℕ
  g : ℕ
  A : ℕ
  K_deg : ℕ
  V_top : ℕ
  σCodes : List ℕ
  b_cone : List ℕ
  deriving DecidableEq

/-- Decode `GroupData` to `GroupSpec`. -/
def GroupData.toSpec (gd : GroupData) : GroupSpec where
  k₀ := gd.k₀
  J_sh := gd.J_sh
  h₀ := gd.h₀
  h₁ := gd.h₁
  g := gd.g
  A := gd.A
  K_deg := gd.K_deg
  V_top := gd.V_top
  σ := gd.σCodes.map (decodeSectorCode gd.g)
  b_cone := gd.b_cone

instance : Pack GroupData where
  encode gd := encode
    (((gd.k₀, gd.J_sh), (gd.h₀, gd.h₁)),
     ((gd.g, gd.A), (gd.K_deg, (gd.V_top, (gd.σCodes, gd.b_cone)))))

theorem P_mkGroupData {I : Type} {X : I → Tree}
    {k₀ J_sh h₀ h₁ g A K_deg V_top : I → ℕ} {σCodes b_cone : I → List ℕ}
    (hk₀ : P X k₀) (hJ : P X J_sh) (hh₀ : P X h₀) (hh₁ : P X h₁)
    (hg : P X g) (hA : P X A) (hK : P X K_deg) (hV : P X V_top)
    (hσ : P X σCodes) (hb : P X b_cone) :
    P X (fun i => GroupData.mk (k₀ i) (J_sh i) (h₀ i) (h₁ i) (g i) (A i) (K_deg i) (V_top i) (σCodes i) (b_cone i)) :=
  ((hk₀.pair hJ).pair (hh₀.pair hh₁)).pair ((hg.pair hA).pair (hK.pair (hV.pair (hσ.pair hb))))

theorem P_gd_k₀ {I : Type} {X : I → Tree} {gd : I → GroupData} (h : P X gd) : P X (fun i => (gd i).k₀) := P.of_raw h.raw.left.left.left
theorem P_gd_J_sh {I : Type} {X : I → Tree} {gd : I → GroupData} (h : P X gd) : P X (fun i => (gd i).J_sh) := P.of_raw h.raw.left.left.right
theorem P_gd_h₀ {I : Type} {X : I → Tree} {gd : I → GroupData} (h : P X gd) : P X (fun i => (gd i).h₀) := P.of_raw h.raw.left.right.left
theorem P_gd_h₁ {I : Type} {X : I → Tree} {gd : I → GroupData} (h : P X gd) : P X (fun i => (gd i).h₁) := P.of_raw h.raw.left.right.right
theorem P_gd_g {I : Type} {X : I → Tree} {gd : I → GroupData} (h : P X gd) : P X (fun i => (gd i).g) := P.of_raw h.raw.right.left.left
theorem P_gd_A {I : Type} {X : I → Tree} {gd : I → GroupData} (h : P X gd) : P X (fun i => (gd i).A) := P.of_raw h.raw.right.left.right
theorem P_gd_K_deg {I : Type} {X : I → Tree} {gd : I → GroupData} (h : P X gd) : P X (fun i => (gd i).K_deg) := P.of_raw h.raw.right.right.left
theorem P_gd_V_top {I : Type} {X : I → Tree} {gd : I → GroupData} (h : P X gd) : P X (fun i => (gd i).V_top) := P.of_raw h.raw.right.right.right.left
theorem P_gd_σCodes {I : Type} {X : I → Tree} {gd : I → GroupData} (h : P X gd) : P X (fun i => (gd i).σCodes) := P.of_raw h.raw.right.right.right.right.left
theorem P_gd_b_cone {I : Type} {X : I → Tree} {gd : I → GroupData} (h : P X gd) : P X (fun i => (gd i).b_cone) := P.of_raw h.raw.right.right.right.right.right

theorem P_replicate {I : Type} {X : I → Tree} {α : Type} [Pack α]
    {n : I → ℕ} {v : I → α} (hn : P X n) (hsn : Small X n) (hv : P X v) :
    P X (fun i => List.replicate (n i) (v i)) :=
  ((hn.range hsn).map (f := fun i _ => v i) fun {_ _ _} hσ _ _ _ => hv.pull hσ).congr fun i => by
    simp [List.map_const']

theorem P_nmax {I : Type} {X : I → Tree} {a b : I → ℕ} (ha : P X a) (hb : P X b) :
    P X (fun i => max (a i) (b i)) :=
  (ha.nle hb).ite hb ha |>.congr fun _ => by simp [max_def]

theorem P_getD_nat {I : Type} {X : I → Tree} {l : I → List ℕ} {k d : I → ℕ}
    (hl : P X l) (hk : P X k) (hd : P X d) :
    P X (fun i => (l i).getD (k i) (d i)) :=
  (hl.get? hk).getD hd |>.congr fun _ => List.getD_eq_getElem?_getD.symm

theorem P_getD_int {I : Type} {X : I → Tree} {l : I → List ℤ} {k : I → ℕ} {d : I → ℤ}
    (hl : P X l) (hk : P X k) (hd : P X d) :
    P X (fun i => (l i).getD (k i) (d i)) :=
  (hl.get? hk).getD hd |>.congr fun _ => List.getD_eq_getElem?_getD.symm

theorem P_getD_list_int {I : Type} {X : I → Tree} {l : I → List (List ℤ)} {k : I → ℕ}
    (hl : P X l) (hk : P X k) :
    P X (fun i => (l i).getD (k i) []) :=
  (hl.get? hk).getD (P.const X ([] : List ℤ)) |>.congr fun _ => List.getD_eq_getElem?_getD.symm

theorem P_mkQuadFormData {I : Type} {X : I → Tree}
    {c : I → ℤ} {lin diag : I → List ℤ} {cr : I → List (List ℤ)}
    (hc : P X c) (hl : P X lin) (hd : P X diag) (hcr : P X cr) :
    P X (fun i => QuadFormData.mk (c i) (lin i) (diag i) (cr i)) :=
  (hc.pair hl).pair (hd.pair hcr)

theorem P_mkBaseTermData {I : Type} {X : I → Tree}
    {poly : I → List ℕ} {exp : I → QuadFormData} (hp : P X poly) (he : P X exp) :
    P X (fun i => BaseTermData.mk (poly i) (exp i)) :=
  hp.pair he

theorem P_mkQuadTableData {I : Type} {X : I → Tree}
    {qf : I → QuadFormData} {cut : I → ℕ} {wts : I → List ℤ}
    (hqf : P X qf) (hcut : P X cut) (hwts : P X wts) :
    P X (fun i => QuadTableData.mk (qf i) (cut i) (wts i)) :=
  hqf.pair (hcut.pair hwts)

theorem P_mkAffIntervalData {I : Type} {X : I → Tree}
    {c : I → ℤ} {cs : I → List ℤ} {lo : I → ℤ} {len : I → ℕ}
    (hc : P X c) (hcs : P X cs) (hlo : P X lo) (hlen : P X len) :
    P X (fun i => AffIntervalData.mk (c i) (cs i) (lo i) (len i)) :=
  (hc.pair hcs).pair (hlo.pair hlen)

theorem P_mkNodeInput {I : Type} {X : I → Tree}
    {p e M₀ m : I → ℕ} {fRem : I → List ℕ} {dim : I → ℕ}
    {bases : I → List BaseTermData} {signConst : I → ℤ} {signLin : I → List ℤ}
    {quadTables : I → List QuadTableData} {affIntervals : I → List AffIntervalData}
    {boundC totalExpBound massBoundB padLen : I → ℕ} {pad : I → List Bool}
    (hp : P X p) (he : P X e) (hM₀ : P X M₀) (hm : P X m)
    (hfRem : P X fRem) (hdim : P X dim) (hbases : P X bases) (hsignC : P X signConst)
    (hsignL : P X signLin) (hqt : P X quadTables) (haff : P X affIntervals)
    (hC : P X boundC) (hteb : P X totalExpBound) (hmass : P X massBoundB)
    (hpl : P X padLen) (hpad : P X pad) :
    P X (fun i => NodeInput.mk (p i) (e i) (M₀ i) (m i) (fRem i) (dim i) (bases i)
      (signConst i) (signLin i) (quadTables i) (affIntervals i) (boundC i)
      (totalExpBound i) (massBoundB i) (padLen i) (pad i)) :=
  ((hp.pair (he.pair (hM₀.pair hm))).pair (hfRem.pair (hdim.pair (hbases.pair hsignC)))).pair
    ((hsignL.pair (hqt.pair (haff.pair hC))).pair (hteb.pair (hmass.pair (hpl.pair hpad))))

end PackGroup

/-! ## Section 2: `BinaryPT.P` Combinators for `AffForm` & `QuadFormData` -/

section AffAndQuadPT

private lemma width_int_le_natAbs_size (z : ℤ) : (encode z).width ≤ z.natAbs.size + 5 := by
  have h1 : |z| ≤ (2 : ℤ) ^ z.natAbs.size := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast (Nat.lt_size_self z.natAbs).le
  exact ECSolve.Integral.width_int_of_bound h1

private lemma natAbs_size_le_width (z : ℤ) : z.natAbs.size ≤ (encode z).width := by
  rw [width_encode_int]; omega

private lemma mem_list_width_le' {α : Type} [Pack α] {l : List α} {x : α} (hx : x ∈ l) :
    (encode x).width ≤ (encode l).width := by
  induction l with
  | nil => simp at hx
  | cons y rest ih =>
    have hw : (encode (y :: rest)).width = (encode y).width + (encode rest).width + 1 := rfl
    rcases List.mem_cons.mp hx with rfl | hr
    · omega
    · have := ih hr; omega

private lemma list_len_le_width' {α : Type} [Pack α] (l : List α) :
    l.length ≤ (encode l).width := by
  induction l with
  | nil => simp
  | cons y rest ih =>
    have hw : (encode (y :: rest)).width = (encode y).width + (encode rest).width + 1 := rfl
    simp only [List.length_cons]; omega

theorem P_affZero {I : Type} {X : I → Tree} {dim : I → ℕ}
    (hd : P X dim) (hsd : Small X dim) : P X (fun i => affZero (dim i)) :=
  P.mkAffForm (P.const X (0 : ℤ)) (P_replicate hd hsd (P.const X (0 : ℤ)))

theorem P_affConst {I : Type} {X : I → Tree} {dim : I → ℕ} {c : I → ℤ}
    (hd : P X dim) (hsd : Small X dim) (hc : P X c) : P X (fun i => affConst (dim i) (c i)) :=
  P.mkAffForm hc (P_replicate hd hsd (P.const X (0 : ℤ)))

theorem P_affVar {I : Type} {X : I → Tree} {dim idx : I → ℕ}
    (hd : P X dim) (hsd : Small X dim) (hidx : P X idx) :
    P X (fun i => affVar (dim i) (idx i)) := by
  unfold affVar
  refine P.mkAffForm (P.const X (0 : ℤ)) (P.ofFn hd hsd fun {_ _ _} hσ k hk => ?_)
  have hk_val : P _ (fun j => (k j).val) := P.of_raw hk.raw
  exact (hk_val.eq (hidx.pull hσ)).ite (P.const _ (1 : ℤ)) (P.const _ (0 : ℤ))

theorem P_affAdd {I : Type} {X : I → Tree} {dim : I → ℕ} {a b : I → AffForm}
    (hd : P X dim) (hsd : Small X dim) (ha : P X a) (hb : P X b) :
    P X (fun i => affAdd (dim i) (a i) (b i)) := by
  unfold affAdd
  refine P.mkAffForm ((P.af_const ha).iadd (P.af_const hb)) (P.ofFn hd hsd fun {_ _ _} hσ k hk => ?_)
  exact (P_getD_int (P.af_coeffs (ha.pull hσ)) hk (P.const _ 0)).iadd
    (P_getD_int (P.af_coeffs (hb.pull hσ)) hk (P.const _ 0))

theorem P_affSub {I : Type} {X : I → Tree} {dim : I → ℕ} {a b : I → AffForm}
    (hd : P X dim) (hsd : Small X dim) (ha : P X a) (hb : P X b) :
    P X (fun i => affSub (dim i) (a i) (b i)) := by
  unfold affSub
  refine P.mkAffForm ((P.af_const ha).isub (P.af_const hb)) (P.ofFn hd hsd fun {_ _ _} hσ k hk => ?_)
  exact (P_getD_int (P.af_coeffs (ha.pull hσ)) hk (P.const _ 0)).isub
    (P_getD_int (P.af_coeffs (hb.pull hσ)) hk (P.const _ 0))

theorem P_affScale {I : Type} {X : I → Tree} {dim : I → ℕ} {k : I → ℤ} {a : I → AffForm}
    (hd : P X dim) (hsd : Small X dim) (hk : P X k) (ha : P X a) :
    P X (fun i => affScale (dim i) (k i) (a i)) := by
  unfold affScale
  refine P.mkAffForm (hk.imul (P.af_const ha)) (P.ofFn hd hsd fun {_ _ _} hσ j hj => ?_)
  exact (hk.pull hσ).imul (P_getD_int (P.af_coeffs (ha.pull hσ)) hj (P.const _ 0))

theorem P_affAbsBound {I : Type} {X : I → Tree} {dim C : I → ℕ} {a : I → AffForm}
    (hd : P X dim) (hsd : Small X dim) (hC : P X C) (ha : P X a) :
    P X (fun i => affAbsBound (dim i) (C i) (a i)) := by
  unfold affAbsBound
  have hsum := ECSolve.Scalar.list_nsum ((hd.range hsd).map (f := fun i k => ((a i).coeffs.getD k 0).natAbs) fun {_ _ _} hσ k _ hk =>
    (P_getD_int (P.af_coeffs (ha.pull hσ)) hk (P.const _ 0)).natAbs)
  exact (((P.af_const ha).natAbs).nadd (hC.nmul hsum)).nadd (P.const X 1)

private lemma natAbs_add_size_le (x y : ℤ) :
    (x + y).natAbs.size ≤ max x.natAbs.size y.natAbs.size + 1 := by
  apply Nat.size_le.mpr
  have h1 := Int.natAbs_add_le x y
  have h2 : x.natAbs < 2 ^ max x.natAbs.size y.natAbs.size :=
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have h3 : y.natAbs < 2 ^ max x.natAbs.size y.natAbs.size :=
    lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [pow_succ]; omega

private lemma natAbs_sub_size_le (x y : ℤ) :
    (x - y).natAbs.size ≤ max x.natAbs.size y.natAbs.size + 1 := by
  have h1 : x - y = x + (-y) := sub_eq_add_neg x y
  rw [h1]; simpa using natAbs_add_size_le x (-y)

private lemma affForm_entry_size_le_width (a : AffForm) :
    a.const.natAbs.size ≤ (encode a).width ∧
    ∀ k, (a.coeffs.getD k 0).natAbs.size ≤ (encode a).width := by
  have hw_a : (encode a).width = (encode a.const).width + (encode a.coeffs).width + 1 := rfl
  refine ⟨(natAbs_size_le_width a.const).trans (by omega), fun k => ?_⟩
  by_cases hk : k < a.coeffs.length
  · rw [List.getD_eq_getElem _ _ hk]
    exact (natAbs_size_le_width _).trans ((mem_list_width_le' (List.getElem_mem hk)).trans (by omega))
  · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hk)]; simp

private lemma width_affForm_of_size_bound {dim B : ℕ} {a : AffForm}
    (hlen : a.coeffs.length ≤ dim) (hc : a.const.natAbs.size ≤ B)
    (hcs : ∀ k, (a.coeffs.getD k 0).natAbs.size ≤ B) :
    (encode a).width ≤ (dim + 1) * (B + 6) + 2 := by
  have hw_a : (encode a).width = (encode a.const).width + (encode a.coeffs).width + 1 := rfl
  have hwc : (encode a.const).width ≤ B + 5 := (width_int_le_natAbs_size a.const).trans (by omega)
  have hwcs : (encode a.coeffs).width ≤ dim * (B + 6) + 1 :=
    (width_encode_list_le a.coeffs (w := B + 5) (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have h1 := hcs k; rw [List.getD_eq_getElem _ _ hk] at h1
      exact (width_int_le_natAbs_size _).trans (by omega))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (B + 5 + 1) hlen) 1)
  have hmul : (dim + 1) * (B + 6) = dim * (B + 6) + (B + 6) := by ring
  omega

/-- Generic `BinaryPT.P` foldl for `affAdd` over a list of `AffForm`s. -/
theorem P_affFoldAdd {I : Type} {X : I → Tree} {dim : I → ℕ} {init : I → AffForm} {xs : I → List AffForm}
    (hd : P X dim) (hsd : Small X dim) (hinit : P X init) (hxs : P X xs) :
    P X (fun i => (xs i).foldl (affAdd (dim i)) (init i)) := by
  refine hxs.foldl_of_step hinit (by intro _ _ _ hσ _ _ _ ha hb; exact P_affAdd (hd.pull hσ) (hsd.pull hσ) ha hb) ?_
  obtain ⟨_, k0, hk0_run⟩ := hinit
  have hk0 := fun i => (hk0_run i).out
  obtain ⟨_, k1, hk1_run⟩ := hxs
  have hk1 := fun i => (hk1_run i).out
  obtain ⟨kd, hkd⟩ := hsd
  let K0 := max k0 (max k1 kd)
  refine ⟨2 * K0 + 6, fun i j _ => ?_⟩
  set B := (encode (init i)).width + (encode (xs i)).width
  have hfold_sz : ∀ (l : List AffForm), (∀ a ∈ l, (encode a).width ≤ (encode (xs i)).width) →
      let res := l.foldl (affAdd (dim i)) (init i)
      res.coeffs.length ≤ max (init i).coeffs.length (dim i) ∧
      res.const.natAbs.size ≤ B + l.length ∧
      ∀ k, (res.coeffs.getD k 0).natAbs.size ≤ B + l.length := by
    intro l hl; induction l using List.reverseRecOn with
    | nil =>
      simp only [List.foldl_nil, List.length_nil]
      have h0 := affForm_entry_size_le_width (init i)
      exact ⟨le_max_left _ _, by omega, fun k => by have := h0.2 k; omega⟩
    | append_singleton l a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
      obtain ⟨_, hc1, hcs1⟩ := ih fun y hy => hl y (List.mem_append_left _ hy)
      have ha_sz := affForm_entry_size_le_width a
      have ha_w := hl a (by simp)
      refine ⟨by simp [affAdd], ?_, fun k => ?_⟩
      · have h2 := natAbs_add_size_le (l.foldl (affAdd (dim i)) (init i)).const a.const
        dsimp only [affAdd]; omega
      · by_cases hk : k < dim i
        · simp only [affAdd]; rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]; dsimp only
          have h2 := natAbs_add_size_le ((l.foldl (affAdd (dim i)) (init i)).coeffs.getD k 0) (a.coeffs.getD k 0)
          have := hcs1 k; have := ha_sz.2 k; omega
        · simp [affAdd, List.getD_eq_getElem?_getD, hk]
  have htake := hfold_sz ((xs i).take j) (fun a ha => mem_list_width_le' (List.mem_of_mem_take ha))
  have hlen_le : ((xs i).take j).length ≤ (encode (xs i)).width :=
    (List.length_take_le' j (xs i)).trans (list_len_le_width' (xs i))
  have hinit_len : (init i).coeffs.length ≤ (encode (init i)).width := by
    have h1 := list_len_le_width' (init i).coeffs
    have hw : (encode (init i)).width = (encode (init i).const).width + (encode (init i).coeffs).width + 1 := rfl
    omega
  have hw := width_affForm_of_size_bound (dim := max (init i).coeffs.length (dim i))
    (B := B + ((xs i).take j).length) htake.1 htake.2.1 htake.2.2
  set W := (X i).width + 2
  have hW2 : 2 ≤ W := by omega
  have hW_pow : ∀ {r}, r ≤ K0 → W ^ r ≤ W ^ K0 := fun hr => Nat.pow_le_pow_right (by omega) hr
  have h0 : (encode (init i)).width ≤ W ^ K0 := (hk0 i).trans (hW_pow (le_max_left _ _))
  have h1 : (encode (xs i)).width ≤ W ^ K0 := (hk1 i).trans (hW_pow ((le_max_left _ _).trans (le_max_right _ _)))
  have h2 : dim i ≤ W ^ K0 := (hkd i).trans (hW_pow ((le_max_right _ _).trans (le_max_right _ _)))
  set M := W ^ K0
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hdim_le : max (init i).coeffs.length (dim i) + 1 ≤ 2 * M := by omega
  have hB_le : B + ((xs i).take j).length + 6 ≤ 9 * M := by omega
  have hmul : (max (init i).coeffs.length (dim i) + 1) * (B + ((xs i).take j).length + 6) + 2 ≤ 20 * (M * M) := by
    have := Nat.mul_le_mul hdim_le hB_le
    have h18 : (2 * M) * (9 * M) = 18 * (M * M) := by ring
    have hM2 : 1 ≤ M * M := Nat.mul_pos hM1 hM1
    omega
  have h20 : 20 * (M * M) ≤ W ^ (2 * K0 + 6) := by
    have hpow : W ^ (2 * K0 + 6) = W ^ 6 * (M * M) := by
      dsimp only [M]; rw [pow_add, two_mul, pow_add]; ring
    have h64 : 20 ≤ W ^ 6 := by
      have : 2 ^ 6 ≤ W ^ 6 := Nat.pow_le_pow_left hW2 6; omega
    rw [hpow]; exact Nat.mul_le_mul_right _ h64
  exact hw.trans (hmul.trans h20)

/-- Generic `BinaryPT.P` foldl for `affSub` over a list of `AffForm`s. -/
theorem P_affFoldSub {I : Type} {X : I → Tree} {dim : I → ℕ} {init : I → AffForm} {xs : I → List AffForm}
    (hd : P X dim) (hsd : Small X dim) (hinit : P X init) (hxs : P X xs) :
    P X (fun i => (xs i).foldl (affSub (dim i)) (init i)) := by
  refine hxs.foldl_of_step hinit (by intro _ _ _ hσ _ _ _ ha hb; exact P_affSub (hd.pull hσ) (hsd.pull hσ) ha hb) ?_
  obtain ⟨_, k0, hk0_run⟩ := hinit
  have hk0 := fun i => (hk0_run i).out
  obtain ⟨_, k1, hk1_run⟩ := hxs
  have hk1 := fun i => (hk1_run i).out
  obtain ⟨kd, hkd⟩ := hsd
  let K0 := max k0 (max k1 kd)
  refine ⟨2 * K0 + 6, fun i j _ => ?_⟩
  set B := (encode (init i)).width + (encode (xs i)).width
  have hfold_sz : ∀ (l : List AffForm), (∀ a ∈ l, (encode a).width ≤ (encode (xs i)).width) →
      let res := l.foldl (affSub (dim i)) (init i)
      res.coeffs.length ≤ max (init i).coeffs.length (dim i) ∧
      res.const.natAbs.size ≤ B + l.length ∧
      ∀ k, (res.coeffs.getD k 0).natAbs.size ≤ B + l.length := by
    intro l hl; induction l using List.reverseRecOn with
    | nil =>
      simp only [List.foldl_nil, List.length_nil]
      have h0 := affForm_entry_size_le_width (init i)
      exact ⟨le_max_left _ _, by omega, fun k => by have := h0.2 k; omega⟩
    | append_singleton l a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
      obtain ⟨_, hc1, hcs1⟩ := ih fun y hy => hl y (List.mem_append_left _ hy)
      have ha_sz := affForm_entry_size_le_width a
      have ha_w := hl a (by simp)
      refine ⟨by simp [affSub], ?_, fun k => ?_⟩
      · have h2 := natAbs_sub_size_le (l.foldl (affSub (dim i)) (init i)).const a.const
        dsimp only [affSub]; omega
      · by_cases hk : k < dim i
        · simp only [affSub]; rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]; dsimp only
          have h2 := natAbs_sub_size_le ((l.foldl (affSub (dim i)) (init i)).coeffs.getD k 0) (a.coeffs.getD k 0)
          have := hcs1 k; have := ha_sz.2 k; omega
        · simp [affSub, List.getD_eq_getElem?_getD, hk]
  have htake := hfold_sz ((xs i).take j) (fun a ha => mem_list_width_le' (List.mem_of_mem_take ha))
  have hlen_le : ((xs i).take j).length ≤ (encode (xs i)).width :=
    (List.length_take_le' j (xs i)).trans (list_len_le_width' (xs i))
  have hinit_len : (init i).coeffs.length ≤ (encode (init i)).width := by
    have h1 := list_len_le_width' (init i).coeffs
    have hw : (encode (init i)).width = (encode (init i).const).width + (encode (init i).coeffs).width + 1 := rfl
    omega
  have hw := width_affForm_of_size_bound (dim := max (init i).coeffs.length (dim i))
    (B := B + ((xs i).take j).length) htake.1 htake.2.1 htake.2.2
  set W := (X i).width + 2
  have hW2 : 2 ≤ W := by omega
  have hW_pow : ∀ {r}, r ≤ K0 → W ^ r ≤ W ^ K0 := fun hr => Nat.pow_le_pow_right (by omega) hr
  have h0 : (encode (init i)).width ≤ W ^ K0 := (hk0 i).trans (hW_pow (le_max_left _ _))
  have h1 : (encode (xs i)).width ≤ W ^ K0 := (hk1 i).trans (hW_pow ((le_max_left _ _).trans (le_max_right _ _)))
  have h2 : dim i ≤ W ^ K0 := (hkd i).trans (hW_pow ((le_max_right _ _).trans (le_max_right _ _)))
  set M := W ^ K0
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hdim_le : max (init i).coeffs.length (dim i) + 1 ≤ 2 * M := by omega
  have hB_le : B + ((xs i).take j).length + 6 ≤ 9 * M := by omega
  have hmul : (max (init i).coeffs.length (dim i) + 1) * (B + ((xs i).take j).length + 6) + 2 ≤ 20 * (M * M) := by
    have := Nat.mul_le_mul hdim_le hB_le
    have h18 : (2 * M) * (9 * M) = 18 * (M * M) := by ring
    have hM2 : 1 ≤ M * M := Nat.mul_pos hM1 hM1
    omega
  have h20 : 20 * (M * M) ≤ W ^ (2 * K0 + 6) := by
    have hpow : W ^ (2 * K0 + 6) = W ^ 6 * (M * M) := by dsimp only [M]; rw [pow_add, two_mul, pow_add]; ring
    have h64 : 20 ≤ W ^ 6 := by have : 2 ^ 6 ≤ W ^ 6 := Nat.pow_le_pow_left hW2 6; omega
    rw [hpow]; exact Nat.mul_le_mul_right _ h64
  exact hw.trans (hmul.trans h20)

theorem P_quadZero {I : Type} {X : I → Tree} {dim : I → ℕ}
    (hd : P X dim) (hsd : Small X dim) : P X (fun i => quadZero (dim i)) := by
  unfold quadZero
  have hz := P_replicate hd hsd (P.const X (0 : ℤ))
  exact P_mkQuadFormData (P.const X (0 : ℤ)) hz hz (P_replicate hd hsd hz)

theorem P_quadConst {I : Type} {X : I → Tree} {dim : I → ℕ} {c : I → ℤ}
    (hd : P X dim) (hsd : Small X dim) (hc : P X c) : P X (fun i => quadConst (dim i) (c i)) := by
  unfold quadConst
  have hz := P_replicate hd hsd (P.const X (0 : ℤ))
  exact P_mkQuadFormData hc hz hz (P_replicate hd hsd hz)

theorem P_quadAdd {I : Type} {X : I → Tree} {dim : I → ℕ} {p q : I → QuadFormData}
    (hd : P X dim) (hsd : Small X dim) (hp : P X p) (hq : P X q) :
    P X (fun i => quadAdd (dim i) (p i) (q i)) := by
  unfold quadAdd
  refine P_mkQuadFormData ((P.qf_const hp).iadd (P.qf_const hq))
    (P.ofFn hd hsd fun {_ _ _} hσ k hk =>
      (P_getD_int (P.qf_lin (hp.pull hσ)) hk (P.const _ 0)).iadd
        (P_getD_int (P.qf_lin (hq.pull hσ)) hk (P.const _ 0)))
    (P.ofFn hd hsd fun {_ _ _} hσ k hk =>
      (P_getD_int (P.qf_diagC2 (hp.pull hσ)) hk (P.const _ 0)).iadd
        (P_getD_int (P.qf_diagC2 (hq.pull hσ)) hk (P.const _ 0)))
    (P.ofFn hd hsd fun {_ _ _} hσ u hu =>
      P.ofFn (hd.pull hσ) (hsd.pull hσ) fun {_ _ _} hτ v hv =>
        (P_getD_int (P_getD_list_int (P.qf_cross (hp.pull (hσ.trans hτ))) (hu.pull hτ)) hv (P.const _ 0)).iadd
          (P_getD_int (P_getD_list_int (P.qf_cross (hq.pull (hσ.trans hτ))) (hu.pull hτ)) hv (P.const _ 0)))

theorem P_affMulToQuad {I : Type} {X : I → Tree} {dim : I → ℕ} {a b : I → AffForm}
    (hd : P X dim) (hsd : Small X dim) (ha : P X a) (hb : P X b) :
    P X (fun i => affMulToQuad (dim i) (a i) (b i)) := by
  unfold affMulToQuad
  refine P_mkQuadFormData ((P.af_const ha).imul (P.af_const hb))
    (P.ofFn hd hsd fun {_ _ _} hσ k hk =>
      let ai := P_getD_int (P.af_coeffs (ha.pull hσ)) hk (P.const _ 0)
      let bi := P_getD_int (P.af_coeffs (hb.pull hσ)) hk (P.const _ 0)
      (((P.af_const (ha.pull hσ)).imul bi).iadd ((P.af_const (hb.pull hσ)).imul ai)).iadd (ai.imul bi))
    (P.ofFn hd hsd fun {_ _ _} hσ k hk =>
      ((P.const _ (2 : ℤ)).imul (P_getD_int (P.af_coeffs (ha.pull hσ)) hk (P.const _ 0))).imul
        (P_getD_int (P.af_coeffs (hb.pull hσ)) hk (P.const _ 0)))
    (P.ofFn hd hsd fun {_ _ _} hσ u hu =>
      P.ofFn (hd.pull hσ) (hsd.pull hσ) fun {_ _ _} hτ v hv =>
        let hst := hσ.trans hτ
        let au := P_getD_int (P.af_coeffs (ha.pull hst)) (hu.pull hτ) (P.const _ 0)
        let av := P_getD_int (P.af_coeffs (ha.pull hst)) hv (P.const _ 0)
        let bu := P_getD_int (P.af_coeffs (hb.pull hst)) (hu.pull hτ) (P.const _ 0)
        let bv := P_getD_int (P.af_coeffs (hb.pull hst)) hv (P.const _ 0)
        ((hu.pull hτ).nlt hv).ite ((au.imul bv).iadd (av.imul bu)) (P.const _ 0))

theorem P_affSqToQuad {I : Type} {X : I → Tree} {dim : I → ℕ} {a : I → AffForm}
    (hd : P X dim) (hsd : Small X dim) (ha : P X a) :
    P X (fun i => affSqToQuad (dim i) (a i)) :=
  P_affMulToQuad hd hsd ha ha

private lemma quadForm_entry_size_le_width (q : QuadFormData) :
    q.const.natAbs.size ≤ (encode q).width ∧
    (∀ k, (q.lin.getD k 0).natAbs.size ≤ (encode q).width) ∧
    (∀ k, (q.diagC2.getD k 0).natAbs.size ≤ (encode q).width) ∧
    (∀ u v, ((q.cross.getD u []).getD v 0).natAbs.size ≤ (encode q).width) := by
  have hw_q : (encode q).width =
      ((encode q.const).width + (encode q.lin).width + 1) +
      ((encode q.diagC2).width + (encode q.cross).width + 1) + 1 := rfl
  refine ⟨(natAbs_size_le_width q.const).trans (by omega),
    fun k => by
      by_cases hk : k < q.lin.length
      · rw [List.getD_eq_getElem _ _ hk]
        exact (natAbs_size_le_width _).trans ((mem_list_width_le' (List.getElem_mem hk)).trans (by omega))
      · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hk)]; simp,
    fun k => by
      by_cases hk : k < q.diagC2.length
      · rw [List.getD_eq_getElem _ _ hk]
        exact (natAbs_size_le_width _).trans ((mem_list_width_le' (List.getElem_mem hk)).trans (by omega))
      · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hk)]; simp,
    fun u v => by
      by_cases hu : u < q.cross.length
      · rw [List.getD_eq_getElem _ _ hu]
        by_cases hv : v < (q.cross[u]'hu).length
        · rw [List.getD_eq_getElem _ _ hv]
          exact (natAbs_size_le_width _).trans
            ((mem_list_width_le' (List.getElem_mem hv)).trans ((mem_list_width_le' (List.getElem_mem hu)).trans (by omega)))
        · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hv)]; simp
      · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hu)]; simp⟩

private lemma width_quadForm_of_size_bound {dim B : ℕ} {q : QuadFormData}
    (hl : q.lin.length ≤ dim) (hd_l : q.diagC2.length ≤ dim) (hc_l : q.cross.length ≤ dim)
    (hcr_l : ∀ r ∈ q.cross, r.length ≤ dim)
    (hcb : q.const.natAbs.size ≤ B)
    (hlb : ∀ k, (q.lin.getD k 0).natAbs.size ≤ B)
    (hdb : ∀ k, (q.diagC2.getD k 0).natAbs.size ≤ B)
    (hcrb : ∀ u v, ((q.cross.getD u []).getD v 0).natAbs.size ≤ B) :
    (encode q).width ≤ (dim + 2) ^ 2 * (B + 8) + 20 := by
  have hwc : (encode q.const).width ≤ B + 5 := (width_int_le_natAbs_size q.const).trans (by omega)
  have hwl : (encode q.lin).width ≤ dim * (B + 6) + 1 :=
    (width_encode_list_le q.lin (w := B + 5) (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have h1 := hlb k; rw [List.getD_eq_getElem _ _ hk] at h1
      exact (width_int_le_natAbs_size _).trans (by omega))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (B + 5 + 1) hl) 1)
  have hwd : (encode q.diagC2).width ≤ dim * (B + 6) + 1 :=
    (width_encode_list_le q.diagC2 (w := B + 5) (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have h1 := hdb k; rw [List.getD_eq_getElem _ _ hk] at h1
      exact (width_int_le_natAbs_size _).trans (by omega))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (B + 5 + 1) hd_l) 1)
  have hwcr : (encode q.cross).width ≤ dim * (dim * (B + 6) + 2) + 1 := by
    refine (width_encode_list_le q.cross (w := dim * (B + 6) + 1) (fun r hr => ?_)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (dim * (B + 6) + 1 + 1) hc_l) 1)
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hr
    exact (width_encode_list_le _ (w := B + 5) (fun x hx => by
      obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hx
      have h1 := hcrb u v; rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv] at h1
      exact (width_int_le_natAbs_size _).trans (by omega))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (B + 5 + 1) (hcr_l _ (List.getElem_mem hu))) 1)
  have hq_enc : (encode q).width = ((encode q.const).width + (encode q.lin).width + 1) +
      ((encode q.diagC2).width + (encode q.cross).width + 1) + 1 := rfl
  rw [hq_enc]
  have hexp : (dim + 2) ^ 2 * (B + 8) =
      dim * (dim * (B + 6) + 2) + 2 * (dim * (B + 6)) + (B + 5) +
      2 * dim ^ 2 + 2 * dim * (B + 9) + 3 * B + 27 := by ring
  omega

/-- `BinaryPT.P` computability of `quadSum dim qs`. -/
theorem P_quadSum {I : Type} {X : I → Tree} {dim : I → ℕ} {qs : I → List QuadFormData}
    (hd : P X dim) (hsd : Small X dim) (hqs : P X qs) :
    P X (fun i => quadSum (dim i) (qs i)) := by
  unfold quadSum
  refine hqs.foldl_of_step (P_quadZero hd hsd)
    (by intro _ _ _ hσ _ _ _ ha hb; exact P_quadAdd (hd.pull hσ) (hsd.pull hσ) ha hb) ?_
  obtain ⟨_, k1, hk1_run⟩ := hqs
  have hk1 := fun i => (hk1_run i).out
  obtain ⟨kd, hkd⟩ := hsd
  let K0 := max k1 kd
  refine ⟨3 * K0 + 8, fun i j _ => ?_⟩
  set B := (encode (qs i)).width
  have hfold_sz : ∀ (l : List QuadFormData), (∀ q ∈ l, (encode q).width ≤ B) →
      let S := l.foldl (quadAdd (dim i)) (quadZero (dim i))
      S.lin.length ≤ dim i ∧ S.diagC2.length ≤ dim i ∧ S.cross.length ≤ dim i ∧
      (∀ r ∈ S.cross, r.length ≤ dim i) ∧
      S.const.natAbs.size ≤ B + l.length ∧
      (∀ k, (S.lin.getD k 0).natAbs.size ≤ B + l.length) ∧
      (∀ k, (S.diagC2.getD k 0).natAbs.size ≤ B + l.length) ∧
      (∀ u v, ((S.cross.getD u []).getD v 0).natAbs.size ≤ B + l.length) := by
    intro l hl; induction l using List.reverseRecOn with
    | nil =>
      refine ⟨by simp [quadZero], by simp [quadZero], by simp [quadZero],
        fun r hr => by simp [quadZero] at hr; simp [hr], by simp [quadZero],
        fun k => by by_cases hk : k < dim i <;> simp [quadZero, List.getD_eq_getElem?_getD, hk],
        fun k => by by_cases hk : k < dim i <;> simp [quadZero, List.getD_eq_getElem?_getD, hk],
        fun u v => by
          by_cases hu : u < dim i
          · by_cases hv : v < dim i <;> simp [quadZero, List.getD_eq_getElem?_getD, hu, hv]
          · simp [quadZero, List.getD_eq_getElem?_getD, hu]⟩
    | append_singleton l q ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
      obtain ⟨_, _, _, _, hc1, hl1, hd1, hcr1⟩ := ih fun y hy => hl y (List.mem_append_left _ hy)
      have hq_sz := quadForm_entry_size_le_width q
      have hq_w := hl q (by simp)
      refine ⟨by simp [quadAdd], by simp [quadAdd], by simp [quadAdd],
        fun r hr => by simp [quadAdd, List.mem_ofFn] at hr; obtain ⟨_, rfl⟩ := hr; simp,
        by
          dsimp only [quadAdd]
          have := natAbs_add_size_le (l.foldl (quadAdd (dim i)) (quadZero (dim i))).const q.const
          have := hq_sz.1; omega,
        fun k => by
          by_cases hk : k < dim i
          · simp only [quadAdd]; rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]; dsimp only
            have := natAbs_add_size_le ((l.foldl (quadAdd (dim i)) (quadZero (dim i))).lin.getD k 0) (q.lin.getD k 0)
            have := hl1 k; have := hq_sz.2.1 k; omega
          · simp [quadAdd, List.getD_eq_getElem?_getD, hk],
        fun k => by
          by_cases hk : k < dim i
          · simp only [quadAdd]; rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]; dsimp only
            have := natAbs_add_size_le ((l.foldl (quadAdd (dim i)) (quadZero (dim i))).diagC2.getD k 0) (q.diagC2.getD k 0)
            have := hd1 k; have := hq_sz.2.2.1 k; omega
          · simp [quadAdd, List.getD_eq_getElem?_getD, hk],
        fun u v => by
          by_cases hu : u < dim i
          · by_cases hv : v < dim i
            · simp only [quadAdd]
              have hrow : ((List.ofFn fun a : Fin (dim i) => List.ofFn fun b : Fin (dim i) =>
                  ((l.foldl (quadAdd (dim i)) (quadZero (dim i))).cross.getD a.val []).getD b.val 0 +
                    (q.cross.getD a.val []).getD b.val 0).getD u []) =
                  List.ofFn fun b : Fin (dim i) =>
                    ((l.foldl (quadAdd (dim i)) (quadZero (dim i))).cross.getD u []).getD b.val 0 +
                      (q.cross.getD u []).getD b.val 0 := by
                rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_ofFn]
              rw [hrow, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_ofFn]; dsimp only
              have := natAbs_add_size_le (((l.foldl (quadAdd (dim i)) (quadZero (dim i))).cross.getD u []).getD v 0)
                ((q.cross.getD u []).getD v 0)
              have := hcr1 u v; have := hq_sz.2.2.2 u v; omega
            · simp [quadAdd, List.getD_eq_getElem?_getD, hu, hv]
          · simp [quadAdd, List.getD_eq_getElem?_getD, hu]⟩
  have htake := hfold_sz ((qs i).take j) (fun q hq => mem_list_width_le' (List.mem_of_mem_take hq))
  have hlen_le : ((qs i).take j).length ≤ B := (List.length_take_le' j (qs i)).trans (list_len_le_width' (qs i))
  have hw := width_quadForm_of_size_bound htake.1 htake.2.1 htake.2.2.1 htake.2.2.2.1
    htake.2.2.2.2.1 htake.2.2.2.2.2.1 htake.2.2.2.2.2.2.1 htake.2.2.2.2.2.2.2
  set W := (X i).width + 2
  have hW2 : 2 ≤ W := by omega
  have hW_pow : ∀ {r}, r ≤ K0 → W ^ r ≤ W ^ K0 := fun hr => Nat.pow_le_pow_right (by omega) hr
  have h1 : B ≤ W ^ K0 := (hk1 i).trans (hW_pow (le_max_left _ _))
  have h2 : dim i ≤ W ^ K0 := (hkd i).trans (hW_pow (le_max_right _ _))
  set M := W ^ K0
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hd2 : dim i + 2 ≤ 3 * M := by omega
  have hB2 : B + ((qs i).take j).length + 8 ≤ 10 * M := by omega
  have hsq : (dim i + 2) ^ 2 ≤ 9 * (M * M) := by
    calc (dim i + 2) ^ 2 = (dim i + 2) * (dim i + 2) := sq _
      _ ≤ (3 * M) * (3 * M) := Nat.mul_le_mul hd2 hd2
      _ = 9 * (M * M) := by ring
  have hcub : (dim i + 2) ^ 2 * (B + ((qs i).take j).length + 8) + 20 ≤ 110 * (M * M * M) := by
    have hmul := Nat.mul_le_mul hsq hB2
    have hM3 : 1 ≤ M * M * M := Nat.mul_pos (Nat.mul_pos hM1 hM1) hM1
    have hr : 9 * (M * M) * (10 * M) = 90 * (M * M * M) := by ring
    omega
  have h110 : 110 * (M * M * M) ≤ W ^ (3 * K0 + 8) := by
    have hpow : W ^ (3 * K0 + 8) = W ^ 8 * (M * M * M) := by
      dsimp only [M]; rw [pow_add, show 3 * K0 = K0 + K0 + K0 by omega, pow_add, pow_add]; ring
    have h256 : 110 ≤ W ^ 8 := by have : 2 ^ 8 ≤ W ^ 8 := Nat.pow_le_pow_left hW2 8; omega
    rw [hpow]; exact Nat.mul_le_mul_right _ h256
  exact hw.trans (hcub.trans h110)

end AffAndQuadPT

/-! ## Section 3: `BinaryPT.P` for `GroupData.toSpec` Methods & `buildNodeInput` -/

section GroupBuildPT

/-- Computable mirror of `coneCoords g (decodeSectorCode g code)` directly from `code : ℕ`. -/
def coneCoordsOfCode (g code : ℕ) : List CoordInfo :=
  if code = 0 then [⟨g, true⟩, ⟨2 * g, false⟩]
  else if code - 1 < g then [⟨g, false⟩, ⟨code - 1, false⟩, ⟨2 * g - (code - 1), false⟩]
  else [⟨g, false⟩, ⟨g, false⟩, ⟨g, false⟩]

theorem coneCoordsOfCode_eq (g code : ℕ) :
    coneCoordsOfCode g code = coneCoords g (decodeSectorCode g code) := by
  unfold coneCoordsOfCode decodeSectorCode
  split_ifs <;> rfl

theorem P_coneCoordsOfCode {I : Type} {X : I → Tree} {g code : I → ℕ}
    (hg : P X g) (hcode : P X code) : P X (fun i => coneCoordsOfCode (g i) (code i)) := by
  unfold coneCoordsOfCode
  have h2g := (P.const X 2).nmul hg
  have hbr1 := (P_mkCoordInfo hg (P.const X true)).cons ((P_mkCoordInfo h2g (P.const X false)).cons (P.const X []))
  have hcm1 := hcode.nsub (P.const X 1)
  have hbr2 := (P_mkCoordInfo hg (P.const X false)).cons
    ((P_mkCoordInfo hcm1 (P.const X false)).cons
      ((P_mkCoordInfo (h2g.nsub hcm1) (P.const X false)).cons (P.const X [])))
  have hbr3 := (P_mkCoordInfo hg (P.const X false)).cons
    ((P_mkCoordInfo hg (P.const X false)).cons
      ((P_mkCoordInfo hg (P.const X false)).cons (P.const X [])))
  exact (hcode.eq (P.const X 0)).ite hbr1 ((hcm1.nlt hg).ite hbr2 hbr3)

theorem P_gd_coords {I : Type} {X : I → Tree} {gd : I → GroupData}
    (hgd : P X gd) (hsh0 : Small X (fun i => (gd i).h₀)) :
    P X (fun i => (gd i).toSpec.coords) := by
  have hrep := P_replicate (P_gd_h₀ hgd) hsh0 (P_mkCoordInfo (P_gd_g hgd) (P.const X false))
  have hfm := (P_gd_σCodes hgd).flatMap (f := fun i code => coneCoordsOfCode (gd i).g code) fun {_ _ _} hσ _ _ hc =>
    P_coneCoordsOfCode ((P_gd_g hgd).pull hσ) hc
  exact (hrep.append hfm).congr fun i => by
    unfold GroupSpec.coords GroupData.toSpec
    rw [List.flatMap_map]; congr 1
    exact List.flatMap_congr fun code _ => coneCoordsOfCode_eq (gd i).g code

theorem P_gd_numCoords {I : Type} {X : I → Tree} {gd : I → GroupData}
    (hgd : P X gd) (hsh0 : Small X (fun i => (gd i).h₀)) :
    P X (fun i => (gd i).toSpec.numCoords) :=
  (P_gd_coords hgd hsh0).length

theorem P_gd_totalDigitPairs {I : Type} {X : I → Tree} {gd : I → GroupData}
    (hgd : P X gd) (hsh0 : Small X (fun i => (gd i).h₀)) :
    P X (fun i => (gd i).toSpec.totalDigitPairs) :=
  ECSolve.Scalar.list_nsum ((P_gd_coords hgd hsh0).map fun {_ _ _} _ _ _ hc => P_ci_levels hc)

theorem P_gd_dim {I : Type} {X : I → Tree} {gd : I → GroupData}
    (hgd : P X gd) (hsh0 : Small X (fun i => (gd i).h₀)) :
    P X (fun i => (gd i).toSpec.dim) :=
  ((P_gd_k₀ hgd).nadd (P_gd_numCoords hgd hsh0)).nadd ((P.const X 2).nmul (P_gd_totalDigitPairs hgd hsh0))

theorem P_gd_digitPairOffset {I : Type} {X : I → Tree} {gd : I → GroupData} {c : I → ℕ}
    (hgd : P X gd) (hsh0 : Small X (fun i => (gd i).h₀)) (hc : P X c) :
    P X (fun i => (gd i).toSpec.digitPairOffset (c i)) := by
  unfold GroupSpec.digitPairOffset
  exact ECSolve.Scalar.list_nsum (((P_gd_coords hgd hsh0).take hc).map fun {_ _ _} _ _ _ hci => P_ci_levels hci)

theorem P_gd_effVAff {I : Type} {X : I → Tree} {gd : I → GroupData} {c t : I → ℕ}
    (hgd : P X gd) (hsh0 : Small X (fun i => (gd i).h₀))
    (hsdim : Small X (fun i => (gd i).toSpec.dim)) (hsg : Small X (fun i => (gd i).g))
    (hc : P X c) (ht : P X t) :
    P X (fun i => (gd i).toSpec.effVAff (c i) (t i)) := by
  have hcoords := P_gd_coords hgd hsh0
  have hdim := P_gd_dim hgd hsh0
  have hnc := P_gd_numCoords hgd hsh0
  have hopt := hcoords.get? hc
  refine hopt.optionCases
    (fun hσ hn => ((P_affZero hdim hsdim).pull hσ).congr fun j => by unfold GroupSpec.effVAff; rw [hn j])
    (fun {J Y σ} hσ {info} hinfo_eq hinfo => ?_)
  have hdim' := hdim.pull hσ
  have hsdim' := hsdim.pull hσ
  have hdV := fun (lv : J → ℕ) (hlv : P Y lv) =>
    (((P_gd_k₀ (hgd.pull hσ)).nadd (hnc.pull hσ)).nadd
      ((P.const Y 2).nmul ((P_gd_digitPairOffset (hgd.pull hσ) (hsh0.pull hσ) (hc.pull hσ)).nadd hlv)))
  have htop := (P_gd_k₀ (hgd.pull hσ)).nadd (hc.pull hσ)
  have hcond := (P_ci_isFrontL hinfo).band ((ht.pull hσ).eq (P.const Y 0))
  have hbase := P_affAdd hdim' hsdim' (P_affConst hdim' hsdim' (P.const Y (1 : ℤ)))
    (P_affScale hdim' hsdim' (P.const Y (2 : ℤ)) (P_affVar hdim' hsdim' (hdV (fun _ => 0) (P.const Y 0))))
  have hsubTop := P_affSub hdim' hsdim' hbase (P_affVar hdim' hsdim' htop)
  have hlv_sm : Small Y (fun j => (info j).levels - 1) := by
    refine (((Small.const Y 2).mul (hsg.pull hσ))).mono fun j => ?_
    have hmem : info j ∈ (gd (σ j)).toSpec.coords := by
      obtain ⟨hl, hget⟩ := List.getElem?_eq_some_iff.mp (hinfo_eq j); rw [← hget]; exact List.getElem_mem hl
    unfold GroupSpec.coords GroupData.toSpec at hmem
    simp only [List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_map] at hmem
    rcases hmem with ⟨_, heq⟩ | ⟨code, _, hsc⟩
    · rw [heq]; dsimp only; omega
    · cases code with
      | front =>
        simp [coneCoords] at hsc
        rcases hsc with h | h
        · rw [h]; dsimp only; omega
        · rw [h]; dsimp only; omega
      | middle k => have := k.isLt; simp [coneCoords] at hsc; rcases hsc with h | h | h <;> (rw [h]; dsimp only; omega)
      | back => simp [coneCoords] at hsc; rw [hsc]; dsimp only; omega
  have hterms : P Y (fun j => (List.range ((info j).levels - 1)).map fun k =>
      affVar (gd (σ j)).toSpec.dim ((gd (σ j)).toSpec.digitVVar (c (σ j)) (k + 1))) :=
    (((P_ci_levels hinfo).nsub (P.const Y 1)).range hlv_sm).map fun {_ _ _} hτ k _ hk =>
      P_affVar (hdim'.pull hτ) (hsdim'.pull hτ)
        (((P_gd_k₀ (hgd.pull (hσ.trans hτ))).nadd (hnc.pull (hσ.trans hτ))).nadd
          ((P.const _ 2).nmul ((P_gd_digitPairOffset (hgd.pull (hσ.trans hτ)) (hsh0.pull (hσ.trans hτ)) (hc.pull (hσ.trans hτ))).nadd
            (hk.nadd (P.const _ 1)))))
  have hfold := (P_affFoldSub hdim' hsdim' hsubTop hterms).congr fun j => by
    rw [List.foldl_map]
  have hplain := P_affVar hdim' hsdim' (hdV (fun j => t (σ j)) (ht.pull hσ))
  exact ((hcond.eq (P.const Y true)).ite hfold hplain).congr fun j => by
    unfold GroupSpec.effVAff; rw [hinfo_eq j]; dsimp only
    by_cases h : (info j).isFrontL = true ∧ t (σ j) = 0
    · simp [h, GroupSpec.topVar, GroupSpec.digitVVar, GroupData.toSpec]
    · simp [h, Bool.and_eq_true, GroupSpec.digitVVar, GroupData.toSpec]

theorem P_gd_effWAff {I : Type} {X : I → Tree} {gd : I → GroupData} {c t : I → ℕ}
    (hgd : P X gd) (hsh0 : Small X (fun i => (gd i).h₀))
    (hsdim : Small X (fun i => (gd i).toSpec.dim)) (hc : P X c) (ht : P X t) :
    P X (fun i => (gd i).toSpec.effWAff (c i) (t i)) := by
  unfold GroupSpec.effWAff GroupSpec.digitWVar
  exact P_affVar (P_gd_dim hgd hsh0) hsdim
    ((((P_gd_k₀ hgd).nadd (P_gd_numCoords hgd hsh0)).nadd
      ((P.const X 2).nmul ((P_gd_digitPairOffset hgd hsh0 hc).nadd ht))).nadd (P.const X 1))

theorem P_gd_coordAff {I : Type} {X : I → Tree} {gd : I → GroupData} {c : I → ℕ}
    (hgd : P X gd) (hsh0 : Small X (fun i => (gd i).h₀))
    (hsdim : Small X (fun i => (gd i).toSpec.dim)) (hsg : Small X (fun i => (gd i).g))
    (hc : P X c) :
    P X (fun i => (gd i).toSpec.coordAff (c i)) := by
  have hcoords := P_gd_coords hgd hsh0
  have hdim := P_gd_dim hgd hsh0
  have hopt := hcoords.get? hc
  refine hopt.optionCases
    (fun hσ hn => ((P_affZero hdim hsdim).pull hσ).congr fun j => by unfold GroupSpec.coordAff; rw [hn j])
    (fun {J Y σ} hσ {info} hinfo_eq hinfo => ?_)
  have hdim' := hdim.pull hσ
  have hsdim' := hsdim.pull hσ
  have hlv_sm : Small Y (fun j => (info j).levels) := by
    refine ((Small.const Y 2).mul (hsg.pull hσ)).mono fun j => ?_
    have hmem : info j ∈ (gd (σ j)).toSpec.coords := by
      obtain ⟨hl, hget⟩ := List.getElem?_eq_some_iff.mp (hinfo_eq j); rw [← hget]; exact List.getElem_mem hl
    unfold GroupSpec.coords GroupData.toSpec at hmem
    simp only [List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_map] at hmem
    rcases hmem with ⟨_, heq⟩ | ⟨code, _, hsc⟩
    · rw [heq]; dsimp only; omega
    · cases code with
      | front =>
        simp [coneCoords] at hsc
        rcases hsc with h | h
        · rw [h]; dsimp only; omega
        · rw [h]
      | middle k => have := k.isLt; simp [coneCoords] at hsc; rcases hsc with h | h | h <;> (rw [h]; dsimp only; omega)
      | back => simp [coneCoords] at hsc; rw [hsc]; dsimp only; omega
  have hA' := P_gd_A (hgd.pull hσ)
  have hB' : P Y (fun j => (gd (σ j)).toSpec.B) :=
    ((hA'.nmul hA').congr fun _ => (sq _).symm).nadd (P.const Y 1)
  have htop := P_affScale hdim' hsdim' (hB'.intCast.ipow (P_ci_levels hinfo) hlv_sm)
    (P_affVar hdim' hsdim' ((P_gd_k₀ (hgd.pull hσ)).nadd (hc.pull hσ)))
  have hterms : P Y (fun j => (List.range (info j).levels).map fun lv =>
      affScale (gd (σ j)).toSpec.dim (((gd (σ j)).toSpec.B : ℤ) ^ lv)
        (affAdd (gd (σ j)).toSpec.dim ((gd (σ j)).toSpec.effVAff (c (σ j)) lv)
          (affScale (gd (σ j)).toSpec.dim ((gd (σ j)).toSpec.A : ℤ) ((gd (σ j)).toSpec.effWAff (c (σ j)) lv)))) := by
    refine ((P_ci_levels hinfo).range hlv_sm).map fun {L Z τ} hτ lv hlv_mem hlv => ?_
    have hst := hσ.trans hτ
    have hlv_sm' : Small Z lv := (hlv_sm.pull hτ).mono fun u => (List.mem_range.mp (hlv_mem u)).le
    have hV := P_gd_effVAff (hgd.pull hst) (hsh0.pull hst) (hsdim.pull hst) (hsg.pull hst) (hc.pull hst) hlv
    have hW := P_gd_effWAff (hgd.pull hst) (hsh0.pull hst) (hsdim.pull hst) (hc.pull hst) hlv
    have hdig := P_affAdd (hdim'.pull hτ) (hsdim'.pull hτ) hV
      (P_affScale (hdim'.pull hτ) (hsdim'.pull hτ) (hA'.pull hτ).intCast hW)
    exact P_affScale (hdim'.pull hτ) (hsdim'.pull hτ) ((hB'.pull hτ).intCast.ipow hlv hlv_sm') hdig
  exact (P_affFoldAdd hdim' hsdim' htop hterms).congr fun j => by
    unfold GroupSpec.coordAff; rw [hinfo_eq j, List.foldl_map]; rfl

theorem P_gd_frontLAff {I : Type} {X : I → Tree} {gd : I → GroupData} {c : I → ℕ}
    (hgd : P X gd) (hsh0 : Small X (fun i => (gd i).h₀))
    (hsdim : Small X (fun i => (gd i).toSpec.dim)) (hsg : Small X (fun i => (gd i).g))
    (hc : P X c) :
    P X (fun i => (gd i).toSpec.frontLAff (c i)) := by
  have hcoords := P_gd_coords hgd hsh0
  have hdim := P_gd_dim hgd hsh0
  have hnc := P_gd_numCoords hgd hsh0
  have hopt := hcoords.get? hc
  refine hopt.optionCases
    (fun hσ hn => ((P_affZero hdim hsdim).pull hσ).congr fun j => by unfold GroupSpec.frontLAff; rw [hn j])
    (fun {J Y σ} hσ {info} hinfo_eq hinfo => ?_)
  have hdim' := hdim.pull hσ
  have hsdim' := hsdim.pull hσ
  have hlv_sm : Small Y (fun j => (info j).levels) := by
    refine ((Small.const Y 2).mul (hsg.pull hσ)).mono fun j => ?_
    have hmem : info j ∈ (gd (σ j)).toSpec.coords := by
      obtain ⟨hl, hget⟩ := List.getElem?_eq_some_iff.mp (hinfo_eq j); rw [← hget]; exact List.getElem_mem hl
    unfold GroupSpec.coords GroupData.toSpec at hmem
    simp only [List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_map] at hmem
    rcases hmem with ⟨_, heq⟩ | ⟨code, _, hsc⟩
    · rw [heq]; dsimp only; omega
    · cases code with
      | front =>
        simp [coneCoords] at hsc
        rcases hsc with h | h
        · rw [h]; dsimp only; omega
        · rw [h]
      | middle k => have := k.isLt; simp [coneCoords] at hsc; rcases hsc with h | h | h <;> (rw [h]; dsimp only; omega)
      | back => simp [coneCoords] at hsc; rw [hsc]; dsimp only; omega
  have hA' := P_gd_A (hgd.pull hσ)
  have hAhalf : P Y (fun j => (((gd (σ j)).A / 2 : ℕ) : ℤ)) := (hA'.ndiv (P.const Y 2)).intCast
  have hB' : P Y (fun j => (gd (σ j)).toSpec.B) :=
    ((hA'.nmul hA').congr fun _ => (sq _).symm).nadd (P.const Y 1)
  have hhalfPow : ∀ {L : Type} {Z : L → Tree} {τ : L → J} (hτ : TraceCRT.BinaryPT.Sub Y Z τ)
      {e : L → ℕ} (he : P Z e) (hse : Small Z e),
      P Z (fun u => (((gd (σ (τ u))).toSpec.B : ℤ) ^ e u - 1) / 2) := fun {L Z τ} hτ {e} he hse =>
    ((((hB'.pull hτ).npow he hse).nsub (P.const _ 1)).ndiv (P.const _ 2)).intCast |>.congr fun u => by
      have hB1 : 1 ≤ (gd (σ (τ u))).toSpec.B ^ e u := Nat.one_le_pow _ _ (by unfold GroupSpec.B; omega)
      have hsub : ((gd (σ (τ u))).toSpec.B : ℤ) ^ e u - 1 = (((gd (σ (τ u))).toSpec.B ^ e u - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hB1, Nat.cast_pow, Nat.cast_one]
      rw [hsub]; omega
  have hdV0 : P Y (fun j => (gd (σ j)).toSpec.digitVVar (c (σ j)) 0) :=
    ((P_gd_k₀ (hgd.pull hσ)).nadd (hnc.pull hσ)).nadd
      ((P.const Y 2).nmul ((P_gd_digitPairOffset (hgd.pull hσ) (hsh0.pull hσ) (hc.pull hσ)).nadd (P.const Y 0)))
  have hinit := P_affAdd hdim' hsdim'
    (P_affAdd hdim' hsdim' (P_affConst hdim' hsdim' (P.const Y 1)) (P_affVar hdim' hsdim' hdV0))
    (P_affAdd hdim' hsdim'
      (P_affScale hdim' hsdim' hAhalf (P_gd_effWAff (hgd.pull hσ) (hsh0.pull hσ) hsdim' (hc.pull hσ) (P.const Y 0)))
      (P_affScale hdim' hsdim' (hhalfPow (P.input Y) (P_ci_levels hinfo) hlv_sm)
        (P_affVar hdim' hsdim' ((P_gd_k₀ (hgd.pull hσ)).nadd (hc.pull hσ)))))
  have hlv1_sm : Small Y (fun j => (info j).levels - 1) := hlv_sm.mono fun j => Nat.sub_le _ _
  have hterms : P Y (fun j => (List.range ((info j).levels - 1)).map fun k =>
      let t := k + 1
      affAdd (gd (σ j)).toSpec.dim
        (affScale (gd (σ j)).toSpec.dim ((((gd (σ j)).toSpec.B : ℤ) ^ t - 1) / 2)
          (affVar (gd (σ j)).toSpec.dim ((gd (σ j)).toSpec.digitVVar (c (σ j)) t)))
        (affScale (gd (σ j)).toSpec.dim (((gd (σ j)).toSpec.B : ℤ) ^ t * (((gd (σ j)).A / 2 : ℕ) : ℤ))
          ((gd (σ j)).toSpec.effWAff (c (σ j)) t))) := by
    refine (((P_ci_levels hinfo).nsub (P.const Y 1)).range hlv1_sm).map fun {L Z τ} hτ k hk_mem hk => ?_
    have hst := hσ.trans hτ
    have ht := hk.nadd (P.const Z 1)
    have hst_sm : Small Z (fun u => k u + 1) :=
      ((hlv1_sm.pull hτ).mono fun u => (List.mem_range.mp (hk_mem u)).le).succ
    have hdVt : P Z (fun u => (gd (σ (τ u))).toSpec.digitVVar (c (σ (τ u))) (k u + 1)) :=
      ((P_gd_k₀ (hgd.pull hst)).nadd (hnc.pull hst)).nadd
        ((P.const Z 2).nmul ((P_gd_digitPairOffset (hgd.pull hst) (hsh0.pull hst) (hc.pull hst)).nadd ht))
    exact P_affAdd (hdim'.pull hτ) (hsdim'.pull hτ)
      (P_affScale (hdim'.pull hτ) (hsdim'.pull hτ) (hhalfPow hτ ht hst_sm)
        (P_affVar (hdim'.pull hτ) (hsdim'.pull hτ) hdVt))
      (P_affScale (hdim'.pull hτ) (hsdim'.pull hτ)
        (((hB'.pull hτ).intCast.ipow ht hst_sm).imul (hAhalf.pull hτ))
        (P_gd_effWAff (hgd.pull hst) (hsh0.pull hst) (hsdim'.pull hτ) (hc.pull hst) ht))
  exact (P_affFoldAdd hdim' hsdim' hinit hterms).congr fun j => by
    unfold GroupSpec.frontLAff; rw [hinfo_eq j, List.foldl_map]; rfl

theorem P_gd_coneCoordStart {I : Type} {X : I → Tree} {gd : I → GroupData} {ν : I → ℕ}
    (hgd : P X gd) (hν : P X ν) : P X (fun i => (gd i).toSpec.coneCoordStart (ν i)) := by
  have hsum := ECSolve.Scalar.list_nsum (((P_gd_σCodes hgd).take hν).map
    (f := fun i code => (coneCoordsOfCode (gd i).g code).length)
    fun {_ _ _} hσ _ _ hc => (P_coneCoordsOfCode ((P_gd_g hgd).pull hσ) hc).length)
  exact ((P_gd_h₀ hgd).nadd hsum).congr fun i => by
    unfold GroupSpec.coneCoordStart GroupData.toSpec
    rw [← List.map_take, List.map_map]; congr 1
    exact congrArg List.sum (List.map_congr_left fun code _ => by simp [coneCoordsOfCode_eq])

theorem P_gd_coneTripleAff {I : Type} {X : I → Tree} {gd : I → GroupData} {ν : I → ℕ}
    (hgd : P X gd) (hsh0 : Small X (fun i => (gd i).h₀))
    (hsdim : Small X (fun i => (gd i).toSpec.dim)) (hsg : Small X (fun i => (gd i).g))
    (hν : P X ν) :
    P X (fun i => (gd i).toSpec.coneTripleAff (ν i)) := by
  have hdim := P_gd_dim hgd hsh0
  have hc0 := P_gd_coneCoordStart hgd hν
  have hb := (P_getD_nat (P_gd_b_cone hgd) hν (P.const X 1)).intCast
  have hlA := P_gd_frontLAff hgd hsh0 hsdim hsg hc0
  have hcA0 := P_gd_coordAff hgd hsh0 hsdim hsg hc0
  have hcA1 := P_gd_coordAff hgd hsh0 hsdim hsg (hc0.nadd (P.const X 1))
  have hcA2 := P_gd_coordAff hgd hsh0 hsdim hsg (hc0.nadd (P.const X 2))
  have hfr := hlA.pair ((P_affZero hdim hsdim).pair (P_affSub hdim hsdim hcA1 (P_affScale hdim hsdim hb hlA)))
  have hmb := hcA0.pair (hcA1.pair hcA2)
  have hnone := (P_affZero hdim hsdim).pair ((P_affZero hdim hsdim).pair (P_affZero hdim hsdim))
  have hopt := (P_gd_σCodes hgd).get? hν
  refine hopt.optionCases
    (fun hσ hn => (hnone.pull hσ).congr fun j => by
      unfold GroupSpec.coneTripleAff GroupData.toSpec; rw [List.getElem?_map, hn j]; rfl)
    (fun {_ _ _} hσ {code} hcode_eq hcode =>
      ((hcode.eq (P.const _ 0)).ite (hfr.pull hσ) (hmb.pull hσ)).congr fun j => by
        unfold GroupSpec.coneTripleAff GroupData.toSpec
        rw [List.getElem?_map, hcode_eq j]
        simp only [Option.map_some, decodeSectorCode]
        split_ifs <;> rfl)

theorem P_gd_affIntervals {I : Type} {X : I → Tree} {gd : I → GroupData} {C mask : I → ℕ}
    (hgd : P X gd) (hsh0 : Small X (fun i => (gd i).h₀))
    (hsdim : Small X (fun i => (gd i).toSpec.dim)) (hsg : Small X (fun i => (gd i).g))
    (hC : P X C) (hmask : P X mask) :
    P X (fun i => (gd i).toSpec.affIntervals (C i) (decodeTauMask (gd i).toSpec.σ.length (mask i))) := by
  have hσ := P_gd_σCodes hgd
  refine ((hσ.length.range hσ.length_small).map
    (f := fun i ν => (gd i).toSpec.coneAffInterval (C i) ν ((mask i).testBit ν))
    fun {J Y τ} hτ ν hν_mem hν => ?_).congr fun i => by
    unfold GroupSpec.affIntervals GroupData.toSpec
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, decodeTauMask]
  have hgd' := hgd.pull hτ
  have hdim' := P_gd_dim hgd' (hsh0.pull hτ)
  have hsdim' := hsdim.pull hτ
  have hsg' := hsg.pull hτ
  have hν_sm : Small Y ν := (hσ.length_small.pull hτ).mono fun j => (List.mem_range.mp (hν_mem j)).le
  have hbit : P Y (fun j => (mask (τ j)).testBit (ν j)) := by
    have hpow := (P.const Y 2).npow hν hν_sm
    exact (((hmask.pull hτ).ndiv hpow).nmod (P.const Y 2)).eq (P.const Y 1) |>.congr fun j => by
      simp [Nat.testBit_eq_decide_div_mod_eq]
  have htri := P_gd_coneTripleAff hgd' (hsh0.pull hτ) hsdim' hsg' hν
  have hnuA := htri.snd.fst
  have hkA := htri.snd.snd
  have hA' := P_gd_A hgd'
  have hB' : P Y (fun j => (gd (τ j)).toSpec.B) :=
    ((hA'.nmul hA').congr fun _ => (sq _).symm).nadd (P.const Y 1)
  have h8K : P Y (fun j => 8 * ((gd (τ j)).K_deg : ℤ)) :=
    (P.const Y (8 : ℤ)).imul (P_gd_K_deg hgd').intCast
  have htwoK1 := P_affAdd hdim' hsdim' (P_affScale hdim' hsdim' (P.const Y 2) hkA)
    (P_affConst hdim' hsdim' (P.const Y 1))
  have hopt := (P_gd_σCodes hgd').get? hν
  have hlin : P Y (fun j =>
      let (_, nuA, kA) := (gd (τ j)).toSpec.coneTripleAff (ν j)
      let Bz : ℤ := ((gd (τ j)).toSpec.B : ℤ)
      let Kz : ℤ := ((gd (τ j)).K_deg : ℤ)
      let twoK1 : AffForm := affAdd (gd (τ j)).toSpec.dim (affScale (gd (τ j)).toSpec.dim 2 kA) (affConst (gd (τ j)).toSpec.dim 1)
      let bit := (mask (τ j)).testBit (ν j)
      match (gd (τ j)).toSpec.σ[ν j]? with
      | some .front => kA
      | some (.middle k) =>
        let pow := if bit then Bz ^ (2 * (k.val + 1)) else Bz ^ (2 * k.val)
        affSub (gd (τ j)).toSpec.dim (affScale (gd (τ j)).toSpec.dim (8 * Kz) nuA) (affScale (gd (τ j)).toSpec.dim pow twoK1)
      | some .back =>
        if bit then affSub (gd (τ j)).toSpec.dim (affConst (gd (τ j)).toSpec.dim (-1)) kA
        else affSub (gd (τ j)).toSpec.dim (affScale (gd (τ j)).toSpec.dim (8 * Kz) nuA) (affScale (gd (τ j)).toSpec.dim (Bz ^ (2 * (gd (τ j)).g)) twoK1)
      | none => affConst (gd (τ j)).toSpec.dim 0) := by
    refine hopt.optionCases
      (fun hσ hn => ((P_affConst hdim' hsdim' (P.const Y 0)).pull hσ).congr fun u => by
        unfold GroupData.toSpec; rw [List.getElem?_map, hn u]; rfl)
      (fun {L Z σ} hσ {code} hcode_eq hcode => ?_)
    have hdim'' := hdim'.pull hσ
    have hsdim'' := hsdim'.pull hσ
    have hB'' := hB'.pull hσ
    have h8K'' := h8K.pull hσ
    have hnu'' := hnuA.pull hσ
    have hk'' := hkA.pull hσ
    have htwo'' := htwoK1.pull hσ
    have hbit'' := hbit.pull hσ
    have hg'' := (P_gd_g hgd').pull hσ
    have hsg'' := hsg'.pull hσ
    have hcm1 := hcode.nsub (P.const Z 1)
    have hbit''_dec := hbit''.eq (P.const Z true)
    have hmid_exp : P Z (fun u => if (mask (τ (σ u))).testBit (ν (σ u)) then 2 * (min (code u - 1) (gd (τ (σ u))).g + 1)
        else 2 * min (code u - 1) (gd (τ (σ u))).g) := by
      have hmin := (hcm1.nle hg'').ite hcm1 hg''
      exact hbit''_dec.ite ((P.const Z 2).nmul (hmin.nadd (P.const Z 1))) ((P.const Z 2).nmul hmin)
    have hmid_exp_sm : Small Z (fun u => if (mask (τ (σ u))).testBit (ν (σ u)) then 2 * (min (code u - 1) (gd (τ (σ u))).g + 1)
        else 2 * min (code u - 1) (gd (τ (σ u))).g) := by
      refine ((Small.const Z 2).mul (hsg''.succ)).mono fun u => ?_
      split_ifs <;> omega
    have hmid_aff := P_affSub hdim'' hsdim''
      (P_affScale hdim'' hsdim'' h8K'' hnu'')
      (P_affScale hdim'' hsdim'' (hB''.intCast.ipow hmid_exp hmid_exp_sm) htwo'')
    have h2g_sm : Small Z (fun u => 2 * (gd (τ (σ u))).g) := (Small.const Z 2).mul hsg''
    have hback_aff := hbit''_dec.ite
      (P_affSub hdim'' hsdim'' (P_affConst hdim'' hsdim'' (P.const Z (-1))) hk'')
      (P_affSub hdim'' hsdim'' (P_affScale hdim'' hsdim'' h8K'' hnu'')
        (P_affScale hdim'' hsdim'' (hB''.intCast.ipow ((P.const Z 2).nmul hg'') h2g_sm) htwo''))
    exact ((hcode.eq (P.const Z 0)).ite hk'' ((hcm1.nlt hg'').ite hmid_aff hback_aff)).congr fun u => by
      unfold GroupData.toSpec; rw [List.getElem?_map, hcode_eq u]
      dsimp only [Option.map_some, decodeSectorCode]
      by_cases h0 : code u = 0
      · simp [h0]
      · by_cases hlt : code u - 1 < (gd (τ (σ u))).g
        · have hmin_eq : min (code u - 1) (gd (τ (σ u))).g = code u - 1 := Nat.min_eq_left hlt.le
          simp only [h0, hlt, ↓reduceIte, ↓reduceDIte, hmin_eq]
          cases (mask (τ (σ u))).testBit (ν (σ u)) <;> simp
        · simp [h0, hlt]
  exact (P_mkAffIntervalData (P.af_const hlin) (P.af_coeffs hlin) (P.const Y 0)
    (P_affAbsBound hdim' hsdim' (hC.pull hτ) hlin)).congr fun j => by
      dsimp only
      unfold GroupSpec.coneAffInterval
      cases (gd (τ j)).toSpec.σ[ν j]? with
      | none => simp
      | some sc => cases sc <;> simp [GroupData.toSpec]

theorem P_gd_signAff {I : Type} {X : I → Tree} {gd : I → GroupData} {mask : I → ℕ}
    (hgd : P X gd) (hsh0 : Small X (fun i => (gd i).h₀))
    (hsdim : Small X (fun i => (gd i).toSpec.dim)) (hsg : Small X (fun i => (gd i).g))
    (hmask : P X mask) :
    P X (fun i => (gd i).toSpec.signAff (decodeTauMask (gd i).toSpec.σ.length (mask i))) := by
  have hdim := P_gd_dim hgd hsh0
  have hordTerms : P X (fun i => (List.range (gd i).h₀).map fun μ => (gd i).toSpec.coordAff μ) :=
    ((P_gd_h₀ hgd).range hsh0).map fun {_ _ _} hσ _ _ hμ =>
      P_gd_coordAff (hgd.pull hσ) (hsh0.pull hσ) (hsdim.pull hσ) (hsg.pull hσ) hμ
  have hord := (P_affFoldAdd hdim hsdim (P_affZero hdim hsdim) hordTerms).congr fun i => by
    rw [List.foldl_map]
  have hσ := P_gd_σCodes hgd
  have hconeTerms : P X (fun i => (List.range (gd i).σCodes.length).map fun ν =>
      let (lA, nuA, _) := (gd i).toSpec.coneTripleAff ν
      let extra := if (mask i).testBit ν then affConst (gd i).toSpec.dim 1 else affZero (gd i).toSpec.dim
      affAdd (gd i).toSpec.dim (affAdd (gd i).toSpec.dim lA nuA) extra) := by
    refine (hσ.length.range hσ.length_small).map fun {J Y τ} hτ ν hν_mem hν => ?_
    have hgd' := hgd.pull hτ
    have hdim' := hdim.pull hτ
    have hsdim' := hsdim.pull hτ
    have hν_sm : Small Y ν := (hσ.length_small.pull hτ).mono fun j => (List.mem_range.mp (hν_mem j)).le
    have hbit : P Y (fun j => (mask (τ j)).testBit (ν j)) := by
      have hpow := (P.const Y 2).npow hν hν_sm
      exact (((hmask.pull hτ).ndiv hpow).nmod (P.const Y 2)).eq (P.const Y 1) |>.congr fun j => by
        simp [Nat.testBit_eq_decide_div_mod_eq]
    have htri := P_gd_coneTripleAff hgd' (hsh0.pull hτ) hsdim' (hsg.pull hτ) hν
    have hextra := (hbit.eq (P.const Y true)).ite (P_affConst hdim' hsdim' (P.const Y 1)) (P_affZero hdim' hsdim')
    exact P_affAdd hdim' hsdim' (P_affAdd hdim' hsdim' htri.fst htri.snd.fst) hextra
  exact (P_affFoldAdd hdim hsdim hord hconeTerms).congr fun i => by
    unfold GroupSpec.signAff GroupData.toSpec
    rw [List.foldl_map]
    have hfin : (List.finRange ((gd i).σCodes.map (decodeSectorCode (gd i).g)).length).map Fin.val =
        List.range (gd i).σCodes.length := by
      simp [List.length_map]
    rw [← hfin, List.foldl_map]; rfl

theorem P_gd_quadTables {I : Type} {X : I → Tree} {gd : I → GroupData} {M₀ : I → ℕ}
    (hgd : P X gd) (hM₀ : P X M₀)
    (hsk0 : Small X (fun i => (gd i).k₀))
    (hsh0 : Small X (fun i => (gd i).h₀))
    (hsdim : Small X (fun i => (gd i).toSpec.dim))
    (hsg : Small X (fun i => (gd i).g))
    (hsA : Small X (fun i => (gd i).A))
    (hsJ : Small X (fun i => (gd i).J_sh))
    (hsV : Small X (fun i => (gd i).V_top)) :
    P X (fun i => (gd i).toSpec.quadTables (M₀ i)) := by
  have hdim := P_gd_dim hgd hsh0
  have hcoords := P_gd_coords hgd hsh0
  have hnc := P_gd_numCoords hgd hsh0
  have hsnc : Small X (fun i => (gd i).toSpec.numCoords) := hcoords.length_small
  have hsphere : P X (fun i => (gd i).toSpec.sphereTable) := by
    unfold GroupSpec.sphereTable
    have hqs := ((P_gd_k₀ hgd).range hsk0).map (f := fun i k => affSqToQuad (gd i).toSpec.dim (affVar (gd i).toSpec.dim k)) fun {_ _ _} hσ _ _ hk =>
      P_affSqToQuad (hdim.pull hσ) (hsdim.pull hσ) (P_affVar (hdim.pull hσ) (hsdim.pull hσ) hk)
    have hwts := P.ofFn ((P_gd_J_sh hgd).nadd (P.const X 1)) hsJ.succ
      (f := fun i (u : Fin ((gd i).J_sh + 1)) => if u.val = (gd i).J_sh then (1 : ℤ) else 0)
      fun {_ _ _} hσ u hu =>
        let hu_val : P _ (fun j => (u j).val) := P.of_raw hu.raw
        (hu_val.eq ((P_gd_J_sh hgd).pull hσ)).ite (P.const _ (1 : ℤ)) (P.const _ (0 : ℤ))
    exact P_mkQuadTableData (P_quadSum hdim hsdim hqs) (P_gd_J_sh hgd) hwts
  have htop : P X (fun i => (gd i).toSpec.topBallTable) := by
    unfold GroupSpec.topBallTable GroupSpec.topVar
    have hqs := (hnc.range hsnc).map (f := fun i c => affSqToQuad (gd i).toSpec.dim (affVar (gd i).toSpec.dim ((gd i).k₀ + c))) fun {_ _ _} hσ _ _ hc =>
      P_affSqToQuad (hdim.pull hσ) (hsdim.pull hσ)
        (P_affVar (hdim.pull hσ) (hsdim.pull hσ) (((P_gd_k₀ hgd).pull hσ).nadd hc))
    have hwts := P_replicate ((P_gd_V_top hgd).nadd (P.const X 1)) hsV.succ (P.const X (1 : ℤ))
    exact P_mkQuadTableData (P_quadSum hdim hsdim hqs) (P_gd_V_top hgd) hwts
  have h2g : P X (fun i => 2 * (gd i).g) := (P.const X 2).nmul (P_gd_g hgd)
  have hs2g : Small X (fun i => 2 * (gd i).g) := (Small.const X 2).mul hsg
  have hlevels : P X (fun i => (List.range (2 * (gd i).g)).map fun t => (gd i).toSpec.levelTable (M₀ i) t) := by
    refine (h2g.range hs2g).map fun {J Y σ} hσ t _ ht => ?_
    have hgd' := hgd.pull hσ
    have hdim' := hdim.pull hσ
    have hsdim' := hsdim.pull hσ
    have hact : P Y (fun j => (gd (σ j)).toSpec.activeAtLevel (t j)) := by
      unfold GroupSpec.activeAtLevel
      refine ((hnc.pull hσ).range (hsnc.pull hσ)).filter fun {_ _ _} hτ _ _ hc => ?_
      exact ((hcoords.pull (hσ.trans hτ)).get? hc).optionCases
        (fun _ hn => (P.const _ false).congr fun u => by simp [hn u])
        (fun {_ _ _} hρ {_} hinfo_eq hinfo =>
          ((ht.pull (hτ.trans hρ)).nlt (P_ci_levels hinfo)).congr fun u => by simp [hinfo_eq u])
    have hqs : P Y (fun j => ((gd (σ j)).toSpec.activeAtLevel (t j)).flatMap fun c =>
        [affSqToQuad (gd (σ j)).toSpec.dim ((gd (σ j)).toSpec.effVAff c (t j)),
         affSqToQuad (gd (σ j)).toSpec.dim ((gd (σ j)).toSpec.effWAff c (t j))]) := by
      refine hact.flatMap fun {_ _ _} hτ _ _ hc => ?_
      have hst := hσ.trans hτ
      have hV := P_affSqToQuad (hdim'.pull hτ) (hsdim'.pull hτ)
        (P_gd_effVAff (hgd.pull hst) (hsh0.pull hst) (hsdim.pull hst) (hsg.pull hst) hc (ht.pull hτ))
      have hW := P_affSqToQuad (hdim'.pull hτ) (hsdim'.pull hτ)
        (P_gd_effWAff (hgd.pull hst) (hsh0.pull hst) (hsdim.pull hst) hc (ht.pull hτ))
      exact hV.cons (hW.cons (P.const _ []))
    have hqf := P_quadSum hdim' hsdim' hqs
    have hh := hact.length
    have hsh : Small Y (fun j => ((gd (σ j)).toSpec.activeAtLevel (t j)).length) := hact.length_small
    have hA' := P_gd_A hgd'
    have hB' : P Y (fun j => (gd (σ j)).A ^ 2 + 1) := ((hA'.nmul hA').congr fun _ => (sq _).symm).nadd (P.const Y 1)
    have h4B' := (P.const Y 4).nmul hB'
    have hH : P Y (fun j => ModularShell.shellCutoff (gd (σ j)).A ((gd (σ j)).toSpec.activeAtLevel (t j)).length) := by
      unfold ModularShell.shellCutoff
      exact (hh.nmul ((h4B'.nmul h4B').congr fun _ => (sq _).symm)).ndiv (P.const Y 12)
    have hraw := (computeShellWeights_P hA' (hsA.pull hσ) hh hsh).snd
    have hwts := hraw.map (f := fun j w => w % (M₀ (σ j) : ℤ)) fun {_ _ _} hτ _ _ hw =>
      hw.imod ((hM₀.pull (hσ.trans hτ)).intCast)
    exact P_mkQuadTableData hqf hH hwts
  exact ((hsphere.cons (P.const X [])).append hlevels).append (htop.cons (P.const X []))

theorem P_gd_maxCutoffPlusOne {I : Type} {X : I → Tree} {gd : I → GroupData} {M₀ : I → ℕ}
    (hqt : P X (fun i => (gd i).toSpec.quadTables (M₀ i))) :
    P X (fun i => (gd i).toSpec.maxCutoffPlusOne (M₀ i)) := by
  unfold GroupSpec.maxCutoffPlusOne
  refine (hqt.foldl_of_step (P.const X 1) (f := fun _ (acc : ℕ) (t : QuadTableData) => max acc (t.cutoff + 1))
    (by intro _ _ _ _ _ _ _ ha ht; exact P_nmax ha ((P.qt_cutoff ht).nadd (P.const _ 1))) ?_).congr fun i => by
      rw [List.foldl_map]
  obtain ⟨_, K, hK_run⟩ := hqt
  have hK := fun i => (hK_run i).out
  refine ⟨K + 2, fun i j _ => ?_⟩
  -- Clean direct bit-size bound (works WITHOUT needing `t.cutoff ≤ width`, only `t.cutoff.size ≤ width`!):
  have hsz_le : ∀ l : List QuadTableData, (∀ t ∈ l, (encode t).width ≤ (encode ((gd i).toSpec.quadTables (M₀ i))).width) →
      (l.foldl (fun (acc : ℕ) (t : QuadTableData) => max acc (t.cutoff + 1)) 1).size ≤ (encode ((gd i).toSpec.quadTables (M₀ i))).width + 1 := by
    intro l hl; induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l t ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h1 := ih fun x hx => hl x (List.mem_append_left _ hx)
      have ht_w := hl t (by simp)
      have hcut_sz : (t.cutoff + 1).size ≤ t.cutoff.size + 1 := by
        apply Nat.size_le.mpr; have := Nat.lt_size_self t.cutoff; rw [pow_succ]; omega
      have hcut_w : t.cutoff.size ≤ (encode t).width := by
        have hw : (encode t).width = (encode t.qForm).width + ((encode t.cutoff).width + (encode t.weights).width + 1) + 1 := rfl
        rw [width_encode_nat] at hw; omega
      by_cases hle' : l.foldl (fun acc t => max acc (t.cutoff + 1)) 1 ≤ t.cutoff + 1
      · rw [max_eq_right hle']; omega
      · rw [max_eq_left (Nat.le_of_not_le hle')]; exact h1
  rw [width_encode_nat]
  have h1 := hsz_le (((gd i).toSpec.quadTables (M₀ i)).take j) (fun t ht => mem_list_width_le' (List.mem_of_mem_take ht))
  have hKi := hK i
  have hge1 : 1 ≤ ((X i).width + 2) ^ K := Nat.one_le_pow _ _ (by omega)
  have h2 : ((X i).width + 2) ^ K + 2 ≤ ((X i).width + 2) ^ (K + 2) := by
    rw [pow_add]
    have h4 : 4 ≤ ((X i).width + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ (X i).width + 2) 2
    have hmul : ((X i).width + 2) ^ K * 4 ≤ ((X i).width + 2) ^ K * ((X i).width + 2) ^ 2 :=
      Nat.mul_le_mul_left _ h4
    omega
  dsimp only at hKi ⊢
  omega

theorem P_gd_boundC {I : Type} {X : I → Tree} {gd : I → GroupData} {M₀ : I → ℕ}
    (hgd : P X gd) (hmaxC : P X (fun i => (gd i).toSpec.maxCutoffPlusOne (M₀ i))) :
    P X (fun i => (gd i).toSpec.boundC (M₀ i)) := by
  unfold GroupSpec.boundC
  have hg := P_gd_g hgd
  exact (PTKit.P.nsqrt (((((P.const X 2).nmul hg).nadd (P.const X 1)).nmul
    (((P.const X 2).nmul hg).nadd (P.const X 2))).nmul hmaxC)).nadd (P.const X 2)

theorem P_gd_massBoundB {I : Type} {X : I → Tree} {gd : I → GroupData} {M₀ : I → ℕ}
    (hgd : P X gd) (hsh0 : Small X (fun i => (gd i).h₀))
    (hsdim : Small X (fun i => (gd i).toSpec.dim))
    (hmaxC : P X (fun i => (gd i).toSpec.maxCutoffPlusOne (M₀ i))) :
    P X (fun i => (gd i).toSpec.massBoundB (M₀ i)) := by
  unfold GroupSpec.massBoundB
  have hbase := (P.const X 3).nadd (((P.const X 2).nmul (((P.const X 2).nmul (P_gd_g hgd)).nadd (P.const X 1))).nmul hmaxC)
  exact hbase.npow (P_gd_dim hgd hsh0) hsdim

theorem P_buildShiftedBases {I : Type} {X : I → Tree} {dim J₀ : I → ℕ}
    {constPoly : I → List ℕ} {basePairs : I → List (List ℕ × List ℕ × QuadFormData)}
    (hd : P X dim) (hsd : Small X dim) (hJ0 : P X J₀)
    (hc : P X constPoly) (hbp : P X basePairs) :
    P X (fun i => buildShiftedBases (dim i) (J₀ i) (constPoly i) (basePairs i)) := by
  unfold buildShiftedBases
  have hhead := P_mkBaseTermData hc (P_quadConst hd hsd (P.const X 1))
  have htail := hbp.flatMap
    (f := fun i pair =>
      let qJ := quadConst (dim i) (J₀ i : ℤ)
      [BaseTermData.mk pair.1 (quadAdd (dim i) pair.2.2 qJ), BaseTermData.mk pair.2.1 qJ])
    fun {_ _ _} hσ _ _ hpair =>
      let qJ := P_quadConst (hd.pull hσ) (hsd.pull hσ) (hJ0.pull hσ).intCast
      (P_mkBaseTermData hpair.fst (P_quadAdd (hd.pull hσ) (hsd.pull hσ) hpair.snd.snd qJ)).cons
        ((P_mkBaseTermData hpair.snd.fst qJ).cons (P.const _ []))
  exact hhead.cons htail

private theorem P_ni_jwBoxBound {I : Type} {X : I → Tree} {raw : I → NodeInput}
    (hraw : P X raw) : P X (fun i => (raw i).jwBoxBound) := by
  have hdim := P.ni_dim hraw
  have hM0 := P.ni_M₀ hraw
  have hm := P.ni_m hraw
  have hqt := P.ni_quadTables hraw
  have haff := P.ni_affIntervals hraw
  have hbc := P.ni_boundC hraw
  have hte := P.ni_totalExpBound hraw
  have hmb := P.ni_massBoundB hraw
  have hdegB : P X (fun i => (raw i).degBound) := (hm.nsub (P.const X 1)).nmul hte
  have hcb : P X (fun i => (raw i).coeffBoundBits) := by
    unfold NodeInput.coeffBoundBits
    exact (((P.const X 2).nadd (hdim.nmul (((P.const X 2).nmul hbc).nadd (P.const X 1)).size)).nadd
      (hqt.length.nmul (P_nmax hM0 (P.const X 1)).size)).nadd
      (hte.nmul (P_nmax (hm.nmul hM0) (P.const X 1)).size)
  have hpsl : P X (fun i => (raw i).primeSearchLimit) := by
    unfold NodeInput.primeSearchLimit
    have hH := P_nmax hdegB (P.const X 2)
    have hL := (hH.nadd (P.const X 1)).nadd (hcb.nadd (P.const X 1))
    exact ((P.const X 16).nmul hL).nmul ((P.const X 1).nadd hL.size)
  have hmassBits : P X (fun i => (raw i).massBits) := hmb.size
  have hP0 : P X (fun i => (raw i).outerP0) :=
    (P.const X 8).nadd ((P.const X 2).nmul (hpsl.nadd (P.const X 1)).size)
  have hPf : P X (fun i => (raw i).outerPf) :=
    ((hP0.nadd hmassBits).nadd (hqt.length.nmul (hpsl.nadd (P.const X 1)).size)).nadd (P.const X 12)
  have hLogNf : P X (fun i => (raw i).outerLogNf) := by
    unfold NodeInput.outerLogNf
    refine ShortBoxPT.P.list_nsum (hqt.map fun {_ _ _} hσ _ _ ht => ?_)
    exact (((P.const _ 8).nmul (hqt.length.pull hσ)).nmul ((P.qt_cutoff ht).nadd (P.const _ 1))).size
  have hLogWf : P X (fun i => (raw i).outerLogWf) := by
    unfold NodeInput.outerLogWf
    refine ShortBoxPT.P.list_nsum (hqt.map fun {_ _ _} hσ _ _ ht => ?_)
    exact (((P.qt_cutoff ht).nadd (P.const _ 1)).size.nadd
      ((P.const _ 5).nmul (hPf.pull hσ))).nadd ((hpsl.pull hσ).nadd (P.const _ 1)).size
  have hwinM : P X (fun i => (raw i).windowPrecM) :=
    (((hP0.nadd hLogNf).nadd hmassBits).nadd hLogWf).nadd (P.const X 18)
  have hjwT : P X (fun i => JointWindowPT.jwT (raw i)) :=
    ((hwinM.nadd hmassBits).nadd haff.length).nadd (P.const X 32)
  have hjwA0 : P X (fun i => JointWindowPT.jwA0 (raw i)) := by
    unfold JointWindowPT.jwA0
    have hexp := ((((P.const X 4).nmul hjwT).nsub (P.const X 1)).size.nadd (P.const X 1)).ndiv (P.const X 2)
    have hsexp : Small X (fun i => (((4 * JointWindowPT.jwT (raw i) - 1).size + 1) / 2)) :=
      (((((P.const X 4).nmul hjwT).nsub (P.const X 1)).bitSize).succ).mono fun _ => Nat.div_le_self _ _
    exact (P.const X 2).npow hexp hsexp
  have hjwLogNG : P X (fun i => JointWindowPT.jwLogNG (raw i)) := by
    unfold JointWindowPT.jwLogNG JointWindowPT.jwLevelAt
    refine ShortBoxPT.P.list_nsum (haff.map fun {_ _ _} hσ _ _ hiv => ?_)
    exact ((P.const _ 1).nadd ((P.const _ 2).nmul
      (((P.const _ 2).nmul (hjwA0.pull hσ)).nmul (P.ai_len hiv)).size)).size
  have hjwLam : P X (fun i => JointWindowPT.jwLambda (raw i)) :=
    (((hwinM.nadd hmassBits).nadd ((P.const X 5).nmul haff.length)).nadd hjwLogNG).nadd (P.const X 32)
  have hjwL0 : P X (fun i => JointWindowPT.jwL0 (raw i)) := (P.const X 1024).nmul hjwLam
  have hjwR : P X (fun i => JointWindowPT.jwR (raw i)) :=
    ((((P.const X 16).nmul hjwL0).nadd hmassBits).nadd ((P.const X 20).nmul haff.length)).nadd (P.const X 32)
  have hjwJg : P X (fun i => JointWindowPT.jwJGrid (raw i)) := ((P.const X 8).nmul hjwR).nmul hjwR
  have hjwL1 : P X (fun i => JointWindowPT.jwL1 (raw i)) :=
    (P.const X 8).nmul ((((P.const X 16).nmul hjwL0).nadd hmassBits).nadd
      (haff.length.nmul ((P.const X 8).nmul hjwJg).size) |>.nadd (P.const X 32))
  have hjwA : P X (fun i => JointWindowPT.jwA (raw i)) := ((P.const X 64).nmul hjwJg).nadd ((P.const X 4).nmul hjwL1)
  exact (P_nmax hjwJg (hjwA.nadd hjwL1)).congr fun i => (JointWindowPT.jwBoxBound_eq (raw i)).symm

private theorem P_ni_primeSearchLimit {I : Type} {X : I → Tree} {raw : I → NodeInput}
    (hraw : P X raw) : P X (fun i => (raw i).primeSearchLimit) := by
  have hdim := P.ni_dim hraw
  have hM0 := P.ni_M₀ hraw
  have hm := P.ni_m hraw
  have hqt := P.ni_quadTables hraw
  have hbc := P.ni_boundC hraw
  have hte := P.ni_totalExpBound hraw
  have hdegB : P X (fun i => (raw i).degBound) := (hm.nsub (P.const X 1)).nmul hte
  have hcb : P X (fun i => (raw i).coeffBoundBits) := by
    unfold NodeInput.coeffBoundBits
    exact (((P.const X 2).nadd (hdim.nmul (((P.const X 2).nmul hbc).nadd (P.const X 1)).size)).nadd
      (hqt.length.nmul (P_nmax hM0 (P.const X 1)).size)).nadd
      (hte.nmul (P_nmax (hm.nmul hM0) (P.const X 1)).size)
  unfold NodeInput.primeSearchLimit
  have hH := P_nmax hdegB (P.const X 2)
  have hL := (hH.nadd (P.const X 1)).nadd (hcb.nadd (P.const X 1))
  exact ((P.const X 16).nmul hL).nmul ((P.const X 1).nadd hL.size)

/-- `BinaryPT.P` computability of `requiredPadLen raw` (no `Valid` hypothesis needed!). -/
theorem P_requiredPadLen {I : Type} {X : I → Tree} {raw : I → NodeInput}
    (hraw : P X raw)
    (hs4mgd : Small X (fun i => 4 * (raw i).maxGaussDim)) :
    P X (fun i => requiredPadLen (raw i)) := by
  have hdim := P.ni_dim hraw
  have haff := P.ni_affIntervals hraw
  have hte := P.ni_totalExpBound hraw
  have hpsl := P_ni_primeSearchLimit hraw
  have hjwBox := P_ni_jwBoxBound hraw
  have hmgd : P X (fun i => (raw i).maxGaussDim) := by
    unfold NodeInput.maxGaussDim
    have hsched := ShortBoxPT.P.shortBoxSchedule ((P.const X 2).nmul hjwBox)
    exact (haff.length.eq (P.const X 0)).ite hdim
      (hdim.nadd (((P.const X 2).nmul haff.length).nmul (((P.const X 2).nmul hsched.length).nadd (P.const X 1))))
  unfold requiredPadLen
  exact P_nmax ((P.const X 2).npow ((P.const X 4).nmul hmgd) hs4mgd)
    (P_nmax hte (P_nmax hdim (P_nmax hpsl hjwBox)))

/-- Complete `BinaryPT.P` computability of `buildNodeInput`! -/
theorem P_buildNodeInput {I : Type} {X : I → Tree}
    {gd : I → GroupData} {p e_w m mask : I → ℕ}
    {fRem constPoly : I → List ℕ} {basePairs : I → List (List ℕ × List ℕ × QuadFormData)}
    (hgd : P X gd) (hp : P X p) (he_w : P X e_w) (hsew : Small X e_w) (hm : P X m)
    (hfRem : P X fRem) (hc : P X constPoly) (hbp : P X basePairs) (hmask : P X mask)
    (hsk0 : Small X (fun i => (gd i).k₀))
    (hsh0 : Small X (fun i => (gd i).h₀))
    (hsdim : Small X (fun i => (gd i).toSpec.dim))
    (hsg : Small X (fun i => (gd i).g))
    (hsA : Small X (fun i => (gd i).A))
    (hsJ : Small X (fun i => (gd i).J_sh))
    (hsV : Small X (fun i => (gd i).V_top))
    (hspad : Small X (fun i =>
      requiredPadLen (buildNodeInputRaw (gd i).toSpec (p i) (e_w i) (m i) (fRem i) (constPoly i) (basePairs i)
        (decodeTauMask (gd i).toSpec.σ.length (mask i))))) :
    P X (fun i => buildNodeInput (gd i).toSpec (p i) (e_w i) (m i) (fRem i) (constPoly i) (basePairs i)
      (decodeTauMask (gd i).toSpec.σ.length (mask i))) := by
  have he := he_w.nadd (P.const X 1)
  have hM₀ := hp.npow he hsew.succ
  have hdim := P_gd_dim hgd hsh0
  have hqt := P_gd_quadTables hgd hM₀ hsk0 hsh0 hsdim hsg hsA hsJ hsV
  have hmaxC := P_gd_maxCutoffPlusOne hqt
  have hC := P_gd_boundC hgd hmaxC
  have hC1 := P_nmax hC (P.const X 1)
  have hJ0 := ((hC1.nmul hC1).congr fun _ => (sq _).symm).nadd (P.const X 1)
  have hbases := P_buildShiftedBases hdim hsdim hJ0 hc hbp
  have hsgn := P_gd_signAff hgd hsh0 hsdim hsg hmask
  have haff := P_gd_affIntervals hgd hsh0 hsdim hsg hC hmask
  have hteb := (P.const X 1).nadd (((P.const X 3).nmul hbp.length).nmul hJ0)
  have hmass := P_gd_massBoundB hgd hsh0 hsdim hmaxC
  have hraw : P X (fun i => buildNodeInputRaw (gd i).toSpec (p i) (e_w i) (m i) (fRem i) (constPoly i) (basePairs i)
      (decodeTauMask (gd i).toSpec.σ.length (mask i))) :=
    P_mkNodeInput hp he hM₀ hm hfRem hdim hbases (P.af_const hsgn) (P.af_coeffs hsgn) hqt haff hC hteb hmass
      (P.const X 0) (P.const X [])
  have hs4mgd : Small X (fun i => 4 * (buildNodeInputRaw (gd i).toSpec (p i) (e_w i) (m i) (fRem i) (constPoly i) (basePairs i)
      (decodeTauMask (gd i).toSpec.σ.length (mask i))).maxGaussDim) := by
    refine hspad.mono fun i => ?_
    have hlt := Nat.lt_two_pow_self (n := 4 * (buildNodeInputRaw (gd i).toSpec (p i) (e_w i) (m i) (fRem i) (constPoly i) (basePairs i)
      (decodeTauMask (gd i).toSpec.σ.length (mask i))).maxGaussDim)
    exact hlt.le.trans (le_max_left _ _)
  have hpLen := P_requiredPadLen hraw hs4mgd
  have hpad := P_replicate hpLen hspad (P.const X false)
  exact P_mkNodeInput hp he hM₀ hm hfRem hdim hbases (P.af_const hsgn) (P.af_coeffs hsgn) hqt haff hC hteb hmass hpLen hpad

end GroupBuildPT

end Sqrt12.OuterNodeBuildPT

#print axioms Sqrt12.OuterNodeBuildPT.P_buildNodeInput

