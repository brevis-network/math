import BinarySecant.Basic
import BinaryHecke.Bridge
import BinaryHermite.Family

/-!
# A single projected entry per sample

The reference solution is even and its two-point difference is a unit
multiple of the desired logarithm. Dividing by two leaves one common
offset, the value above the origin. Only the entries over the sample
points need to be present in the projected table.
-/

namespace BinarySecant.Sample

open BinaryHecke BinaryKummer BinaryHermite

variable {q d L : ℕ} {E K T Γ X I J : Type*} [AddCommGroup E] [Field K]
  {D : Elliptic.Data q d E K}
  {Ω : Finset K} {sample : K → E} {φ : D.twist → T} {index : J → T}

def Good (D : Elliptic.Data q d E K) (Ω : Finset K) (sample : K → E) : Prop :=
  ∀ z ∈ Ω, sample z ≠ 0 ∧ D.π (sample z) = -sample z ∧ D.x (sample z) = z ∧ z ≠ 0

def Covered (D : Elliptic.Data q d E K) (φ : D.twist → T) (index : J → T) : Prop :=
  ∀ x : D.twist, x ≠ 0 ∧ D.x x.val ≠ 0 → φ x ∈ Set.range index

variable [DecidableEq E]

/-- Package an anti-rational point. Values outside the sample domain
will never be used in the correctness proof. -/
def point (D : Elliptic.Data q d E K) (sample : K → E) (z : K) : D.twist :=
  let p := sample z
  if he : D.π p = -p then ⟨p,he⟩ else 0

theorem Good.point_spec (h : Good D Ω sample) (z : K) (hz : z ∈ Ω) :
    point D sample z ≠ 0 ∧ D.x (point D sample z).val = z ∧ z ≠ 0 := by
  obtain ⟨hne,hπ,hx,hn⟩ := h z hz
  rw [point,dif_pos hπ]
  exact ⟨fun he => hne (congrArg Subtype.val he),hx,hn⟩

theorem Good.covered (h : Good D Ω sample) (hc : Covered D φ index)
    (z : K) (hz : z ∈ Ω) : φ (point D sample z) ∈ Set.range index := by
  obtain ⟨hn,hx,hz'⟩ := h.point_spec z hz
  exact hc _ ⟨hn,by rwa [hx]⟩

section Shift

variable [AddCommGroup T] [AddCommGroup Γ] [Fintype X] {C : BinaryCircle.Data T Γ X I (ZMod L)}
  {v : T → ZMod L} {p : X → ZMod L} {W : Projection K (q^d-1) L}

theorem shifted (h : Good D Ω sample) (htwo : IsUnit (2 : ZMod L))
    (hneg : ∀ x, φ (-x) = -φ x) (hv : Single C v p)
    (hrel : Bridge.Relative φ v (Bridge.target D W)) :
    ∃ a b : ZMod L, IsUnit a ∧ ∀ z ∈ Ω,
      v (φ (point D sample z)) = a * W.log (D.alpha+z)+b := by
  obtain ⟨t,ht,he⟩ := hrel
  obtain ⟨u,hu⟩ := htwo
  refine ⟨(u⁻¹).val*t,v (φ 0),(u⁻¹).isUnit.mul ht,?_⟩
  intro z hz
  obtain ⟨hn,hx,_⟩ := h.point_spec z hz
  have he' := he _ hn
  simp only [Residues.pairValue,Function.comp_apply,hneg,hv.even,Bridge.target,hx] at he'
  have h₂ : u.val * (v (φ (point D sample z)) - v (φ 0)) = t * W.log (D.alpha+z) := by
    rw [hu, mul_sub, two_mul]
    exact he'
  have hd := congrArg ((u⁻¹).val * ·) h₂
  simp only [← mul_assoc,Units.inv_mul,one_mul] at hd
  exact sub_eq_iff_eq_add.mp hd

end Shift

variable [DecidableEq T]

/-- Scan the supplied indices in order. This works even when an index
occurs repeatedly or when distinct indices label the same entry. -/
def read (D : Elliptic.Data q d E K) (φ : D.twist → T) (index : J → T) (js : List J)
    (sample : K → E) (w : J → ZMod L) (z : K) : ZMod L :=
  let target := φ (point D sample z)
  ((js.find? (fun j => decide (index j = target))).map w).getD 0

def readLinear (D : Elliptic.Data q d E K) (φ : D.twist → T) (index : J → T)
    (js : List J) (sample : K → E) (Ω : Finset K) :
    (J → ZMod L) →ₗ[ZMod L] (Ω → ZMod L) where
  toFun w z := read D φ index js sample w z.val
  map_add' := by
    intro w w'
    funext z
    simp only [Pi.add_apply,read]
    cases js.find? (fun j => decide (index j = φ (point D sample z.val))) <;> simp
  map_smul' := by
    intro a w
    funext z
    simp only [Pi.smul_apply,RingHom.id_apply,read]
    cases js.find? (fun j => decide (index j = φ (point D sample z.val))) <;> simp

theorem read_eq (h : Good D Ω sample) (hc : Covered D φ index)
    (js : List J) (hj : ∀ j, j ∈ js) {w : J → ZMod L} {v : T → ZMod L} {a : ZMod L}
    (hw : ∀ j, w j = a * v (index j)) (z : K) (hz : z ∈ Ω) :
    read D φ index js sample w z = a * v (φ (point D sample z)) := by
  obtain ⟨j,hje⟩ := h.covered hc z hz
  let test := fun j => decide (index j = φ (point D sample z))
  have hs : (js.find? test).isSome := List.find?_isSome.mpr ⟨j,hj _,decide_eq_true hje⟩
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp hs
  have htest := List.find?_some hi
  have he : index i = φ (point D sample z) := of_decide_eq_true htest
  rw [read,hi]
  exact (hw i).trans (by rw [he])

theorem read_shifted (h : Good D Ω sample) (hc : Covered D φ index)
    (js : List J) (hj : ∀ j, j ∈ js) {w : J → ZMod L} {v : T → ZMod L}
    {W : Projection K (q^d-1) L}
    (hw : ∃ a : ZMod L, IsUnit a ∧ ∀ j, w j = a * v (index j))
    (hs : ∃ a b : ZMod L, IsUnit a ∧ ∀ z ∈ Ω,
      v (φ (point D sample z)) = a * W.log (D.alpha+z)+b) :
    ∃ a b : ZMod L, IsUnit a ∧ ∀ z ∈ Ω,
      read D φ index js sample w z = a * W.log (D.alpha+z)+b := by
  obtain ⟨u,hu,hw⟩ := hw
  obtain ⟨a,b,ha,hs⟩ := hs
  refine ⟨u*a,u*b,hu.mul ha,fun z hz => ?_⟩
  rw [read_eq h hc js hj hw z hz,hs z hz,mul_add,mul_assoc]

end BinarySecant.Sample
