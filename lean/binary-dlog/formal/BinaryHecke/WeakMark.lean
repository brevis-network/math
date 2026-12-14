import BinaryHecke.WeakTame
import Mathlib.Data.ZMod.Units

/-!
# Choosing compatible inertia markings

A generator of a finite cyclic quotient lifts to a generator of the
source. Hence taking the positive inertia generator to correspond to
a primitive residue field unit imposes no additional assumption. The
negative place can be identified using any reflection that transports
the positive inertia group to it.
-/

namespace BinaryHecke.Weak.Local

open Residues Model DihedralGroup GaloisBound

/-- Lift a generator without assuming a splitting of the quotient. -/
theorem lift_generator {A B : Type*} [Group A] [Finite A] [IsCyclic A] [Group B]
    (χ : A →* B) (z : B) (hz : ∃ u, χ u=z) (hc : ∀ x, ∃ i : ℕ, z^i=χ x) :
    ∃ u : A, χ u=z ∧ ∀ x, ∃ n : ℕ, u^n=x := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α:=A)
  obtain ⟨u,hu⟩ := hz
  obtain ⟨j,hj⟩ := hg u
  change g^j = u at hj
  have he : (χ g)^j=z := by rw [← map_pow,hj,hu]
  obtain ⟨m,hm⟩ := hc g
  have hcop : j.Coprime (orderOf (χ g)) := by
    apply Nat.coprime_of_mul_modEq_one m
    apply pow_eq_pow_iff_modEq.mp
    rw [pow_mul,he,hm,pow_one]
  have hd := orderOf_map_dvd χ g
  have : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
  obtain ⟨x,hx⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  obtain ⟨y,hy⟩ := ZMod.unitsMap_surjective hd x
  have hmod : y.val.val ≡ j [MOD orderOf (χ g)] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    calc
      _ = ZMod.castHom hd _ ((y.val.val : ℕ) : ZMod (orderOf g)) := (map_natCast _ _).symm
      _ = _ := by rw [ZMod.natCast_zmod_val,← hx,← hy,ZMod.unitsMap_val]; rfl
  obtain ⟨l,hl⟩ := exists_pow_eq_self_of_coprime (x:=g) (ZMod.val_coe_unit_coprime y)
  refine ⟨g^y.val.val,?_,?_⟩
  · rw [map_pow,pow_eq_pow_iff_modEq.mpr hmod,he]
  · intro a
    obtain ⟨k,hk⟩ := hg a
    exact ⟨l*k,by rw [pow_mul,hl]; exact hk⟩

variable {G E K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup E] [Field K] {q d : ℕ} {π : G →* DihedralGroup d}
  {D : Elliptic.Data q d E K} {z : G}

namespace Symbols

variable (H : Symbols D π z)

/-- The first positive and negative symbols, in the specified residue
coordinates. -/
def positive : Kˣ →* Image π :=
  MonoidHom.mk' (fun x => H.symbol (x,1,1,1)) (fun x y => by
    rw [← map_mul]
    simp)

def negative : Kˣ →* Image π :=
  MonoidHom.mk' (fun x => H.symbol (1,1,x,1)) (fun x y => by
    rw [← map_mul]
    simp)

theorem positive_shift (x : Kˣ) :
    H.symbol (1,x,1,1) = act π H.deck⁻¹ (H.positive x) := by
  apply Subtype.ext
  rw [act_val,map_inv,inv_inv]
  exact H.translate (x,1,1,1) (1,x,1,1) (one_pow _) rfl (one_pow _).symm rfl

theorem negative_shift (x : Kˣ) :
    H.symbol (1,1,1,x) = act π H.deck⁻¹ (H.negative x) := by
  apply Subtype.ext
  rw [act_val,map_inv,inv_inv]
  exact H.translate (1,1,x,1) (1,1,1,x) (one_pow _) rfl (one_pow _).symm rfl

theorem decompose (v : Four Kˣ) :
    H.symbol v = H.positive v.1 * act π H.deck⁻¹ (H.positive v.2.1) *
      (H.negative v.2.2.1 * act π H.deck⁻¹ (H.negative v.2.2.2)) := by
  rw [← H.positive_shift,← H.negative_shift]
  change _ = H.symbol (_,1,1,1) * H.symbol _ * (H.symbol (1,1,_,1) * H.symbol _)
  rw [← map_mul,← map_mul,← map_mul]
  congr 1
  ext <;> simp

/-- From the ordinary local meaning of tame inertia to the single
horizontal product in `TameLaw`. Only the images of the two inertia
groups are used. The companion places are determined by translation. -/
theorem compatible [Finite K] (hz : π z=1)
    (h₀ : ∃ x, H.positive x = Local.inertia hz)
    (hp : ∀ x, ∃ n : ℕ, (Local.inertia hz)^n=H.positive x)
    (s : G) (hs : ∃ i, π s=sr i)
    (hn : ∀ x, ∃ n : ℕ, (act π s (Local.inertia hz))^n=H.negative x) :
    ∃ T : TameLaw D π z, T.deck=H.deck ∧ T.frob=H.frob := by
  obtain ⟨γ,hγ,hgen⟩ := lift_generator H.positive (Local.inertia hz) h₀ hp
  obtain ⟨m,hm⟩ := hn γ
  refine ⟨⟨H.deck,H.frob,γ,hgen,s,hs,m,?_⟩,rfl,rfl⟩
  intro χ hχ x hx v hv
  have he : χ γ = Local.inertia hz := Subtype.ext hχ
  have hpos (y : Kˣ) : χ y = H.positive y := by
    obtain ⟨i,rfl⟩ := hgen y
    rw [map_pow,map_pow,hγ,he]
  have hneg (y : Kˣ) : act π s ((χ y)^m) = H.negative y := by
    obtain ⟨i,rfl⟩ := hgen y
    rw [map_pow χ,he,pow_right_comm,map_pow,map_pow,hm,map_pow]
  rw [assemble_apply,hneg,hneg,hpos,hpos,← H.decompose]
  exact H.product x hx v hv

private def supported (π : G →* DihedralGroup d) (z : G) (v : Image π) : Prop :=
  ∃ g, project π g = v.val ∧ g ∈ killed π z

private theorem supported_mul {v w : Image π} (hv : supported π z v)
    (hw : supported π z w) : supported π z (v*w) := by
  obtain ⟨g,hg,hg'⟩ := hv
  obtain ⟨t,ht,ht'⟩ := hw
  refine ⟨g*t,by rw [map_mul,hg,ht]; rfl,?_⟩
  exact (Subgroup.closure (relations π z)).topologicalClosure.mul_mem hg' ht'

private theorem supported_conj (hz : π z=1) (s : G) (n : ℕ) :
    supported π z ((act π s (Local.inertia hz))^n) := by
  have hs : s*z*s⁻¹ ∈ Subgroup.closure (relations π z) :=
    Subgroup.subset_closure (Or.inr (Or.inl ⟨s,rfl⟩))
  refine ⟨(s*z*s⁻¹)^n,?_,subset_closure (Subgroup.pow_mem _ hs _)⟩
  rw [map_pow,map_mul,map_mul,map_inv]
  change _ = ((act π s (Local.inertia hz)).val)^n
  rw [act_val]
  rfl

/-- Killing the distinguished tame inertia and its conjugates kills
all four symbols. This supplies the local inertia condition of the
unramified Artin calculation, without any additional reciprocity law. -/
theorem local_inertia (hz : π z=1)
    (hp : ∀ x, ∃ n : ℕ, (Local.inertia hz)^n=H.positive x)
    (s : G) (hn : ∀ x, ∃ n : ℕ, (act π s (Local.inertia hz))^n=H.negative x) :
    ∀ v, ∃ g, project π g = (H.symbol v).val ∧ g ∈ killed π z := by
  intro v
  obtain ⟨i,hi⟩ := hp v.1
  obtain ⟨j,hj⟩ := hp v.2.1
  obtain ⟨k,hk⟩ := hn v.2.2.1
  obtain ⟨l,hl⟩ := hn v.2.2.2
  change supported π z (H.symbol v)
  rw [H.decompose,← hi,← hj,← hk,← hl,map_pow,map_pow,← act_mul]
  have h₀ := supported_conj hz 1 i
  rw [act_zero] at h₀
  exact supported_mul (supported_mul h₀ (supported_conj hz _ _))
    (supported_mul (supported_conj hz _ _) (supported_conj hz _ _))

private theorem powers_of_generator {A B : Type*} [Group A] [Group B] {γ : A}
    (gen : ∀ x : A, ∃ n : ℕ, γ^n=x) (χ : A →* B) {b : B}
    (hb : ∃ n : ℕ, b^n = χ γ) (x : A) : ∃ n : ℕ, b^n = χ x := by
  obtain ⟨i,rfl⟩ := gen x
  obtain ⟨j,hj⟩ := hb
  exact ⟨j*i,by rw [pow_mul,hj,map_pow]⟩

/-- Checking the two signs on a single primitive residue unit suffices. -/
theorem local_inertia_generator (hz : π z=1) {γ : Kˣ}
    (gen : ∀ x : Kˣ, ∃ n : ℕ, γ^n=x)
    (hp : ∃ n : ℕ, (Local.inertia hz)^n=H.positive γ)
    (s : G) (hn : ∃ n : ℕ, (act π s (Local.inertia hz))^n=H.negative γ) :
    ∀ v, ∃ g, project π g = (H.symbol v).val ∧ g ∈ killed π z :=
  H.local_inertia hz (powers_of_generator gen _ hp) s (powers_of_generator gen _ hn)

end Symbols

namespace TameLaw

variable [Fintype K] {f : G} (C : TameLaw D π z)

/-- For the cyclic realization all local symbols already lie in the
closed subgroup generated by the chosen inertia and its conjugates. -/
theorem local_inertia (hK : Fintype.card K=q^d) (hd : Even d) (hq : 0<q) (hz : π z=1)
    (hf : π f=r 2) (hw : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (hh : π C.deck=r 1) (hpt : ∀ x, π (C.frob x)=sr 0) :
    ∀ v, ∃ g, project π g = ((C.symbols hK hd hq hz hf hw hh hpt).symbol v).val ∧
      g ∈ killed π z := by
  let χ := Classical.choose (C.unique_symbol hK hd hq hz hf hw).exists
  have hχ : χ C.root = inertia hz :=
    Classical.choose_spec (C.unique_symbol hK hd hq hz hf hw).exists
  refine Symbols.local_inertia_generator _ hz C.gen ?_ C.reflect ?_
  · refine ⟨1,?_⟩
    change (inertia hz)^1 = assemble χ C.deck C.reflect C.m (C.root,1,1,1)
    rw [pow_one,assemble_first,hχ]
  · refine ⟨C.m,?_⟩
    change _ = assemble χ C.deck C.reflect C.m (1,1,C.root,1)
    simp [assemble_apply,hχ]

end TameLaw

end BinaryHecke.Weak.Local
