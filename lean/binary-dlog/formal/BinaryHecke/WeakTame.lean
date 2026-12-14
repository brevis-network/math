import BinaryHecke.WeakLocal
import BinaryHecke.Dihedral

/-!
# Reconstruction of the four local symbols from tame inertia

The dihedral quotient and the tame Frobenius relation already force
the order bound for the chosen inertia class. Local symbols at the
first positive place are therefore determined by a choice of generator
of the residue field units. Transport to the opposite sign uses any
reflection carrying the chosen positive place to the negative one,
with a residue field power to account for its marking. No particular
reflection or exponent is fixed here.

The horizontal reciprocity product remains a geometric hypothesis.
-/

noncomputable section

namespace BinaryHecke.Weak.Local

open GaloisBound Residues Model DihedralGroup

variable {G Q : Type*} [Group G] [Group Q] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation on the odd abelian kernel. -/
def act (π : G →* Q) (g : G) : Image π →* Image π where
  toFun v := ⟨MulAut.conj (project π g) v.val,by
    obtain ⟨t,ht,he⟩ := Subgroup.mem_map.mp v.property
    have ht' := MonoidHom.mem_ker.mp ht
    apply Subgroup.mem_map.mpr
    refine ⟨g*t*g⁻¹,?_,?_⟩
    · rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,ht',mul_one,mul_inv_cancel]
    · rw [map_mul,map_mul,map_inv,he,MulAut.conj_apply]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' v w := Subtype.ext (map_mul _ v.val w.val)

variable {π : G →* Q} {g h z : G}

theorem act_val (g : G) (v : Image π) :
    (act π g v).val = project π g * v.val * (project π g)⁻¹ :=
  MulAut.conj_apply _ _

theorem act_mul (g h : G) (v : Image π) : act π (g*h) v = act π g (act π h v) := by
  apply Subtype.ext
  rw [act_val,act_val,act_val,map_mul,mul_inv_rev]
  simp only [mul_assoc]

theorem act_kernel (hg : π g = 1) (v : Image π) : act π g v = v := by
  let t : Image π := ⟨project π g, Subgroup.mem_map.mpr ⟨g,hg,rfl⟩⟩
  apply Subtype.ext
  rw [act_val]
  change t.val * v.val * t.val⁻¹ = v.val
  exact congrArg Subtype.val (show t * v * t⁻¹ = v by rw [mul_comm t v,mul_inv_cancel_right])

theorem act_eq (he : π g = π h) (v : Image π) : act π g v = act π h v := by
  have hk : π (h⁻¹*g) = 1 := by rw [map_mul,map_inv,he,inv_mul_cancel]
  rw [← act_kernel hk v,← act_mul h, mul_inv_cancel_left]
  rw [act_kernel hk]

theorem act_zero (π : G →* Q) (v : Image π) : act π 1 v = v := act_kernel (map_one _) v

theorem act_pow {v : Image π} {n : ℕ} (h : act π g v = v^n) (i : ℕ) :
    act π (g^i) v = v^(n^i) := by
  induction i with
  | zero => rw [pow_zero,act_zero,pow_zero,pow_one]
  | succ i ih => rw [pow_succ,act_mul,h,map_pow,ih,← pow_mul,pow_succ]

/-- Image of the selected inertia element. -/
def inertia (hz : π z = 1) : Image π :=
  ⟨project π z, Subgroup.mem_map.mpr ⟨z,hz,rfl⟩⟩

theorem tame_action {f : G} {q : ℕ} (hz : π z = 1)
    (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2)) :
    act π f (inertia hz) = (inertia hz)^(q^2) := by
  obtain ⟨t,ht,he⟩ := hwild
  have hker : π t = 1 := by
    have hh := congrArg π he
    simpa [hz] using hh.symm
  have ht₀ : project π t = 1 :=
    (project_one π).mpr (subset_closure
      (Subgroup.subset_closure (Or.inr (Or.inr ⟨hker,ht⟩))))
  apply Subtype.ext
  rw [act_val]
  change project π f * project π z * (project π f)⁻¹ = (project π z)^(q^2)
  rw [← map_inv,← map_mul,← map_mul,he,map_mul,map_pow,ht₀,one_mul]

section Dihedral

variable {q d : ℕ} {π : G →* DihedralGroup d} {f s : G} {i : ZMod d}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem turn_sq (hg : π g = r 1) : π (g^2) = r 2 := by
  rw [map_pow,hg,r_pow,Nat.cast_two,one_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem half_period (hd : Even d) (hf : π f = r 2) : π (f^(d/2))=1 := by
  rw [map_pow,hf,r_pow,← Nat.cast_two,← Nat.cast_mul,
    Nat.mul_div_cancel' (even_iff_two_dvd.mp hd),ZMod.natCast_self,r_zero]

/-- Tame inertia has order dividing the number of nonzero residue
field elements. This follows by iterating the tame relation over
the half-orbit. -/
theorem inertia_period (hd : Even d) (hq : 0 < q) (hz : π z=1)
    (hf : π f = r 2) (hwild : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2)) :
    (inertia hz)^(q^d-1) = 1 := by
  have he := act_pow (tame_action hz hwild) (d/2)
  rw [act_kernel (half_period hd hf),← pow_mul,
    Nat.mul_div_cancel' (even_iff_two_dvd.mp hd)] at he
  apply mul_right_cancel (b := inertia hz)
  rw [← pow_succ,Nat.sub_add_cancel (by exact Nat.pow_pos hq),one_mul,← he]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem negative_turn (hg : π g = r 1) (hs : π s = sr i) (hf : π f = r 2) :
    π (g⁻¹*g⁻¹*s) = π (s*f) := by
  rw [map_mul,map_mul,map_mul,map_inv,hg,hs,hf,inv_r,r_mul_r,r_mul_sr,sr_mul_r]
  congr 1
  ring

end Dihedral


section Cyclic

variable {K H : Type*} [Field K] [CommGroup H] {γ : Kˣ}

/-- Extend the image of a single generator to the entire residue field
unit group. The order of the image need only divide the group order. -/
theorem cyclic_symbol (gen : ∀ x : Kˣ, ∃ n : ℕ, γ^n=x)
    (v : H) (hv : v^(Nat.card K-1)=1) :
    ∃! χ : Kˣ →* H, χ γ = v := by
  have horder : orderOf γ = Nat.card K-1 := by
    rw [← Nat.card_units]
    apply orderOf_eq_card_of_forall_mem_zpowers
    intro x
    obtain ⟨n,hn⟩ := gen x
    exact ⟨(n:ℤ),by change γ^(n:ℤ) = x; rw [zpow_natCast,hn]⟩
  have heq {i j : ℕ} (h : γ^i=γ^j) : v^i=v^j :=
    pow_eq_pow_of_modEq (pow_eq_pow_iff_modEq.mp h) (by rwa [horder])
  choose n hn using gen
  let χ : Kˣ →* H := MonoidHom.mk' (fun x => v^(n x)) (by
    intro x y
    rw [← pow_add]
    apply heq
    rw [pow_add,hn,hn,hn])
  have hχ : χ γ = v := by
    change v^(n γ) = v
    exact (heq ((hn γ).trans (pow_one γ).symm)).trans (pow_one v)
  refine ⟨χ,hχ,?_⟩
  intro ψ hψ
  apply MonoidHom.ext
  intro x
  rw [← hn x,map_pow,map_pow,hψ,hχ]

end Cyclic

section Assembly

variable {K : Type*} [Field K] (χ : Kˣ →* Image π)

/-- The first and third factors are the two signs at index zero.
Translation transports each one to its companion place. The exponent
m allows any identification of the negative residue field that is
compatible with its local inertia class. -/
def assemble (h s : G) (m : ℕ) : Four Kˣ →* Image π :=
  MonoidHom.mk' (fun v : Four Kˣ =>
    χ v.1 * act π h⁻¹ (χ v.2.1) *
      (act π s ((χ v.2.2.1)^m) * act π h⁻¹ (act π s ((χ v.2.2.2)^m)))) (by
    intro v w
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul,mul_pow]
    ac_rfl)

theorem assemble_apply (h s : G) (m : ℕ) (v : Four Kˣ) :
    assemble χ h s m v =
      χ v.1 * act π h⁻¹ (χ v.2.1) *
        (act π s ((χ v.2.2.1)^m) * act π h⁻¹ (act π s ((χ v.2.2.2)^m))) := rfl

theorem assemble_first (h s : G) (m : ℕ) (x : Kˣ) :
    assemble χ h s m (x,1,1,1) = χ x := by simp [assemble_apply]

end Assembly

section Transport

variable {q d : ℕ} {π : G →* DihedralGroup d} {f s : G} {i : ZMod d}
  {K : Type*} [Field K] {χ : Kˣ →* Image π}

private theorem positive_transport (hh : π h = r 1) (hf : π f = r 2)
    (hχ : ∀ x, act π f (χ x) = (χ x)^(q^2)) (x : Kˣ) :
    act π h⁻¹ (act π h⁻¹ (χ (x^(q^2)))) = χ x := by
  have he : π (h⁻¹*h⁻¹*f) = 1 := by
    rw [← mul_inv_rev,← sq,map_mul,map_inv,turn_sq hh,hf,inv_mul_cancel]
  rw [map_pow,← hχ,← act_mul,← act_mul,act_kernel he]

private theorem negative_transport (hh : π h = r 1) (hf : π f = r 2)
    (hs : π s = sr i) (hχ : ∀ x, act π f (χ x) = (χ x)^(q^2)) (m : ℕ) (x : Kˣ) :
    act π h⁻¹ (act π h⁻¹ (act π s ((χ x)^m))) = act π s ((χ (x^(q^2)))^m) := by
  rw [← act_mul,← act_mul,act_eq (negative_turn hh hs hf),act_mul,map_pow,hχ,map_pow χ]

/-- Both signs have the correct wrapped translation law, obtained from
the same arithmetic Frobenius acting on one inertia generator. -/
theorem assemble_translate (hh : π h = r 1) (hf : π f = r 2)
    (hs : π s = sr i) (hχ : ∀ x, act π f (χ x) = (χ x)^(q^2)) (m : ℕ)
    {v w : Four Kˣ} (h₀ : w.1^(q^2) = v.2.1) (h₁ : w.2.1 = v.1)
    (h₂ : w.2.2.1 = v.2.2.2^(q^2)) (h₃ : w.2.2.2 = v.2.2.1) :
    assemble χ h s m w = act π h⁻¹ (assemble χ h s m v) := by
  rw [assemble_apply,assemble_apply,← h₀,h₁,h₂,h₃,map_mul,map_mul,map_mul,
    positive_transport hh hf hχ,negative_transport hh hf hs hχ]
  ac_rfl

end Transport


variable {q d : ℕ} {π : G →* DihedralGroup d} {f : G} {K E : Type*}
    [Field K] [AddCommGroup E] {D : Elliptic.Data q d E K}

/-- A choice of markings for the horizontal reciprocity product.
The positive primitive unit corresponds to the given tame generator.
The reflection and the power on the opposite sign are existential
marking data, and no numerical convention for either is assumed.

The quantifier over χ is nonvacuous by `TameLaw.unique_symbol`.
These are assumptions about arithmetic geometry, independent of
the Hecke algebra and the coefficient ring. -/
structure TameLaw (D : Elliptic.Data q d E K) (π : G →* DihedralGroup d) (z : G) where
  deck : G
  frob : D.twist → G
  root : Kˣ
  gen : ∀ x : Kˣ, ∃ n : ℕ, root^n=x
  reflect : G
  reflection : ∃ i, π reflect = sr i
  m : ℕ
  product : ∀ χ : Kˣ →* Image π, (χ root).val = project π z →
    ∀ x : D.twist, x ≠ 0 → ∀ v : Four Kˣ,
      forget v = four D (fun Z => D.x Z + D.x x.val) →
      (assemble χ deck reflect m v).val⁻¹ =
        project π ((frob x)^2) * project π ((frob (-x))^2) / project π ((frob 0)^2)^2

namespace TameLaw

variable [Fintype K] (C : TameLaw D π z)

theorem unique_symbol (hK : Fintype.card K=q^d) (hd : Even d) (hq : 0<q) (hz : π z=1)
    (hf : π f=r 2) (hw : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2)) :
    ∃! χ : Kˣ →* Image π, χ C.root = inertia hz := by
  apply cyclic_symbol C.gen
  rw [Nat.card_eq_fintype_card,hK]
  exact inertia_period hd hq hz hf hw

/-- Reconstruction of the local homomorphism, inertia class and all
the naturality identities from one tame relator and the marked product. -/
def symbols (hK : Fintype.card K=q^d) (hd : Even d) (hq : 0<q) (hz : π z=1)
    (hf : π f=r 2) (hw : ∃ t : G, ProTwo t ∧ f*z*f⁻¹ = t*z^(q^2))
    (hh : π C.deck=r 1) (hpt : ∀ x, π (C.frob x)=sr 0) : Symbols D π z := by
  let χ := Classical.choose (C.unique_symbol hK hd hq hz hf hw).exists
  have hχ : χ C.root = inertia hz :=
    Classical.choose_spec (C.unique_symbol hK hd hq hz hf hw).exists
  have hval : (χ C.root).val=project π z := congrArg Subtype.val hχ
  have ha (x : Kˣ) : act π f (χ x) = (χ x)^(q^2) := by
    obtain ⟨j,rfl⟩ := C.gen x
    rw [map_pow,hχ,map_pow,tame_action hz hw,pow_right_comm]
  refine ⟨C.deck,C.frob,?_,assemble χ C.deck C.reflect C.m,?_,?_,C.product χ hval⟩
  · intro x
    rw [sq,map_mul,hpt,sr_mul_sr,sub_self,r_zero]
  · exact ⟨(C.root,1,1,1),by rw [assemble_first,hval]⟩
  · intro v w h₀ h₁ h₂ h₃
    obtain ⟨i,hi⟩ := C.reflection
    rw [assemble_translate hh hf hi ha C.m h₀ h₁ h₂ h₃,act_val,map_inv,inv_inv]

end TameLaw

end BinaryHecke.Weak.Local
