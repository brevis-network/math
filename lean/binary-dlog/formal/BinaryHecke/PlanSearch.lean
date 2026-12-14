import BinaryHecke.Finish
import BinaryLog.Search
import BinaryLog.PrimePowerCost
import BinaryKummer.Realize

/-!
# Explicit selection of the points and decoder of a Hecke plan

The search for the translation and each search for an ordinate visit
only the labelled field of size q². In particular neither search uses
an enumeration of the field containing the Lang point. The second
decoder orbit is chosen by testing the s² sampling scalars.
-/

namespace BinaryHecke.Finish

open BinaryLog BinaryKummer Parameters

variable {n a s q N C : ℕ} {F I J K E : Type*} [Field F] [Field I] [Field J]
  [Field K] [AddCommGroup E] {A H : K}

/-- Coordinate constructor for affine points with nonzero abscissa.
Only its output on solutions of the curve equation matters. -/
def Represents (D : Elliptic.Data q N E K) (A H : K) (mk : K → K → E) : Prop :=
  ∀ z y, z ≠ 0 → y^2+z*y=z^3+A*z^2+H^2 → mk z y ≠ 0 ∧ D.x (mk z y) = z

theorem exists_constructor {D : Elliptic.Data q N E K} (model : Anti.Ordinary D A H) :
    ∃ mk, Represents D A H mk := by
  classical
  have hw (z y : K) : ∃ v, z ≠ 0 → y^2+z*y=z^3+A*z^2+H^2 → v ≠ 0 ∧ D.x v = z := by
    by_cases h : z ≠ 0 ∧ y^2+z*y=z^3+A*z^2+H^2
    · obtain ⟨v,hv,hx,_⟩ := model.realize z y h.1 h.2
      exact ⟨v,fun _ _ => ⟨hv,hx⟩⟩
    · exact ⟨0,fun hn he => (h ⟨hn,he⟩).elim⟩
  choose mk hmk using hw
  exact ⟨mk,hmk⟩

namespace PlanSearch

variable [DecidableEq K]

/-- Test one translation in the quadratic extension of the curve's base field. -/
def shiftTest (a s : ℕ) (A c : K) : Bool :=
  decide (c^(s^4)=c ∧ c^(s^2)≠c ∧ Orbit.tr (4*a) c=1+Orbit.tr (8*a) A)

def shift (a s : ℕ) (A : K) (ι : J →+* K) (labels : J ≃ Fin (q^2)) : K :=
  ι (((Search.elements labels).find? fun y => shiftTest a s A (ι y)).getD 0)

/-- Solve the ordinary affine equation at z in the same labelled field. -/
def ordinate (A H z : K) (ι : J →+* K) (labels : J ≃ Fin (q^2)) : K :=
  ι (((Search.elements labels).find? fun y =>
    decide ((ι y)^2 + z*ι y = z^3 + A*z^2 + H^2)).getD 0)

variable [Fintype J]

theorem ordinate_spec {D : Elliptic.Data q N E K} (model : Anti.Ordinary D A H)
    (ι : J →+* K) (labels : J ≃ Fin (q^2)) {V : E}
    (hne : V ≠ 0) (hπ : D.π V = -V) :
    let z := D.x V
    let y := ordinate A H z ι labels
    y^2 + z*y = z^3 + A*z^2 + H^2 := by
  have hy : model.y V ^ (q^2) = model.y V := by
    rw [sq,pow_mul,← model.coord _ hne,← model.coord _ (D.frob_ne _ hne),
      hπ,map_neg,hπ,neg_neg]
  have hj : Fintype.card J = q^2 := (Fintype.card_congr labels).trans (Fintype.card_fin _)
  obtain ⟨y,he⟩ := (Realize.fixed_iff hj ι (model.y V)).mp hy
  let test := fun w => decide ((ι w)^2 + D.x V*ι w = D.x V^3+A*D.x V^2+H^2)
  have ht : test y = true := by
    apply decide_eq_true
    rw [he]
    exact model.affine V hne
  obtain ⟨w,hw,hw'⟩ := Search.first_valid labels test ⟨y,ht⟩
  dsimp only
  unfold test at hw
  rw [ordinate,hw,Option.getD_some]
  exact of_decide_eq_true hw'

/-- Both affine solutions in this fibre are anti-rational, so the first
ordinate accepted by the search is sufficient. -/
theorem lift_spec {D : Elliptic.Data q N E K} (model : Anti.Ordinary D A H)
    {mk : K → K → E} (hmk : Represents D A H mk)
    (ι : J →+* K) (labels : J ≃ Fin (q^2)) {z : K} (hz : z ≠ 0)
    (hex : ∃ V, V ≠ 0 ∧ D.π V = -V ∧ D.x V = z) :
    let W := mk z (ordinate A H z ι labels)
    W ≠ 0 ∧ D.π W = -W ∧ D.x W = z := by
  obtain ⟨V,hv,hπ,rfl⟩ := hex
  obtain ⟨hw,hx⟩ := hmk _ _ hz (ordinate_spec model ι labels hv hπ)
  refine ⟨hw,?_,hx⟩
  rcases D.pair _ _ hw hv hx with he|he
  · rw [he,hπ]
  · rw [he,map_neg,hπ]

variable [Fintype K] [CharP K 2]

theorem shift_spec (p : Good n a s q N C) (hK : Fintype.card K = q^N)
    (hA : A^q = A) (ι : J →+* K) (labels : J ≃ Fin (q^2)) :
    let c := shift a s A ι labels
    c^(s^4)=c ∧ c^(s^2)≠c ∧ Orbit.tr (4*a) c=1+Orbit.tr (8*a) A := by
  have hk : Fintype.card K = s^(8*N) := by rw [pow_mul,← p.q_eq,hK]
  have ha : A^(s^8)=A := by rw [← p.q_eq,hA]
  obtain ⟨c,hc,hc₂,ht⟩ := Orbit.choose_shift_finite p.s_eq
    (by have := p.s_large; omega) p.N_pos hk ha
  have hj : Fintype.card J = q^2 := (Fintype.card_congr labels).trans (Fintype.card_fin _)
  have hcq : c^q=c := by rw [p.q_eq]; exact Orbit.fixed_double hc
  obtain ⟨x,hx⟩ := (Realize.fixed_iff hj ι c).mp (by rw [sq,pow_mul,hcq,hcq])
  obtain ⟨w,hw,hw'⟩ := Search.first_valid labels (fun y => shiftTest a s A (ι y))
    ⟨x,by rw [hx]; exact decide_eq_true ⟨hc,hc₂,ht⟩⟩
  dsimp only
  rw [shift,hw,Option.getD_some]
  exact of_decide_eq_true hw'

theorem size (p : Good n a s q N C) : 256*(8*N)^2 ≤ s := by
  rw [p.N_eq,← Nat.mul_assoc]
  exact p.lower

variable [DecidableEq I]

/-- Search for the second orbit with the explicit first coordinate. -/
def decoder (p : Good n a s q N C) (e : I →+* K) (x : K)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) :
    Pipeline.Data a (8*N) F I K :=
  let u := ((Search.elements idx).find? (Search.passScalar s (8*N) e x)).getD 0
  have hd : 3 ≤ 8*N := by have := p.N_pos; omega
  have hle : 8*N ≤ 2^a := by
    rw [← p.s_eq]
    have := (Pipeline.size_bounds hd (size p)).2.1
    omega
  let ξ := (Fin.castLEEmb hle).trans enc.symm.toEmbedding
  ⟨e,x,u,enc,ξ,⟨0,by omega⟩⟩

variable [Fintype I]

omit [Fintype K] in
theorem decoder_sound (p : Good n a s q N C) (e : I →+* K) {x : K}
    (hx : Orbit.Full x s (8*N)) (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) :
    Pipeline.Sound s (decoder p e x enc idx) := by
  have hi : Fintype.card I = s^2 := by
    rw [p.s_eq]
    exact (Fintype.card_congr idx).trans (Fintype.card_fin _)
  have hd : 3 ≤ 8*N := by have := p.N_pos; omega
  obtain ⟨v,hv,hsep,hne,_⟩ := choose_scalar K I e x hi hd (size p) (hx.inj p.s_eq)
  obtain ⟨u,hu,hpass⟩ := Search.first_valid idx (Search.passScalar s (8*N) e x)
    ⟨v,(Search.passScalar_iff ..).mpr ⟨hv,hne,hsep⟩⟩
  obtain ⟨hf,hzero,hinj⟩ := (Search.passScalar_iff ..).mp hpass
  have hn : u ≠ 0 := by
    intro hz
    have he := hzero (⟨0,by omega⟩,true)
    simp [orbit,hz] at he
  simp only [decoder,hu,Option.getD_some]
  exact ⟨hd,p.s_eq,size p,hi,hf,hn,hx.period,hx.moves 2 (by decide) hd,hinj,hzero⟩

end PlanSearch


variable [DecidableEq I] [DecidableEq K]

/-- The complete sample selection procedure. The ambient type K needs
only field operations and equality for this definition. -/
def prepare (p : Good n a s q N C) (D : Elliptic.Data q N E K)
    (A H : K) (mk : K → K → E) (e : I →+* K) (ι : J →+* K)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (labels : J ≃ Fin (q^2)) :
    Plan a N F I E K :=
  let c := PlanSearch.shift a s A ι labels
  let β := (D.alpha/Orbit.scalar s H+c)⁻¹
  let point := fun i =>
    let z := Orbit.scalar s H * (e i+c)
    mk z (PlanSearch.ordinate A H z ι labels)
  ⟨PlanSearch.decoder p e β enc idx,point⟩

variable [Fintype I] [Fintype J] [Fintype K] [CharP K 2]
  {D : Elliptic.Data q N E K} {mk : K → K → E}

/-- The anti-rational points and the two decoder orbits are correct
for any labellings and any compatible field embeddings. -/
theorem prepare_valid (p : Good n a s q N C) (model : Anti.Ordinary D A H)
    (hK : Fintype.card K = q^N) (hA : A^q=A) (hH : H^q=H) (hmv : H^(s^4) ≠ H)
    (hmk : Represents D A H mk) (e : I →+* K) (ι : J →+* K)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (labels : J ≃ Fin (q^2)) :
    Valid s D H (prepare p D A H mk e ι enc idx labels) := by
  have hq := p.q_eq
  subst q
  let c := PlanSearch.shift a s A ι labels
  obtain ⟨hc,hc₂,ht⟩ := PlanSearch.shift_spec p hK hA ι labels
  have hf := Orbit.inverse_full p.s_eq p.N_even hH hmv hc D.period D.full
  refine ⟨PlanSearch.decoder_sound p e hf enc idx,hmv,c,rfl,?_⟩
  intro i
  have hi : Fintype.card I = s^2 := by
    rw [p.s_eq]
    exact (Fintype.card_congr idx).trans (Fintype.card_fin _)
  have he : e i ^ (s^2)=e i := by rw [← map_pow,← hi,FiniteField.pow_card]
  obtain ⟨hn,hz,htr⟩ := Orbit.line_anti p.s_eq hH hmv hc hc₂ ht he
  have heq : s^8=2^(8*a) := by rw [Nat.mul_comm 8 a]; exact p.q_power
  have hcurve := model.curve hK p.q_power p.N_even hA hH
  have hex := Anti.lift_of_trace D hcurve heq hH hn hz htr
  exact PlanSearch.lift_spec model hmk ι labels hn hex

omit [DecidableEq I] [DecidableEq K] in
/-- The two small-field embeddings exist in every compatible ambient field. -/
theorem prepare_embeddings [CharP I 2] [CharP J 2] (p : Good n a s q N C)
    (hK : Fintype.card K = q^N) (idx : I ≃ Fin ((2^a)^2)) (labels : J ≃ Fin (q^2)) :
    Nonempty (I →+* K) ∧ Nonempty (J →+* K) := by
  have hk : Fintype.card K = 2^(a*8*N) := by rw [hK,p.q_power,pow_mul 2 (a*8)]
  have hi : Fintype.card I = 2^(a*2) :=
    (Fintype.card_congr idx).trans ((Fintype.card_fin _).trans (pow_mul _ _ _).symm)
  have hj : Fintype.card J = 2^(a*8*2) := by
    rw [Fintype.card_congr labels,Fintype.card_fin,p.q_power,pow_mul 2 (a*8)]
  exact ⟨Family.binary_embedding ⟨4*N,by ring⟩ hi hk,
    Family.binary_embedding (Nat.mul_dvd_mul_left _ p.N_even.two_dvd) hj hk⟩

variable [Fintype F] {G : Type*} [Field G] [Fintype G]

/-- The reduction now needs no external choice of a translation, an
anti-rational lift or a sound decoder. -/
theorem solve_prepared (p : Good n a s q N C) (model : Anti.Ordinary D A H)
    (hK : Fintype.card K = q^N) (hA : A^q=A) (hH : H^q=H) (hmv : H^(s^4) ≠ H)
    (hmk : Represents D A H mk) (e : I →+* K) (ι : J →+* K)
    (enc : F ≃ Fin (2^a)) (idx : I ≃ Fin ((2^a)^2)) (labels : J ≃ Fin (q^2))
    (W : Projection K (q^N-1) (remaining n q C))
    (log : E → ZMod (remaining n q C)) (hlog : Relative D W log)
    (hG : Fintype.card G = 2^n) (f : G →+* K) (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) :
    Correct x y (solve p (prepare p D A H mk e ι enc idx labels) log (f x) (f y)) :=
  solve_correct p (prepare_valid p model hK hA hH hmv hmk e ι enc idx labels)
    W log hlog hG f x y hx hy

section Work

omit [Field I] [Field J] [DecidableEq I] [Fintype I] [Fintype J] in
/-- Search slots for one translation, one ordinate per abscissa and
one second-orbit parameter, with the selected translation saved. -/
theorem search_slots (p : Good n a s q N C)
    (idx : I ≃ Fin ((2^a)^2)) (labels : J ≃ Fin (q^2)) :
    let r := (Search.elements idx).length
    let t := (Search.elements labels).length
    r = s^2 ∧ t = q^2 ∧ t+r*t+r ≤ 3*q^3 := by
  have hs : s^2 ≤ q := by
    rw [p.q_eq]
    exact Nat.pow_le_pow_right (by have := p.s_large; omega) (by decide)
  have hq : q^2 ≤ q^3 := Nat.pow_le_pow_right p.q_pos (by decide)
  have hq' : q ≤ q^3 := Nat.le_self_pow (by decide) _
  have ht : s^2*q^2 ≤ q^3 := by
    rw [pow_succ' q 2]
    exact Nat.mul_le_mul_right _ hs
  simp only [Search.length_elements,← p.s_eq]
  exact ⟨trivial,trivial,by omega⟩

omit [Field I] [DecidableEq I] [Fintype K] [CharP K 2] in
/-- Comparisons to fill the complementary logarithm table, including a
fresh generator search for each row. -/
theorem smooth_comparisons (p : Good n a s q N C) (A : I → K)
    (hi : Fintype.card I = s^2) :
    let is := (Finset.univ : Finset I).toList
    (is.map (fun i => (PrimePower.measuredTable A (2^n-1) (smooth n q C)
      (factors p) is i).2)).sum ≤ s^2 * (n*(s^2+q^C)) := by
  intro is
  have hl : is.length = s^2 := by
    rw [show is = (Finset.univ : Finset I).toList from rfl,Finset.length_toList,
      Finset.card_univ,hi]
  have hs : smooth n q C < 2^n := (Nat.div_le_self _ _).trans_lt (Good.M_lt n)
  have hb (r : ℕ) (hr : r.Prime) (hd : r ∣ smooth n q C) : r ≤ q^C := p.small_prime hr hd
  have ht := PrimePower.measuredTable_total A (2^n-1) (factors p) hs hb is is
  rw [hl] at ht
  exact ht

end Work

end BinaryHecke.Finish
