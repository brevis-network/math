import BinaryCircle.PlaneExtract
import BinaryCircle.FourRows

/-!
# Linear change between the Segre and degree-four coordinates

For a translation by L with horizontal coordinate a and
D = a² + a + y(L), the four sections have numerators
(az+c)², a(z²+w)+Dz, a(z²+w)+(D+a)z, and (z+a)².
They are a basis when a and a²+c are nonzero.
-/

namespace BinaryCircle.Plane.Segre

open BinaryHecke.Model

variable {K : Type*} [Field K]

def convert (a D c : K) (B : Raw K) : Raw K :=
  ⟨a^2*B.e+a*(B.t+B.u)+B.f, a*(B.t+B.u),
    D*B.t+(D+a)*B.u, c^2*B.e+a^2*B.f⟩

def swap (B : Raw K) : Raw K := ⟨B.e,B.u,B.t,B.f⟩

theorem swap_hit (B : Raw K) (u v : K × K) :
    hit (swap B) (segre v u) = hit B (segre u v) := by
  simp only [hit_segre,swap]
  ring

theorem swap_row (B : Raw K) (u v : Jet K) (n : ℕ) :
    hit (swap B) (v.row u n) = hit B (u.row v n) := by
  match n with
  | 0 | 1 | 2 | 3 => simp [Jet.row,hit_add,swap_hit] <;> ring
  | _+4 => simp [Jet.row,hit]

theorem convert_swap [CharP K 2] (a D c : K) (B : Raw K) :
    convert a (D+a) c (swap B) = convert a D c B := by
  ext <;> simp only [convert,swap,CharTwo.add_cancel_right] <;> ring

theorem convert_surjective [CharP K 2] {a c : K} (ha : a ≠ 0)
    (hn : a^2+c ≠ 0) (D : K) (B : Raw K) : ∃ U : Raw K, convert a D c U = B := by
  let v := B.t / a
  let u := (B.u + D*v) / a
  let e := (B.f+a^2*(B.e+B.t))/(a^2+c)^2
  let f := B.e+B.t+a^2*e
  have hv : a*v = B.t := mul_div_cancel₀ _ ha
  have hu : a*u = B.u+D*v := mul_div_cancel₀ _ ha
  have he : (a^2+c)^2*e = B.f+a^2*(B.e+B.t) := mul_div_cancel₀ _ (pow_ne_zero _ hn)
  rw [CharTwo.add_sq] at he
  refine ⟨⟨e,v+u,u,f⟩,?_⟩
  ext <;> simp only [convert,f,CharTwo.add_cancel_right,hv] <;> grind

theorem convert_ne {a D c : K} {B : Raw K} (h : (convert a D c B).Nonzero) : B.Nonzero := by
  by_contra he
  simp only [Raw.Nonzero,ne_eq,not_or,not_not] at he
  simp [Raw.Nonzero,convert,he.1,he.2.1,he.2.2.1,he.2.2.2] at h

/-- An invertible projectivity only changes the basis of sections. -/
def pull (M : Mobius K) (B : Raw K) : Raw K :=
  ⟨B.e*(M.a*M.a) + B.t*(M.a*M.c) + B.u*(M.c*M.a) + B.f*(M.c*M.c),
   B.e*(M.a*M.b) + B.t*(M.a*M.d) + B.u*(M.c*M.b) + B.f*(M.c*M.d),
   B.e*(M.b*M.a) + B.t*(M.b*M.c) + B.u*(M.d*M.a) + B.f*(M.d*M.c),
   B.e*(M.b*M.b) + B.t*(M.b*M.d) + B.u*(M.d*M.b) + B.f*(M.d*M.d)⟩

theorem pull_hit (M : Mobius K) (B : Raw K) (u v : K × K) :
    hit (pull M B) (segre u v) = hit B (segre (M.apply u) (M.apply v)) := by
  simp only [hit_segre,pull,Mobius.apply]
  ring

theorem pull_row (M : Mobius K) (B : Raw K) (u v : Jet K) (n : ℕ) :
    hit (pull M B) (u.row v n) = hit B ((u.move M).row (v.move M) n) := by
  match n with
  | 0 | 1 | 2 | 3 => simp only [Jet.row,Jet.move,hit_add,pull_hit]
  | _+4 => simp [Jet.row,hit]

def adj (M : Mobius K) : Mobius K where
  a := M.d
  b := -M.b
  c := -M.c
  d := M.a
  nz := by rw [neg_mul_neg,mul_comm M.d]; exact M.nz

theorem adj_apply (M : Mobius K) (v : K × K) :
    (adj M).apply (M.apply v) = (M.a*M.d-M.b*M.c) • v := by
  ext <;> simp only [adj,Mobius.apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

private theorem raw_ext (A B : Raw K) (h : ∀ u v, hit A (segre u v) = hit B (segre u v)) :
    A = B := by
  ext
  · simpa [hit_segre] using h (1,0) (1,0)
  · simpa [hit_segre] using h (1,0) (0,1)
  · simpa [hit_segre] using h (0,1) (1,0)
  · simpa [hit_segre] using h (0,1) (0,1)

theorem pull_adjoint (M : Mobius K) (B : Raw K) :
    pull M (pull (adj M) B) = B.scale ((M.a*M.d-M.b*M.c)^2) := by
  apply raw_ext
  intro u v
  rw [pull_hit,pull_hit,adj_apply,adj_apply,hit_scale]
  simp only [hit_segre,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem pull_adjoint_ne (M : Mobius K) {B : Raw K} (hB : B.Nonzero) :
    (pull (adj M) B).Nonzero := by
  have h : (pull M (pull (adj M) B)).Nonzero := by
    rw [pull_adjoint]
    exact hB.scale (pow_ne_zero _ M.nz)
  generalize pull (adj M) B = U at *
  by_contra he
  simp only [Raw.Nonzero,ne_eq,not_or,not_not] at he
  simp [Raw.Nonzero,pull,he.1,he.2.1,he.2.2.1,he.2.2.2] at h

/-- A lower triangular change with nonzero diagonal preserves
vanishing through each of the first four orders. -/
def Follows (F G : ℕ → K) : Prop :=
  (∀ n : ℕ, n < 4 → (∀ i, i ≤ n → F i = 0) → G n = 0) ∧
  (∀ n : ℕ, n < 4 → (∀ i, i ≤ n → G i = 0) → F n = 0)

theorem follows {F G : ℕ → K} {a : K} (b c d : K) (ha : a ≠ 0)
    (h₀ : F 0 = a*G 0) (h₁ : F 1 = a*G 1+b*G 0)
    (h₂ : F 2 = a*G 2+b*G 1+c*G 0)
    (h₃ : F 3 = a*G 3+b*G 2+c*G 1+d*G 0) : Follows F G := by
  constructor
  · intro n hn h
    have hz : G 0 = 0 := (mul_eq_zero.mp (h₀.symm.trans (h 0 (by omega)))).resolve_left ha
    by_cases h0 : n = 0
    · rwa [h0]
    have ho : G 1 = 0 := by simpa [h₁,ha,hz] using h 1 (by omega)
    by_cases h1 : n = 1
    · rwa [h1]
    have ht : G 2 = 0 := by simpa [h₂,ha,hz,ho] using h 2 (by omega)
    by_cases h2 : n = 2
    · rwa [h2]
    have he : n = 3 := by omega
    rw [he]
    simpa [h₃,ha,hz,ho,ht] using h 3 (by omega)
  intro n hn h
  have hz := h 0 (by omega)
  interval_cases n
  · rw [h₀,hz,mul_zero]
  · rw [h₁,hz,h 1 le_rfl]; simp
  · rw [h₂,hz,h 1 (by omega),h 2 le_rfl]; simp
  · rw [h₃,hz,h 1 (by omega),h 2 (by omega),h 3 le_rfl]; simp

end BinaryCircle.Plane.Segre
