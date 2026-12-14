import BinaryCM.Base
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-! Transfer of the exact homogeneous identities to a residue field. -/
noncomputable section
namespace BinaryCM.Transfer

open Polynomial IsLocalRing

section Maps

variable {K S : Type*} [CommRing K] [CommRing S]

def coords (f : K →+* S) (v : K × K) : S × S := (f v.1, f v.2)

theorem coords_inj {f : K →+* S} (hf : Function.Injective f) :
    Function.Injective (coords f) := by
  intro v w h
  exact Prod.ext (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h))

theorem coords_surj {f : K →+* S} (hf : Function.Surjective f) :
    Function.Surjective (coords f) := by
  rintro ⟨x,y⟩
  obtain ⟨x',rfl⟩ := hf x
  obtain ⟨y',rfl⟩ := hf y
  exact ⟨(x',y'),rfl⟩

theorem coords_homogen (f : K →+* S) (p : K[X]) (n : ℕ) (v : K × K) :
    f (homogen n p v) = homogen n (p.map f) (coords f v) := by
  simp only [homogen, coords, map_sum, map_mul, map_pow, coeff_map]

theorem coords_ev (f : K →+* S) (F : Pair K) (n : ℕ) (v : K × K) :
    coords f (F.ev n v) = (F.map f).ev n (coords f v) :=
  Prod.ext (coords_homogen f F.p n v) (coords_homogen f F.d n v)

theorem coords_dup (f : K →+* S) (a : K) :
    Function.Semiconj (coords f) (dup a) (dup (f a)) := by
  intro v
  simp [coords, dup, map_ofNat]

theorem good_map [Nontrivial S] (f : K →+* S) {F : Pair K} {n : ℕ} {h : K}
    (hF : F.Good n h) : (F.map f).Good n (f h) := by
  rcases hF with ⟨hm,hp,hd,hc⟩
  refine ⟨hm.map _, (hm.natDegree_map _).trans hp, lt_of_le_of_lt natDegree_map_le hd, ?_⟩
  exact (coeff_map f _).trans (congrArg f hc)

theorem commutes_lift {f : K →+* S} (hf : Function.Injective f)
    {F : Pair K} {n : ℕ} {a : K}
    (h : (F.map f).Commutes n (f a)) : F.Commutes n a := by
  intro v
  apply coords_inj hf
  rw [coords_ev, coords_dup f a v, h, coords_dup f a, coords_ev]

theorem commutes_map {f : K →+* S} (hf : Function.Surjective f)
    {F : Pair K} {n : ℕ} {a : K} (h : F.Commutes n a) :
    (F.map f).Commutes n (f a) := by
  intro w
  obtain ⟨v,rfl⟩ := coords_surj hf w
  rw [← coords_dup f a, ← coords_ev, ← coords_ev, ← coords_dup f a, h]

theorem composes_lift {f : K →+* S} (hf : Function.Injective f)
    {G F : Pair K} {e : ℕ} {a : K}
    (h : (G.map f).Composes (F.map f) e (f a)) : G.Composes F e a := by
  intro v
  apply coords_inj hf
  rw [coords_ev, coords_ev, h, (coords_dup f a).iterate_right e v]

theorem composes_map {f : K →+* S} (hf : Function.Surjective f)
    {G F : Pair K} {e : ℕ} {a : K} (h : G.Composes F e a) :
    (G.map f).Composes (F.map f) e (f a) := by
  intro w
  obtain ⟨v,rfl⟩ := coords_surj hf w
  rw [← coords_ev, ← coords_ev, h, (coords_dup f a).iterate_right e v]

end Maps
end BinaryCM.Transfer

