import BinarySecant.DualLines

/-!
# Evaluation and changes of field for plane coefficients
-/

namespace BinarySecant.Dual

open BinaryCircle.Plane

variable {K k : Type*} [Field K] [Field k]

theorem pair_eval (X : M K) (i j : Option K) :
    pair X (splitForm i j) = (raw X).eval i j := by
  cases i <;> cases j <;>
    simp only [pair,polar,splitForm,raw_seg,vector,Prod.fst_swap,Prod.snd_swap,Raw.eval] <;>
    ring

def rawToMat (A : Raw K) : M K := !![A.e,A.t;A.u,A.f]

omit [Field K] in
@[simp] theorem raw_rawToMat (A : Raw K) : raw (rawToMat A) = A := rfl

omit [Field K] in
@[simp] theorem rawToMat_raw (A : M K) : rawToMat (raw A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem eval_scale (a : K) (X : M K) (i j : Option K) :
    (raw (a • X)).eval i j = a * (raw X).eval i j := by
  rw [raw_smul,Raw.scale_eval]

theorem pair_map (ι : k →+* K) (A B : M k) :
    pair (ι.mapMatrix A) (ι.mapMatrix B) = ι (pair A B) := by
  simp [pair,raw,polar]

theorem qform_map (ι : k →+* K) (A : M k) :
    qform (ι.mapMatrix A) = ι (qform A) := by
  simp [qform,raw,singular]

theorem eval_map (ι : k →+* K) (A : M k) (i j : Option k) :
    (raw (ι.mapMatrix A)).eval (i.map ι) (j.map ι) = ι ((raw A).eval i j) := by
  cases i <;> cases j <;> simp [Raw.eval,raw]

end BinarySecant.Dual

