import DLog

/-!
# Small executable checks for the discrete Gaussian construction

Test finite components, actual reductions and the separate small-input branches.
The p=7 CRT checks use literal residues, independent of the analytic method.
The conservative uniform grid is too large for a full nontrivial Lean run.
-/

namespace Examples

open DLog
open DLog.RationalGeometry (QMat QV)

def orderOne (t u v : ℚ) :=
  let C := Program.changes GramLoop.trivial 1 !![t] ![u,v]
  (C.k, C.l, List.ofFn (fun i => List.ofFn (C.M i)))

def bad : GramLoop.Proposal := fun _ _ => GramLoop.store 0

#guard Program.solve (1 : (ZMod 2)ˣ) 1 == some 0
#guard (orderOne 0 1 1).1 == 0
#guard (orderOne 0 2 2).1 == 1
#guard (orderOne 0 2 (1/2)).1 == 2
#guard (orderOne 0 (1/2) (1/2)).1 == 1
#guard (orderOne (1/3) 3 2).1 == 2
-- Even a singular local proposal is rejected and replaced.
#guard (Program.changes bad 1 !![0] ![1/2,1/2]).k == 1
#guard RationalSegment.check [4,1]
#guard !RationalSegment.check [16,4,1]
#guard RationalSegment.cut [1,1/2,2,1/2] == 2
#guard FastMatrix.integerDet !![(0 : ℤ), 1; 2, 3] == -2
#guard FastMatrix.inverse !![(1 : ℚ), 2; 2, 4] == 0

-- A four-dimensional split with cuts 3, 1 and 0.
def sampleBasis : QMat 4 := !![101/100,0,0,0; 0,102/100,51/100,0; 0,0,89/100,0; 0,0,0,2]
theorem sample_pos : 0 < sampleBasis.det := by
  have h : sampleBasis.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  rw [Matrix.det_of_isUpperTriangular h]
  apply Finset.prod_pos
  intro i _
  fin_cases i <;> norm_num [sampleBasis]

def proposal : GramLoop.Proposal
  | 3, _ => GramLoop.store !![0,1,0; 0,0,1; 1,0,0]
  | _, _ => GramLoop.store 1

def four (S : GramLoop.Proposal) := GramLoop.split S 5 (sampleBasis.transpose * sampleBasis)
  (Program.gram_valid sampleBasis sample_pos)
#guard (four proposal).k == 2
#guard (four GramLoop.trivial).k == 3
#guard (FastMatrix.integerDet (four proposal).M).natAbs == 1

def F : QMat 2 := !![1,2/3; 0,5/3]
def c : QV 2 := ![1/3,-2/5]
def h : QV 2 := ![-3/7,2/9]
def ball := ExactBall.rationalBall (RationalCenters.center 1 1 F c h)
  (RationalCenters.axisSq 1 1 F) 4
#guard ball.sort (· ≤ ·) == [[-2,0], [-1,0], [-1,1], [0,0], [0,1], [1,0], [1,1]]
#guard ExactBall.rationalVisits (RationalCenters.center 1 1 F c h)
  (RationalCenters.axisSq 1 1 F) 4 == 12
#eval (ball.sort (· ≤ ·)).map (fun z => (z, RationalGeometry.energy 1 1 F c h (RationalSum.unpack 1 1 z),
     RationalGeometry.angle 1 1 F c h (RationalSum.unpack 1 1 z)))

-- Exactly two boundary points enter at 17/16.
def boundary (r : ℚ) :=
  let B : QMat 2 := !![2,1; 0,3]
  let shift : QV 2 := ![0,1]
  let frequency : QV 2 := ![1/4,0]
  ExactBall.rationalBall (RationalCenters.center 1 1 B shift frequency)
      (RationalCenters.axisSq 1 1 B) r

#guard (boundary 1).card == 0
#guard (boundary (17/16)).card == 2
#guard RationalSum.foldLeaves (fun z => if z = [] then {1,2}
    else if z = [1] then {3,5} else {11})
    (fun x => 100 * x[0]?.getD 0 + (x[1]?.getD 0 : ℤ)) 2 [] == 419

-- Explicit Kannan preparation followed by the independent shortest columns.
def checkReduction {n : ℕ} (G : QMat n) :=
  let A := (Kannan.reduce n G).matrix
  let M := GramLoop.readTable (ExactReduction.proposal n G)
  Kannan.checkedPath (n+1) G && GramLoop.accepts G M &&
    (FastMatrix.integerDet M).natAbs == 1 && A == M

#guard checkReduction (sampleBasis.transpose * sampleBasis)
#guard (Direct.split 5 (sampleBasis.transpose * sampleBasis)).k == 2
#guard checkReduction !![(1 : ℚ),50; 50,2500+1/16]
#guard List.ofFn (GramShortest.search !![(1 : ℚ),50; 50,2500+1/16]) == [50,-1] ||
    List.ofFn (GramShortest.search !![(1 : ℚ),50; 50,2500+1/16]) == [-50,1]

def dense : QMat 5 :=
  !![4,1/3,1/7,0,0; 0,3,-1,0,2; 1,1,7,1,1; 2,0,0,1,1; 0,0,-1,3,2]
#guard checkReduction (dense.transpose * dense)

-- Count every visited node, including the root, at the exact test boundary.
#guard QuasiNodes.nodes !![(1 : ℚ),1/2; 1/2,3/4] == 11
#guard QuasiNodes.nodes (n := 3) 1 == 25
#guard (MeasuredShortest.search !![(1 : ℚ),1/2; 1/2,5/4]).2 == 7

-- Read off the number of local calls and visited nodes in the exact reduction.
def reductionStats {n : ℕ} (G : QMat n) :=
  let x := MeasuredReduction.reduce n G
  let z := MeasuredReduction.proposal G
  let full := Measured.split (n+1) G
  (x.1.finished, x.2, z.2, full.1.k, full.2, ReductionSpec.localWork G == z.2)

#guard reductionStats (1 : QMat 3) == (true, 18, 47, 0, 47, true)
#guard reductionStats (1 : QMat 4) == (true, 44, 98, 0, 98, true)
#guard reductionStats (sampleBasis.transpose * sampleBasis) == (true, 20, 46, 2, 87, true)
#guard reductionStats (dense.transpose * dense) == (true, 47, 77, 0, 77, true)
#guard (Measured.changes 1 !![(1:ℚ)/3] ![3,2]).2 == 20

-- Actual loop boundaries. The wide one-dimensional interval is streamed.
#guard BallStream.fold (fun _ => 0) (fun _ => 1) [1] (100000^2) [] 0 == (200001 : ℕ)
#guard PrimeStream.foldFrom (fun _ => false) (fun n _ => n+1) 1000000 0 1 42 == 42
#guard AuxStream.root 13 == (2 : ZMod 13)
#guard AuxStream.logarithm (2 : ZMod 13) 6 == 5
#guard ProductStream.sum 4 0 (fun _ : Fin 1 => 1) (fun _ => (1, -1)) == (16352, -16352)
#guard ProductStream.precisions 4 100 128 (fun k => (1, ∑ i, ((k i).val : ℤ))) == (1, 0)
#guard ProductStream.precisions 8 50 10 (fun k => (1, ∑ i, ((k i).val : ℤ))) == (11, 10)
#guard Stream.solve (1 : (ZMod 2)ˣ) 1 == some 0

def u7 (a : ℕ) (h : a.Coprime 7) := ZMod.unitOfCoprime a h

-- This lifted base uses a 3841-bit exponent. The ZMod power in the
-- compiled evaluation is computed by binary exponentiation.
#guard FiniteField.liftedBase (u7 2 (by decide)) (2^256) 15 == 2

-- Literal lifts are confined to this integration check of prime scans and CRT.
def smallCRT (target : (ZMod 7)ˣ) : Option ℕ :=
  let base := u7 2 (by decide)
  PrimeStream.solve base target 2 (fun U r => Recover.lift base target 2 U % r)
#guard smallCRT (u7 4 (by decide)) == some 2
#guard smallCRT (u7 3 (by decide)) == none
#guard smallCRT 1 == some 0

-- This small integration example evaluates the integer lift literally.
-- The parameters force the ball branch and satisfy (64*2)^1 < 131.
def u131 (a : ℕ) (ha : a.Coprime 131) := ZMod.unitOfCoprime a ha
#guard BallLift.solve (u131 4 (by decide)) (u131 33 (by decide)) 1 2 2 == some 64
#guard BallLift.solve (u131 4 (by decide)) (u131 2 (by decide)) 1 2 2 == none

-- The ball solvers use their small-input prefix branch at p=23.
def u23 (a : ℕ) (ha : a.Coprime 23) := ZMod.unitOfCoprime a ha
def g23 := u23 2 (by decide)
def h23 := u23 12 (by decide)
def miss23 := u23 5 (by decide)
#guard FastBall.solve g23 h23 == some 10 && FastBall.solve g23 miss23 == none
#guard FastLinear.solve g23 h23 == some 10 && FastLinear.solve g23 miss23 == none
#guard FastPair.solve g23 h23 == some 10 && FastPair.solve g23 miss23 == none
#guard FastPair.solve 1 miss23 == none
#guard FastPair.solve g23 1 == some 0
#guard (FastPair.run g23 h23).1 == 0

-- Actual parity preprocessing and a signed lift. The list includes two zeros.
#guard ParityBuild.queryCount (ParityTable.family !![(1:ℤ),1;0,2]) == 12
#guard (ParityTable.table !![(2 : ℤ),1;0,3]).map List.ofFn ==
    [[0,0],[0,0],[-1,1],[1,-1],[1,0],[-1,0],[0,1],[0,-1]]
#guard BallShort.signedQuery.lift == 48
#guard PairShellStream.counted 3 (N := 1) (fun j => if j.val = 0 then 1/2 else 1/4)
  (fun j => if j.val = 0 then (5,0) else (4,-1/2)) == ((7,1),2)
#guard PairShellStream.counted 3 (N := 0) (fun _ => 0) (fun _ => (9,-4)) == ((9,-4),1)

-- Actual numerical lattice calls, independent of the small-p branch.
-- Compare the rounded integer pairs with audit_adaptive.py.
def tiny (t : ℕ) (z : ℚ × ℚ) :=
  (round (z.1 * 2 ^ t), round (z.2 * 2 ^ t))

def skew : QMat 2 := !![1,1/2; 0,1]
def rect : Matrix (Fin 2) (Fin 1) ℚ := Matrix.of fun _ _ => 1
def off : QV 2 := ![0,1/2]
def normal : Matrix (Fin 2) (Fin 1) ℚ := Matrix.of fun i _ => if i = 0 then 6 else 8

def testOutputs : List (ℤ × ℤ) :=
  [tiny 36 (AdaptiveTheta.theta 1 !![2] ![1] ![1/4] 36),
   tiny 36 (AdaptiveTheta.theta 1 !![2] ![1/2] ![1/8] 36),
   tiny 18 (AdaptiveTheta.theta 2 skew ![1/3,-1/2] ![1/5,1/6] 18),
   tiny 32 (SquareTheta.evaluate AdaptiveTheta.theta normal ![1,-3/4] ![1/5,1/3] 32),
   tiny 16 (SquareTheta.evaluate AdaptiveTheta.theta rect off ![1/8,-1/4] 16)]

#eval testOutputs
#guard testOutputs == [(0,0),(28969226932,11936115710),(195257,8611),
  (30152834,-9797250),(22420,-21131)]

def budget (d Q u t : ℕ) :=
  let j := DuplicationTable.depth d Q u t
  (Q, u, j, DuplicationTable.bits d u j t)

def both {d : ℕ} (F : QMat d) (c : QV d) (t : ℕ) :=
  let q := DuplicationTail.denominator F c
  let Q := AdaptiveTheta.radius F c (ParityTable.prepare F)
  (budget d q (DuplicationTable.massBits d q) t, budget d Q (AdaptiveTheta.mass F c) t)


def costs (t : ℕ) :=
  let B := SquareTheta.basis rect off t
  let c := SquareTheta.shift rect B off
  both B c (t + SquareSeries.height B c + 4)

#eval costs 16
#guard costs 16 == ((35184372088832,184,106,62172),(2,3,11,352))
#guard both skew ![1/3,-1/2] 18 == ((96,48,26,4758),(4,6,14,594))

-- A genuinely mixed pair, the resulting rational inverse factor and its input size.
namespace Coupled
open Matrix
open DLog.PairPoisson
open DLog.RationalGeometry (QCols QV)

private def D : PairGram.Data ℚ 2 1 where
  index := finSumFinEquiv
  fine := ![false, true]
  upper := ![false, false]
  node := ![1/3]
  sign := ![-1]

private def S := D.compute ![1, 2] ![1/2, -1/3] 2 (1/4)

private def packed (Q : PairGram.Output 2) :=
  let R := PairSquares.factor Q.inv
  let A : QCols 1 2 := !![1/3, 2/5]
  let c : QV 2 := ![1/3, 2/7]
  let B := basis 5 A R.R
  let a := shift 1 R.R c
  let φ := modulation 1 R.R Q.G Q.β
  let L := leftInverse 5 A R.R Q.G
  (R.m, PairPayload.payload B a φ, decide (R.Rᵀ * R.R = Q.inv),
    decide (L * B = 1), decide (B *ᵥ (L *ᵥ a) = a), decide (B *ᵥ (L *ᵥ φ) = φ))

#eval packed S
#guard packed S == (31,4752,true,true,true,true)
end Coupled

-- Signed outer ball, explicit four-point filter, certified infinite outer theta sums.
#eval [3, 7, 11].map (ShortTheta.cachedResidue AdaptiveTheta.theta BallShort.signedQuery)

end Examples
