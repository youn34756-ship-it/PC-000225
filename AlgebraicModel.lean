import ContactPoly
import CertificateCore
import SlopeCore

namespace PC225
noncomputable section
open scoped BigOperators

def algebraicWeights (z : Vec 11) : DualWeights :=
  ⟨100000*z 0, 100000*z 1, 100000*z 2, 100*z 3, z 4/(10:ℝ)^76⟩

def algEnergy (z : Vec 11) : Fin 4 → ℝ := ![1/100,1,z 9,z 10]
def algSpin : Fin 4 → ℕ := ![18,76,0,144]
def algMass (z : Vec 11) : Fin 4 → ℝ := ![z 5,z 6,z 7,z 8]
def algX (i : Fin 4) : ℝ := (algSpin i : ℝ)*((algSpin i : ℝ)+1)
def algIntegral (z : Vec 11) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∑ i : Fin 4, algMass z i * f (algEnergy z i) (algX i)

namespace RExpr
variable {n : ℕ}
def scale (q : ℚ) (e : RExpr n) := mul (lit q) e
def plusConst (e : RExpr n) (q : ℚ) := add e (lit q)
def pEval : List (RExpr n) → RExpr n → RExpr n
  | [], _ => lit 0
  | a::as, x => add a (mul x (pEval as x))
def pQuot : List (RExpr n) → RExpr n → List (RExpr n)
  | [], _ => []
  | _::as, x => pEval as x :: pQuot as x

theorem eval_pEval (p : List (RExpr n)) (x : RExpr n) (z : Vec n) :
    (pEval p x).eval z = ContactPoly.eval (p.map (fun e => e.eval z)) (x.eval z) := by
  induction p with
  | nil => norm_num [pEval,eval,ContactPoly.eval]
  | cons a p ih => simp only [pEval,eval,List.map_cons,ContactPoly.eval,ih]

theorem eval_pQuot (p : List (RExpr n)) (x : RExpr n) (z : Vec n) :
    (pQuot p x).map (fun e => e.eval z) =
      ContactPoly.quot (p.map (fun e => e.eval z)) (x.eval z) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [pQuot,List.map_cons,ContactPoly.quot,eval_pEval,ih]
end RExpr

-- The list represents a*A+b*B+c*C+d*beta. Every coefficient is
-- a rational affine expression in the five scaled dual variables.
def coefficientExprs (a b c d : ℚ) : List (RExpr 11) :=
  let eta := RExpr.scale 100 (RExpr.var 3 : RExpr 11)
  let l0 := RExpr.scale 100000 (RExpr.var 0 : RExpr 11)
  let l1 := RExpr.scale 100000 (RExpr.var 1 : RExpr 11)
  let l2 := RExpr.scale 100000 (RExpr.var 2 : RExpr 11)
  let z : RExpr 11 := RExpr.lit 0
  [RExpr.scale (d/(10:ℚ)^76) (RExpr.var 4)] ++ List.replicate 19 z ++
  [RExpr.lit (4*a), z, RExpr.lit (7*c/2500),
   RExpr.add (RExpr.lit (193*a/1250+193*b/625)) (RExpr.scale (6*a/25+12*b/25) eta),
   RExpr.add (RExpr.add (RExpr.lit (-1801*a/5000-81*b/1250-81*c/5000))
      (RExpr.scale (-12*a/25) eta)) (RExpr.scale (-a) l0),
   RExpr.add (RExpr.lit (-1107*a/1250-369*b/625)) (RExpr.scale (-27*a/25-18*b/25) eta),
   RExpr.add (RExpr.add (RExpr.lit (719*a/500+16*b/125+2*c/125))
      (RExpr.scale (36*a/25) eta)) (RExpr.scale (-a) l1),
   RExpr.lit (-12*a/25-24*b/125),
   RExpr.add (RExpr.lit (42*a/125)) (RExpr.scale (-a) l2)]

def evaluateCoeffs (p : List (RExpr 11)) (z : Vec 11) : List ℝ :=
  p.map (fun e => e.eval z)

theorem coeffs_identity (a b c d : ℚ) (z : Vec 11) (y : ℝ) :
    ContactPoly.eval (evaluateCoeffs (coefficientExprs a b c d) z) y =
      (a:ℝ)*energyA (algebraicWeights z) y +
      (b:ℝ)*energyB (algebraicWeights z) y +
      (c:ℝ)*energyC y + (d:ℝ)*(algebraicWeights z).beta := by
  norm_num [coefficientExprs,evaluateCoeffs,RExpr.scale,RExpr.eval,
    ContactPoly.eval,List.replicate_succ,algebraicWeights,energyA,energyB,energyC]
  push_cast
  ring

def spinIntX (J : ℕ) : ℤ := (J:ℤ)*((J:ℤ)+1)
def spinExprs (J : ℕ) : List (RExpr 11) :=
  coefficientExprs 1 (spinIntX J : ℚ) ((spinIntX J : ℚ)^2)
    (crossingInt (spinIntX J) : ℚ)
def spinP (z : Vec 11) (J : ℕ) : List ℝ := evaluateCoeffs (spinExprs J) z

theorem spinP_identity (z : Vec 11) (J : ℕ) (y : ℝ) (hy : y ≠ 0) :
    ContactPoly.eval (spinP z J) y =
      clearedResidual (algebraicWeights z) y ((J:ℝ)*((J:ℝ)+1)) := by
  rw [energy_expansion _ _ _ hy,crossing_expansion]
  unfold spinP spinExprs
  rw [coeffs_identity]
  push_cast
  rw [crossingInt_cast]
  unfold spinIntX
  push_cast
  ring

def shortSpinZero : List (RExpr 11) := (spinExprs 0).drop 20
theorem short_zero_identity (z : Vec 11) (y : ℝ) :
    ContactPoly.eval (spinP z 0) y =
      y^20 * ContactPoly.eval (evaluateCoeffs shortSpinZero z) y := by
  norm_num [spinP,spinExprs,shortSpinZero,spinIntX,crossingInt,coefficientExprs,
    evaluateCoeffs,RExpr.scale,RExpr.eval,ContactPoly.eval,List.replicate_succ]
  ring

-- Tail polynomials: the constant, linear and quadratic coefficients
-- after shifting X by 65792. Higher coefficients are nonnegative.
def tailExprs (i : Fin 3) : List (RExpr 11) :=
  ![coefficientExprs 1 65792 (65792^2) (tailN0:ℚ),
    coefficientExprs 0 1 (2*65792) (tailN1:ℚ),
    coefficientExprs 0 0 1 (tailN2:ℚ)] i

theorem tail0_identity (z : Vec 11) (y : ℝ) :
    ContactPoly.eval (evaluateCoeffs (tailExprs 0) z) y =
      energyA (algebraicWeights z) y + energyB (algebraicWeights z) y*65792 +
      energyC y*65792^2 + (algebraicWeights z).beta*(tailN0:ℝ) := by
  simp only [tailExprs,Matrix.cons_val_zero]
  rw [coeffs_identity]
  push_cast
  ring

theorem tail1_identity (z : Vec 11) (y : ℝ) :
    ContactPoly.eval (evaluateCoeffs (tailExprs 1) z) y =
      energyB (algebraicWeights z) y + 2*energyC y*65792 +
      (algebraicWeights z).beta*(tailN1:ℝ) := by
  norm_num [tailExprs,Fin.isValue,coeffs_identity]
  push_cast
  ring

theorem tail2_identity (z : Vec 11) (y : ℝ) :
    ContactPoly.eval (evaluateCoeffs (tailExprs 2) z) y =
      energyC y + (algebraicWeights z).beta*(tailN2:ℝ) := by
  norm_num [tailExprs,Fin.isValue,coeffs_identity]
  push_cast
  ring

-- Strictly positive polynomial on the whole infinite-spin tail.
theorem alg_tail_positive (z : Vec 11) (y X : ℝ) (hy : y ≠ 0)
    (hX : 65792 ≤ X) (hb : 0 ≤ (algebraicWeights z).beta)
    (h0 : 0 < ContactPoly.eval (evaluateCoeffs (tailExprs 0) z) y)
    (h1 : 0 ≤ ContactPoly.eval (evaluateCoeffs (tailExprs 1) z) y)
    (h2 : 0 ≤ ContactPoly.eval (evaluateCoeffs (tailExprs 2) z) y) :
    0 < clearedResidual (algebraicWeights z) y X := by
  rw [tail0_identity] at h0
  rw [tail1_identity] at h1
  rw [tail2_identity] at h2
  unfold tailN0 at h0
  unfold tailN1 at h1
  unfold tailN2 at h2
  rw [energy_expansion _ _ _ hy,crossing_expansion,crossing_tail_expansion]
  have hz : 0 ≤ X-65792 := sub_nonneg.mpr hX
  have ht := tailHigh_nonneg (X-65792) hz
  calc
    0 < (energyA (algebraicWeights z) y + energyB (algebraicWeights z) y*65792 +
      energyC y*65792^2 + (algebraicWeights z).beta*(tailN0:ℝ)) +
      (energyB (algebraicWeights z) y + 2*energyC y*65792 +
        (algebraicWeights z).beta*(tailN1:ℝ))*(X-65792) +
      (energyC y + (algebraicWeights z).beta*(tailN2:ℝ))*(X-65792)^2 +
      (algebraicWeights z).beta*tailHigh (X-65792) := by
      unfold tailN0 tailN1 tailN2
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h0 (mul_nonneg h1 hz))
          (mul_nonneg h2 (sq_nonneg _))) (mul_nonneg hb ht)
    _ = _ := by norm_num [tailN0,tailN1,tailN2]; ring

#print axioms RExpr.eval_pEval
#print axioms RExpr.eval_pQuot
#print axioms coeffs_identity
#print axioms spinP_identity
#print axioms short_zero_identity
#print axioms tail0_identity
#print axioms tail1_identity
#print axioms tail2_identity
#print axioms alg_tail_positive
end
end PC225
