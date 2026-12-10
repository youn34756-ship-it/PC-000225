import AlgebraicModel
import RootData
import RootCertificateCore

/-! The generated eleven equations are tied to the physical kernels.
The center is only used to locate the root, never assumed to be a root. -/
namespace PC225
noncomputable section
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem root_box_coordinates (z : Vec 11)
    (hz : InBox (centeredBox rootCenterQ rootRadiusQ) z) :
    0 < z 4 ∧ 0 < z 5 ∧ 0 < z 6 ∧ 0 < z 7 ∧ 0 < z 8 ∧
      1/100 < z 9 ∧ z 9 < z 10 ∧ z 10 < 1 := by
  have h4 := hz 4
  have h5 := hz 5
  have h6 := hz 6
  have h7 := hz 7
  have h8 := hz 8
  have h9 := hz 9
  have h10 := hz 10
  norm_num [centeredBox,QInterval.Contains,rootCenterQ,rootRadiusQ] at h4 h5 h6 h7 h8 h9 h10
  exact ⟨by linarith [h4.1],by linarith [h5.1],by linarith [h6.1],
    by linarith [h7.1],by linarith [h8.1],by linarith [h9.1],
    by linarith [h9.2,h10.1],by linarith [h10.2]⟩

structure ContactConditions (z : Vec 11) : Prop where
  beta_pos : 0 < (algebraicWeights z).beta
  masses_pos : ∀ i, 0 < algMass z i
  energy_range : ∀ i, 1/100 ≤ algEnergy z i ∧ algEnergy z i ≤ 1
  inside9 : 1/100 < z 9
  inside10 : z 9 < z 10
  below1 : z 10 < 1
  residual_zero : ∀ i, residual (algebraicWeights z) (algEnergy z i) (algX i) = 0
  deriv0 : ContactPoly.derivEval (evaluateCoeffs shortSpinZero z) (z 9) = 0
  deriv144 : ContactPoly.derivEval (spinP z 144) (z 10) = 0
  energy0 : algIntegral z (fun y _ => y^2) = 1/4
  energy1 : algIntegral z (fun y _ => y^4) = 1/6
  energy2 : algIntegral z (fun y _ => y^6) = 1/8
  slope : algIntegral z G = 2
  crossing : algIntegral z crossingKernel = 0

theorem root_contact_eq0 (z : Vec 11) (h9 : z 9 ≠ 0) (h10 : z 10 ≠ 0) :
    rootExpr0.eval z = residual (algebraicWeights z) (1/100:ℝ) 342 / 100000 := by
  norm_num [rootExpr0, RExpr.eval, RExpr.eval_pow, residual, algebraicWeights,
    K, U, W, G, slopeKernel, curvatureKernel, crossingKernel,crossing_expansion,crossingPoly]
  field_simp [h9,h10]
  <;> ring

theorem root_contact_eq1 (z : Vec 11) (h9 : z 9 ≠ 0) (h10 : z 10 ≠ 0) :
    rootExpr1.eval z = residual (algebraicWeights z) (1:ℝ) 5852 / 100000 := by
  norm_num [rootExpr1, RExpr.eval, RExpr.eval_pow, residual, algebraicWeights,
    K, U, W, G, slopeKernel, curvatureKernel, crossingKernel,crossing_expansion,crossingPoly]
  field_simp [h9,h10]
  <;> ring

theorem root_contact_eq2 (z : Vec 11) (h9 : z 9 ≠ 0) (h10 : z 10 ≠ 0) :
    rootExpr2.eval z = residual (algebraicWeights z) (z 9) 0 / 100000 := by
  norm_num [rootExpr2, RExpr.eval, RExpr.eval_pow, residual, algebraicWeights,
    K, U, W, G, slopeKernel, curvatureKernel, crossingKernel,crossing_expansion,crossingPoly]
  field_simp [h9,h10]
  <;> ring

theorem root_contact_eq3 (z : Vec 11) (h9 : z 9 ≠ 0) (h10 : z 10 ≠ 0) :
    rootExpr3.eval z = residual (algebraicWeights z) (z 10) 20880 / 100000 := by
  norm_num [rootExpr3, RExpr.eval, RExpr.eval_pow, residual, algebraicWeights,
    K, U, W, G, slopeKernel, curvatureKernel, crossingKernel,crossing_expansion,crossingPoly]
  field_simp [h9,h10]
  <;> ring

theorem root_derivative_eq4 (z : Vec 11) (h9 : z 9 ≠ 0) (h10 : z 10 ≠ 0) :
    ContactPoly.derivEval (evaluateCoeffs shortSpinZero z) (z 9) =
    100000*((z 9)^2*rootExpr4.eval z + 2*(z 9)^1*rootExpr2.eval z) := by
  norm_num [rootExpr4,rootExpr2,RExpr.eval,RExpr.eval_pow,
    ContactPoly.derivEval,ContactPoly.eval,evaluateCoeffs,shortSpinZero,
    spinP,spinExprs,spinIntX,crossingInt,coefficientExprs,RExpr.scale,List.replicate_succ]
  field_simp [h9,h10]
  <;> ring

theorem root_derivative_eq5 (z : Vec 11) (h9 : z 9 ≠ 0) (h10 : z 10 ≠ 0) :
    ContactPoly.derivEval (spinP z 144) (z 10) =
    100000*((z 10)^22*rootExpr5.eval z + 22*(z 10)^21*rootExpr3.eval z) := by
  norm_num [rootExpr5,rootExpr3,RExpr.eval,RExpr.eval_pow,
    ContactPoly.derivEval,ContactPoly.eval,evaluateCoeffs,shortSpinZero,
    spinP,spinExprs,spinIntX,crossingInt,coefficientExprs,RExpr.scale,List.replicate_succ]
  field_simp [h9,h10]
  <;> ring

theorem root_moment_eq0 (z : Vec 11) :
    rootExpr6.eval z = algIntegral z (fun y _ => y^2) - 1/4 := by
  norm_num [rootExpr6,RExpr.eval,RExpr.eval_pow,algIntegral,algEnergy,algMass,Fin.sum_univ_succ]
  <;> ring

theorem root_moment_eq1 (z : Vec 11) :
    rootExpr7.eval z = algIntegral z (fun y _ => y^4) - 1/6 := by
  norm_num [rootExpr7,RExpr.eval,RExpr.eval_pow,algIntegral,algEnergy,algMass,Fin.sum_univ_succ]
  <;> ring

theorem root_moment_eq2 (z : Vec 11) :
    rootExpr8.eval z = algIntegral z (fun y _ => y^6) - 1/8 := by
  norm_num [rootExpr8,RExpr.eval,RExpr.eval_pow,algIntegral,algEnergy,algMass,Fin.sum_univ_succ]
  <;> ring

theorem root_slope_eq (z : Vec 11) :
    rootExpr9.eval z = (algIntegral z G-2)/100 := by
  norm_num [rootExpr9,RExpr.eval,RExpr.eval_pow,algIntegral,algEnergy,algMass,algX,
    algSpin,Fin.sum_univ_succ,G,slopeKernel]
  <;> ring

theorem root_crossing_eq (z : Vec 11) (h9 : z 9 ≠ 0) (h10 : z 10 ≠ 0) :
    rootExpr10.eval z = algIntegral z crossingKernel/(10:ℝ)^80 := by
  norm_num [rootExpr10,RExpr.eval,RExpr.eval_pow,algIntegral,algEnergy,algMass,algX,
    algSpin,Fin.sum_univ_succ,crossingKernel,crossing_expansion,crossingPoly]
  field_simp [h9,h10]
  <;> ring

theorem root_contact_conditions (z : Vec 11)
    (hz : InBox (centeredBox rootCenterQ rootRadiusQ) z) (hf : rootF z = 0) :
    ContactConditions z := by
  obtain ⟨h4,h5,h6,h7,h8,h9,h10,h11⟩ := root_box_coordinates z hz
  have h9n : z 9 ≠ 0 := by linarith
  have h10n : z 10 ≠ 0 := by linarith
  have hf0 : rootExpr0.eval z = 0 := congrFun hf (0:Fin 11)
  have hf1 : rootExpr1.eval z = 0 := congrFun hf (1:Fin 11)
  have hf2 : rootExpr2.eval z = 0 := congrFun hf (2:Fin 11)
  have hf3 : rootExpr3.eval z = 0 := congrFun hf (3:Fin 11)
  have hf4 : rootExpr4.eval z = 0 := congrFun hf (4:Fin 11)
  have hf5 : rootExpr5.eval z = 0 := congrFun hf (5:Fin 11)
  have hf6 : rootExpr6.eval z = 0 := congrFun hf (6:Fin 11)
  have hf7 : rootExpr7.eval z = 0 := congrFun hf (7:Fin 11)
  have hf8 : rootExpr8.eval z = 0 := congrFun hf (8:Fin 11)
  have hf9 : rootExpr9.eval z = 0 := congrFun hf (9:Fin 11)
  have hf10 : rootExpr10.eval z = 0 := congrFun hf (10:Fin 11)
  refine ⟨?_,?_,?_,h9,h10,h11,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold algebraicWeights
    exact div_pos h4 (by positivity)
  · intro i
    fin_cases i
    · simpa [algMass] using h5
    · simpa [algMass] using h6
    · simpa [algMass] using h7
    · simpa [algMass] using h8
  · intro i
    fin_cases i <;> norm_num [algEnergy] <;> (try constructor) <;> linarith
  · intro i
    fin_cases i
    · rw [root_contact_eq0 z h9n h10n] at hf0
      norm_num [algEnergy,algX,algSpin]
      linarith only [hf0]
    · rw [root_contact_eq1 z h9n h10n] at hf1
      norm_num [algEnergy,algX,algSpin]
      linarith only [hf1]
    · rw [root_contact_eq2 z h9n h10n] at hf2
      norm_num [algEnergy,algX,algSpin]
      linarith only [hf2]
    · rw [root_contact_eq3 z h9n h10n] at hf3
      norm_num [algEnergy,algX,algSpin]
      linarith only [hf3]
  · rw [root_derivative_eq4 z h9n h10n,hf4,hf2]
    ring
  · rw [root_derivative_eq5 z h9n h10n,hf5,hf3]
    ring
  · rw [root_moment_eq0] at hf6
    linarith
  · rw [root_moment_eq1] at hf7
    linarith
  · rw [root_moment_eq2] at hf8
    linarith
  · rw [root_slope_eq] at hf9
    linarith
  · rw [root_crossing_eq z h9n h10n] at hf10
    exact (div_eq_zero_iff.mp hf10).resolve_right (by positivity)

#print axioms root_box_coordinates
#print axioms root_contact_eq0
#print axioms root_contact_eq1
#print axioms root_contact_eq2
#print axioms root_contact_eq3
#print axioms root_derivative_eq4
#print axioms root_derivative_eq5
#print axioms root_moment_eq0
#print axioms root_moment_eq1
#print axioms root_moment_eq2
#print axioms root_slope_eq
#print axioms root_crossing_eq
#print axioms root_contact_conditions
end
end PC225
