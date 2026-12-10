import RootCertificateCore
import RootData

namespace PC225
noncomputable section
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Ordinary kernel reduction checks exact rational matrix multiplication,
-- interval row norms and the center correction. No native_decide.

theorem inverse_row_0 : ∀ j : Fin 11,
    (∑ k, rootAInv 0 k * rootA k j) = if (0:Fin 11)=j then 1 else 0 := by decide +kernel

theorem contraction_row_0 :
    (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 0).good = true ∧
    slopeRowNorm (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 0) ≤ 1/2 := by decide +kernel

theorem correction_row_0 :
    (stepBounds rootCenterQ 0 rootA rootExpr 0).good = true ∧
    (correctionBound rootCenterQ rootA rootExpr 0).absBound ≤ rootRadiusQ/2 := by decide +kernel

theorem inverse_row_1 : ∀ j : Fin 11,
    (∑ k, rootAInv 1 k * rootA k j) = if (1:Fin 11)=j then 1 else 0 := by decide +kernel

theorem contraction_row_1 :
    (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 1).good = true ∧
    slopeRowNorm (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 1) ≤ 1/2 := by decide +kernel

theorem correction_row_1 :
    (stepBounds rootCenterQ 0 rootA rootExpr 1).good = true ∧
    (correctionBound rootCenterQ rootA rootExpr 1).absBound ≤ rootRadiusQ/2 := by decide +kernel

theorem inverse_row_2 : ∀ j : Fin 11,
    (∑ k, rootAInv 2 k * rootA k j) = if (2:Fin 11)=j then 1 else 0 := by decide +kernel

theorem contraction_row_2 :
    (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 2).good = true ∧
    slopeRowNorm (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 2) ≤ 1/2 := by decide +kernel

theorem correction_row_2 :
    (stepBounds rootCenterQ 0 rootA rootExpr 2).good = true ∧
    (correctionBound rootCenterQ rootA rootExpr 2).absBound ≤ rootRadiusQ/2 := by decide +kernel

theorem inverse_row_3 : ∀ j : Fin 11,
    (∑ k, rootAInv 3 k * rootA k j) = if (3:Fin 11)=j then 1 else 0 := by decide +kernel

theorem contraction_row_3 :
    (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 3).good = true ∧
    slopeRowNorm (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 3) ≤ 1/2 := by decide +kernel

theorem correction_row_3 :
    (stepBounds rootCenterQ 0 rootA rootExpr 3).good = true ∧
    (correctionBound rootCenterQ rootA rootExpr 3).absBound ≤ rootRadiusQ/2 := by decide +kernel

theorem inverse_row_4 : ∀ j : Fin 11,
    (∑ k, rootAInv 4 k * rootA k j) = if (4:Fin 11)=j then 1 else 0 := by decide +kernel

theorem contraction_row_4 :
    (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 4).good = true ∧
    slopeRowNorm (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 4) ≤ 1/2 := by decide +kernel

theorem correction_row_4 :
    (stepBounds rootCenterQ 0 rootA rootExpr 4).good = true ∧
    (correctionBound rootCenterQ rootA rootExpr 4).absBound ≤ rootRadiusQ/2 := by decide +kernel

theorem inverse_row_5 : ∀ j : Fin 11,
    (∑ k, rootAInv 5 k * rootA k j) = if (5:Fin 11)=j then 1 else 0 := by decide +kernel

theorem contraction_row_5 :
    (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 5).good = true ∧
    slopeRowNorm (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 5) ≤ 1/2 := by decide +kernel

theorem correction_row_5 :
    (stepBounds rootCenterQ 0 rootA rootExpr 5).good = true ∧
    (correctionBound rootCenterQ rootA rootExpr 5).absBound ≤ rootRadiusQ/2 := by decide +kernel

theorem inverse_row_6 : ∀ j : Fin 11,
    (∑ k, rootAInv 6 k * rootA k j) = if (6:Fin 11)=j then 1 else 0 := by decide +kernel

theorem contraction_row_6 :
    (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 6).good = true ∧
    slopeRowNorm (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 6) ≤ 1/2 := by decide +kernel

theorem correction_row_6 :
    (stepBounds rootCenterQ 0 rootA rootExpr 6).good = true ∧
    (correctionBound rootCenterQ rootA rootExpr 6).absBound ≤ rootRadiusQ/2 := by decide +kernel

theorem inverse_row_7 : ∀ j : Fin 11,
    (∑ k, rootAInv 7 k * rootA k j) = if (7:Fin 11)=j then 1 else 0 := by decide +kernel

theorem contraction_row_7 :
    (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 7).good = true ∧
    slopeRowNorm (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 7) ≤ 1/2 := by decide +kernel

theorem correction_row_7 :
    (stepBounds rootCenterQ 0 rootA rootExpr 7).good = true ∧
    (correctionBound rootCenterQ rootA rootExpr 7).absBound ≤ rootRadiusQ/2 := by decide +kernel

theorem inverse_row_8 : ∀ j : Fin 11,
    (∑ k, rootAInv 8 k * rootA k j) = if (8:Fin 11)=j then 1 else 0 := by decide +kernel

theorem contraction_row_8 :
    (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 8).good = true ∧
    slopeRowNorm (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 8) ≤ 1/2 := by decide +kernel

theorem correction_row_8 :
    (stepBounds rootCenterQ 0 rootA rootExpr 8).good = true ∧
    (correctionBound rootCenterQ rootA rootExpr 8).absBound ≤ rootRadiusQ/2 := by decide +kernel

theorem inverse_row_9 : ∀ j : Fin 11,
    (∑ k, rootAInv 9 k * rootA k j) = if (9:Fin 11)=j then 1 else 0 := by decide +kernel

theorem contraction_row_9 :
    (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 9).good = true ∧
    slopeRowNorm (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 9) ≤ 1/2 := by decide +kernel

theorem correction_row_9 :
    (stepBounds rootCenterQ 0 rootA rootExpr 9).good = true ∧
    (correctionBound rootCenterQ rootA rootExpr 9).absBound ≤ rootRadiusQ/2 := by decide +kernel

theorem inverse_row_10 : ∀ j : Fin 11,
    (∑ k, rootAInv 10 k * rootA k j) = if (10:Fin 11)=j then 1 else 0 := by decide +kernel

theorem contraction_row_10 :
    (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 10).good = true ∧
    slopeRowNorm (stepBounds rootCenterQ rootRadiusQ rootA rootExpr 10) ≤ 1/2 := by decide +kernel

theorem correction_row_10 :
    (stepBounds rootCenterQ 0 rootA rootExpr 10).good = true ∧
    (correctionBound rootCenterQ rootA rootExpr 10).absBound ≤ rootRadiusQ/2 := by decide +kernel

theorem root_inverse : ∀ i j : Fin 11,
    (∑ k, rootAInv i k * rootA k j) = if i=j then 1 else 0 := by
  intro i
  fin_cases i
  · exact inverse_row_0
  · exact inverse_row_1
  · exact inverse_row_2
  · exact inverse_row_3
  · exact inverse_row_4
  · exact inverse_row_5
  · exact inverse_row_6
  · exact inverse_row_7
  · exact inverse_row_8
  · exact inverse_row_9
  · exact inverse_row_10

theorem root_contraction : ∀ i : Fin 11,
    (stepBounds rootCenterQ rootRadiusQ rootA rootExpr i).good = true ∧
    slopeRowNorm (stepBounds rootCenterQ rootRadiusQ rootA rootExpr i) ≤ 1/2 := by
  intro i
  fin_cases i
  · exact contraction_row_0
  · exact contraction_row_1
  · exact contraction_row_2
  · exact contraction_row_3
  · exact contraction_row_4
  · exact contraction_row_5
  · exact contraction_row_6
  · exact contraction_row_7
  · exact contraction_row_8
  · exact contraction_row_9
  · exact contraction_row_10

theorem root_correction : ∀ i : Fin 11,
    (stepBounds rootCenterQ 0 rootA rootExpr i).good = true ∧
    (correctionBound rootCenterQ rootA rootExpr i).absBound ≤ rootRadiusQ/2 := by
  intro i
  fin_cases i
  · exact correction_row_0
  · exact correction_row_1
  · exact correction_row_2
  · exact correction_row_3
  · exact correction_row_4
  · exact correction_row_5
  · exact correction_row_6
  · exact correction_row_7
  · exact correction_row_8
  · exact correction_row_9
  · exact correction_row_10

theorem pc225_algebraic_root :
    ∃! z, z ∈ Metric.closedBall rootCenter rootRadius ∧ rootF z = 0 := by
  exact root_certificate rootExpr rootA rootAInv rootCenterQ rootRadiusQ
    (by norm_num [rootRadiusQ]) root_inverse
    (fun i => (root_contraction i).1)
    (fun i => (root_correction i).1)
    (fun i => (root_contraction i).2)
    (fun i => (root_correction i).2)

#print axioms root_inverse
#print axioms root_contraction
#print axioms root_correction
#print axioms pc225_algebraic_root
end
end PC225
