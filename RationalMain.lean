import ModelCore
import RationalDual

namespace PC225
noncomputable section
open MeasureTheory

theorem certified_model_lower (μ : Measure ModelPoint) (h : Feasible μ) :
    bound certifiedWeights ≤ objective μ := by
  apply model_weak_duality μ h certifiedWeights certified_beta_nonneg
  intro p
  exact certified_residual_all p.val.1 p.property.1 p.property.2.1 p.val.2 p.property.2.2

theorem certified_infimum_bracket :
    bound certifiedWeights ≤ optimum ∧ optimum ≤ primalUpper := by
  apply model_infimum_bracket certifiedWeights certified_beta_nonneg
  intro p
  exact certified_residual_all p.val.1 p.property.1 p.property.2.1 p.val.2 p.property.2.2

-- The integer optimum is closed by a feasible witness and a universal
-- lower bound on the actual measure space, not on a finite truncation.
theorem pc225_integer_optimum :
    (-104626 : ℝ) ≤ optimum ∧ optimum < -104625 := by
  exact ⟨le_trans certified_score_interval.1 certified_infimum_bracket.1,
    lt_of_le_of_lt certified_infimum_bracket.2 atom_upper_integer⟩

theorem pc225_certified_rational_lower (μ : Measure ModelPoint) (h : Feasible μ) :
    -(3138768355116085993473165202026793 : ℝ)/30000000000000000000000000000
      ≤ objective μ := by
  rw [← certified_bound_exact]
  exact certified_model_lower μ h

#print axioms certified_model_lower
#print axioms certified_infimum_bracket
#print axioms pc225_integer_optimum
#print axioms pc225_certified_rational_lower
end
end PC225
