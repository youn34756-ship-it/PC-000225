import PrimalCore

/-! The complete fixed moment model as positive measures on the
specified energy interval and the unbounded nonnegative even spins.
No finite-support restriction is imposed on an arbitrary feasible measure. -/
namespace PC225
noncomputable section
open MeasureTheory
open scoped BigOperators

abbrev ModelPoint := {p : ℝ × ℕ // (1/100 : ℝ) ≤ p.1 ∧ p.1 ≤ 1 ∧ Even p.2}

def pointX (p : ModelPoint) : ℝ := (p.val.2 : ℝ)*((p.val.2 : ℝ)+1)
def m0 (p : ModelPoint) : ℝ := p.val.1^2
def m1 (p : ModelPoint) : ℝ := p.val.1^4
def m2 (p : ModelPoint) : ℝ := p.val.1^6
def gval (p : ModelPoint) : ℝ := G p.val.1 (pointX p)
def tval (p : ModelPoint) : ℝ := crossingKernel p.val.1 (pointX p)
def kval (p : ModelPoint) : ℝ := K p.val.1 (pointX p)

structure Feasible (μ : Measure ModelPoint) : Prop where
  k_int : Integrable kval μ
  g_int : Integrable gval μ
  t_int : Integrable tval μ
  m0_int : Integrable m0 μ
  m1_int : Integrable m1 μ
  m2_int : Integrable m2 μ
  m0_eq : (∫ x, m0 x ∂μ) = 1/4
  m1_eq : (∫ x, m1 x ∂μ) = 1/6
  m2_eq : (∫ x, m2 x ∂μ) = 1/8
  g_eq : (∫ x, gval x ∂μ) = 2
  t_le : (∫ x, tval x ∂μ) ≤ 0

def objective (μ : Measure ModelPoint) : ℝ := 1/50 + ∫ x, kval x ∂μ

theorem model_weak_duality (μ : Measure ModelPoint) (h : Feasible μ)
    (w : DualWeights) (hβ : 0 ≤ w.beta)
    (hR : ∀ p : ModelPoint, 0 ≤ residual w p.val.1 (pointX p)) :
    bound w ≤ objective μ := by
  exact moment_weak_duality μ kval gval tval m0 m1 m2 w
    h.k_int h.g_int h.t_int h.m0_int h.m1_int h.m2_int
    h.m0_eq h.m1_eq h.m2_eq h.g_eq h.t_le hβ
    (Filter.Eventually.of_forall hR)

theorem model_attainment (μ : Measure ModelPoint) (h : Feasible μ)
    (w : DualWeights) (hT : (∫ x, tval x ∂μ) = 0)
    (hR : ∀ᵐ p ∂μ, residual w p.val.1 (pointX p) = 0) :
    objective μ = bound w := by
  exact moment_attainment μ kval gval tval m0 m1 m2 w
    h.k_int h.g_int h.t_int h.m0_int h.m1_int h.m2_int
    h.m0_eq h.m1_eq h.m2_eq h.g_eq hT hR

def atomPoint (i : Fin 5) : ModelPoint :=
  ⟨(atomEnergy i, atomSpin i), (atom_energy_range i).1,
    (atom_energy_range i).2, atom_spin_even i⟩

def primalMeasure : Measure ModelPoint :=
  ∑ i : Fin 5, ENNReal.ofReal (atomMass i) • Measure.dirac (atomPoint i)

theorem primal_integrable (f : ModelPoint → ℝ) : Integrable f primalMeasure := by
  unfold primalMeasure
  apply integrable_finsetSum_measure.mpr
  intro i _
  exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem primal_integral (f : ModelPoint → ℝ) :
    (∫ x, f x ∂primalMeasure) = ∑ i : Fin 5, atomMass i * f (atomPoint i) := by
  unfold primalMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (atom_mass_pos i).le]
    rfl
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem primal_feasible : Feasible primalMeasure := by
  refine ⟨primal_integrable _, primal_integrable _, primal_integrable _,
    primal_integrable _, primal_integrable _, primal_integrable _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [primal_integral]
    exact atom_energy_moments.1
  · rw [primal_integral]
    exact atom_energy_moments.2.1
  · rw [primal_integral]
    exact atom_energy_moments.2.2
  · rw [primal_integral]
    exact atom_slope_moment
  · rw [primal_integral]
    exact le_of_eq atom_crossing_moment

theorem primal_objective : objective primalMeasure = primalUpper := by
  unfold objective
  rw [primal_integral]
  exact atom_objective_exact

def feasibleValues : Set ℝ :=
  { v | ∃ μ : Measure ModelPoint, Feasible μ ∧ objective μ = v }

def optimum : ℝ := sInf feasibleValues

theorem feasibleValues_nonempty : feasibleValues.Nonempty :=
  ⟨primalUpper, primalMeasure, primal_feasible, primal_objective⟩

-- The lower-bound assumption is precisely pointwise dual feasibility.
-- The concrete verified certificate will supply it in the final module.
theorem model_infimum_bracket (w : DualWeights) (hβ : 0 ≤ w.beta)
    (hR : ∀ p : ModelPoint, 0 ≤ residual w p.val.1 (pointX p)) :
    bound w ≤ optimum ∧ optimum ≤ primalUpper := by
  have hlow : ∀ v ∈ feasibleValues, bound w ≤ v := by
    intro v hv
    obtain ⟨μ,hμ,rfl⟩ := hv
    exact model_weak_duality μ hμ w hβ hR
  have hbdd : BddBelow feasibleValues := ⟨bound w, hlow⟩
  exact ⟨le_csInf feasibleValues_nonempty hlow,
    csInf_le hbdd ⟨primalMeasure,primal_feasible,primal_objective⟩⟩

#print axioms model_weak_duality
#print axioms model_attainment
#print axioms primal_integrable
#print axioms primal_integral
#print axioms primal_feasible
#print axioms primal_objective
#print axioms feasibleValues_nonempty
#print axioms model_infimum_bracket
end
end PC225
