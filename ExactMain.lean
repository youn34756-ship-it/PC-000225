import ExactUniqueness
import RootMain
import ExactContactData

/-! Final unconditional theorem for the exact fixed PC-225 moment model.
The algebraic root is selected only after the kernel has proved its
existence. All sign certificates and the moment-matrix determinant are
proved, not assumed. -/
namespace PC225
noncomputable section

def exactRoot : Vec 11 := Classical.choose pc225_algebraic_root.exists

theorem exactRoot_spec :
    exactRoot ∈ Metric.closedBall rootCenter rootRadius ∧ rootF exactRoot=0 :=
  Classical.choose_spec pc225_algebraic_root.exists

theorem exactRoot_inBox : InBox (centeredBox rootCenterQ rootRadiusQ) exactRoot :=
  (inBox_iff_closedBall rootCenterQ rootRadiusQ (by norm_num [rootRadiusQ]) exactRoot).2
    exactRoot_spec.1

def exactConditions : ContactConditions exactRoot :=
  root_contact_conditions exactRoot exactRoot_inBox exactRoot_spec.2

theorem exactContactCertificate : CertifiedContact exactRoot :=
  ⟨fun j y hl hr => finite_contact_positive j exactRoot exactRoot_inBox y hl hr,
    fun i y hl hr => tail_contact_positive i exactRoot exactRoot_inBox y hl hr⟩

def exactMeasure : MeasureTheory.Measure ModelPoint := algMeasure exactRoot exactConditions

def exactValue : ℝ := bound (algebraicWeights exactRoot)

theorem pc225_exact_optimum :
    optimum=exactValue ∧ Feasible exactMeasure ∧ objective exactMeasure=exactValue := by
  have h := alg_global_minimum exactRoot exactConditions exactContactCertificate
  exact ⟨h.1,h.2.1,h.2.2.trans h.1⟩

theorem pc225_unique_optimizer (μ : MeasureTheory.Measure ModelPoint)
    (hμ : Feasible μ) (hopt : objective μ=optimum) : μ=exactMeasure :=
  alg_optimizer_unique exactRoot exactConditions exactRoot_inBox exactContactCertificate μ hμ hopt

theorem pc225_optimum_enclosure :
    -(1046256118372028664490805067342394157732246295:ℝ)/10^40 ≤ optimum ∧
    optimum ≤ -(1046256118372028664490805067342394157732246294:ℝ)/10^40 := by
  rw [pc225_exact_optimum.1]
  have h0 := exactRoot_inBox 0
  have h1 := exactRoot_inBox 1
  have h2 := exactRoot_inBox 2
  have h3 := exactRoot_inBox 3
  norm_num [centeredBox,QInterval.Contains,rootCenterQ,rootRadiusQ] at h0 h1 h2 h3
  unfold exactValue bound algebraicWeights
  constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

#print axioms pc225_exact_optimum
#print axioms pc225_unique_optimizer
#print axioms pc225_optimum_enclosure
end
end PC225
