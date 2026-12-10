import ModelCore
import ContactSign

namespace PC225
noncomputable section
open MeasureTheory
open scoped BigOperators

theorem alg_spin_even (i : Fin 4) : Even (algSpin i) := by
  fin_cases i <;> decide

def algPoint (z : Vec 11) (h : ContactConditions z) (i : Fin 4) : ModelPoint :=
  ⟨(algEnergy z i,algSpin i), (h.energy_range i).1, (h.energy_range i).2,
    alg_spin_even i⟩

def algMeasure (z : Vec 11) (h : ContactConditions z) : Measure ModelPoint :=
  ∑ i : Fin 4, ENNReal.ofReal (algMass z i) • Measure.dirac (algPoint z h i)

theorem alg_integrable (z : Vec 11) (h : ContactConditions z)
    (f : ModelPoint → ℝ) : Integrable f (algMeasure z h) := by
  unfold algMeasure
  apply integrable_finsetSum_measure.mpr
  intro i _
  exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem alg_integral (z : Vec 11) (h : ContactConditions z) (f : ModelPoint → ℝ) :
    (∫ x, f x ∂algMeasure z h) = ∑ i : Fin 4, algMass z i*f (algPoint z h i) := by
  unfold algMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (h.masses_pos i).le]
    rfl
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem alg_feasible (z : Vec 11) (h : ContactConditions z) :
    Feasible (algMeasure z h) := by
  refine ⟨alg_integrable z h _,alg_integrable z h _,alg_integrable z h _,
    alg_integrable z h _,alg_integrable z h _,alg_integrable z h _,?_,?_,?_,?_,?_⟩
  · rw [alg_integral]; exact h.energy0
  · rw [alg_integral]; exact h.energy1
  · rw [alg_integral]; exact h.energy2
  · rw [alg_integral]; exact h.slope
  · rw [alg_integral]; exact h.crossing.le

theorem algIntegral_add (z : Vec 11) (f g : ℝ → ℝ → ℝ) :
    algIntegral z (fun y X => f y X+g y X) = algIntegral z f+algIntegral z g := by
  simp [algIntegral,mul_add,Finset.sum_add_distrib]

theorem algIntegral_sub (z : Vec 11) (f g : ℝ → ℝ → ℝ) :
    algIntegral z (fun y X => f y X-g y X) = algIntegral z f-algIntegral z g := by
  simp [algIntegral,mul_sub,Finset.sum_sub_distrib]

theorem algIntegral_scale (z : Vec 11) (a : ℝ) (f : ℝ → ℝ → ℝ) :
    algIntegral z (fun y X => a*f y X) = a*algIntegral z f := by
  unfold algIntegral
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem alg_objective (z : Vec 11) (h : ContactConditions z) :
    objective (algMeasure z h) = bound (algebraicWeights z) := by
  have hzero : algIntegral z (residual (algebraicWeights z)) = 0 := by
    unfold algIntegral
    simp only [h.residual_zero,mul_zero,Finset.sum_const_zero]
  have hr : algIntegral z (residual (algebraicWeights z)) =
      algIntegral z K - (algebraicWeights z).l0*algIntegral z (fun y _ => y^2) -
      (algebraicWeights z).l1*algIntegral z (fun y _ => y^4) -
      (algebraicWeights z).l2*algIntegral z (fun y _ => y^6) -
      (algebraicWeights z).eta*algIntegral z G +
      (algebraicWeights z).beta*algIntegral z crossingKernel := by
    norm_num [algIntegral,residual,Fin.sum_univ_succ]
    <;> ring
  rw [hr,h.energy0,h.energy1,h.energy2,h.slope,h.crossing] at hzero
  unfold objective
  rw [alg_integral]
  change 1/50+algIntegral z K = bound (algebraicWeights z)
  unfold bound
  linarith

def CertifiedContact (z : Vec 11) : Prop :=
  (∀ j : Fin 128, ∀ y : ℝ, 1/100 ≤ y → y ≤ 1 →
      0 < ContactPoly.eval (evaluateCoeffs (contactExprs (2*j.val)) z) y) ∧
  (∀ i : Fin 3, ∀ y : ℝ, 1/100 ≤ y → y ≤ 1 →
      0 < ContactPoly.eval (evaluateCoeffs (tailExprs i) z) y)

theorem model_residual (z : Vec 11) (h : ContactConditions z)
    (hc : CertifiedContact z) (p : ModelPoint) :
    0 ≤ residual (algebraicWeights z) p.val.1 (pointX p) ∧
    (residual (algebraicWeights z) p.val.1 (pointX p)=0 ↔
      IsContact z p.val.2 p.val.1) :=
  residual_characterization z h hc.1 hc.2 p.val.1 p.property.1
    p.property.2.1 p.val.2 p.property.2.2

theorem alg_global_minimum (z : Vec 11) (h : ContactConditions z)
    (hc : CertifiedContact z) :
    optimum = bound (algebraicWeights z) ∧
    Feasible (algMeasure z h) ∧ objective (algMeasure z h) = optimum := by
  have hlow : ∀ μ : Measure ModelPoint, Feasible μ →
      bound (algebraicWeights z) ≤ objective μ := fun μ hμ =>
    model_weak_duality μ hμ _ h.beta_pos.le (fun p => (model_residual z h hc p).1)
  have hv : bound (algebraicWeights z) ∈ feasibleValues :=
    ⟨algMeasure z h,alg_feasible z h,alg_objective z h⟩
  have hvl : ∀ v ∈ feasibleValues, bound (algebraicWeights z) ≤ v := by
    intro v hv
    obtain ⟨μ,hμ,rfl⟩ := hv
    exact hlow μ hμ
  have hb : BddBelow feasibleValues := ⟨bound (algebraicWeights z),hvl⟩
  have he : optimum=bound (algebraicWeights z) :=
    le_antisymm (csInf_le hb hv) (le_csInf feasibleValues_nonempty hvl)
  exact ⟨he,alg_feasible z h,(alg_objective z h).trans he.symm⟩

-- Every optimum is concentrated on the four contact points. The
-- moment matrix then proves uniqueness of its weights.
theorem optimal_contact_ae (z : Vec 11) (h : ContactConditions z)
    (hc : CertifiedContact z) (μ : Measure ModelPoint) (hm : Feasible μ)
    (hopt : objective μ=bound (algebraicWeights z)) :
    ∀ᵐ p ∂μ, IsContact z p.val.2 p.val.1 := by
  let w := algebraicWeights z
  let R : ModelPoint → ℝ := fun p => residual w p.val.1 (pointX p)
  have hR : ∀ p, 0 ≤ R p := fun p => (model_residual z h hc p).1
  have a0 : Integrable (fun p => w.l0*m0 p) μ := hm.m0_int.const_mul _
  have a1 : Integrable (fun p => w.l1*m1 p) μ := hm.m1_int.const_mul _
  have a2 : Integrable (fun p => w.l2*m2 p) μ := hm.m2_int.const_mul _
  have ag : Integrable (fun p => w.eta*gval p) μ := hm.g_int.const_mul _
  have at' : Integrable (fun p => w.beta*tval p) μ := hm.t_int.const_mul _
  have hi : Integrable R μ := ((((hm.k_int.sub a0).sub a1).sub a2).sub ag).add at'
  have heq := integral_add ((((hm.k_int.sub a0).sub a1).sub a2).sub ag) at'
  have eg := integral_sub (((hm.k_int.sub a0).sub a1).sub a2) ag
  have e2 := integral_sub ((hm.k_int.sub a0).sub a1) a2
  have e1 := integral_sub (hm.k_int.sub a0) a1
  have e0 := integral_sub hm.k_int a0
  simp only [Pi.sub_apply,Pi.add_apply] at heq eg e2 e1 e0
  rw [eg,e2,e1,e0] at heq
  simp only [integral_const_mul] at heq
  rw [hm.m0_eq,hm.m1_eq,hm.m2_eq,hm.g_eq] at heq
  have heq' : (∫ p, R p ∂μ) =
    (∫ p, kval p ∂μ)-w.l0*(1/4)-w.l1*(1/6)-w.l2*(1/8)-w.eta*2+
      w.beta*(∫ p, tval p ∂μ) := heq
  have hn : 0 ≤ ∫ p, R p ∂μ := integral_nonneg hR
  have hb : 0 ≤ w.beta := h.beta_pos.le
  have ht := mul_nonpos_of_nonneg_of_nonpos hb hm.t_le
  have hv : 1/50 + (∫ p, kval p ∂μ) = bound w := hopt
  unfold bound at hv
  have hz : (∫ p, R p ∂μ)=0 := by linarith
  have ha := (integral_eq_zero_iff_of_nonneg hR hi).mp hz
  filter_upwards [ha] with p hp
  exact (model_residual z h hc p).2.mp hp

#print axioms alg_integrable
#print axioms alg_integral
#print axioms alg_feasible
#print axioms alg_objective
#print axioms alg_global_minimum
#print axioms optimal_contact_ae
end
end PC225
