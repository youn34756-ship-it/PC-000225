import ExactMainCore

namespace PC225
noncomputable section
open MeasureTheory
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def momentMatrix (z : Vec 11) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ![(algEnergy z j)^2,(algEnergy z j)^4,(algEnergy z j)^6,
    G (algEnergy z j) (algX j)] i

def momentEntryExpr (i j : Fin 4) : RExpr 11 :=
  let y : RExpr 11 := ![RExpr.lit (1/100),RExpr.lit 1,RExpr.var 9,RExpr.var 10] j
  let X : ℚ := ![342,5852,0,20880] j
  ![y.pow 2,y.pow 4,y.pow 6,
    RExpr.add
      (RExpr.scale (-6/25) (RExpr.mul y
        (RExpr.add (RExpr.lit (1+2*X)) (RExpr.scale (-2) y))))
      (RExpr.scale (9/25) (RExpr.mul (y.pow 3)
        (RExpr.add (RExpr.lit (3+2*X)) (RExpr.scale (-4) y))))] i

theorem momentEntryExpr_eq (z : Vec 11) (i j : Fin 4) :
    (momentEntryExpr i j).eval z = momentMatrix z i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [momentEntryExpr,momentMatrix,algEnergy,algX,algSpin,RExpr.eval,RExpr.eval_pow,
      RExpr.scale,G,slopeKernel] <;> ring

def momentDetExpr : RExpr 11 :=
  RExpr.add (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 0) (momentEntryExpr 1 1)) (momentEntryExpr 2 2)) (momentEntryExpr 3 3))
    (RExpr.add (RExpr.neg (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 0) (momentEntryExpr 1 1)) (momentEntryExpr 2 3)) (momentEntryExpr 3 2)))
    (RExpr.add (RExpr.neg (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 0) (momentEntryExpr 1 2)) (momentEntryExpr 2 1)) (momentEntryExpr 3 3)))
    (RExpr.add (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 0) (momentEntryExpr 1 2)) (momentEntryExpr 2 3)) (momentEntryExpr 3 1))
    (RExpr.add (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 0) (momentEntryExpr 1 3)) (momentEntryExpr 2 1)) (momentEntryExpr 3 2))
    (RExpr.add (RExpr.neg (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 0) (momentEntryExpr 1 3)) (momentEntryExpr 2 2)) (momentEntryExpr 3 1)))
    (RExpr.add (RExpr.neg (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 1) (momentEntryExpr 1 0)) (momentEntryExpr 2 2)) (momentEntryExpr 3 3)))
    (RExpr.add (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 1) (momentEntryExpr 1 0)) (momentEntryExpr 2 3)) (momentEntryExpr 3 2))
    (RExpr.add (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 1) (momentEntryExpr 1 2)) (momentEntryExpr 2 0)) (momentEntryExpr 3 3))
    (RExpr.add (RExpr.neg (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 1) (momentEntryExpr 1 2)) (momentEntryExpr 2 3)) (momentEntryExpr 3 0)))
    (RExpr.add (RExpr.neg (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 1) (momentEntryExpr 1 3)) (momentEntryExpr 2 0)) (momentEntryExpr 3 2)))
    (RExpr.add (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 1) (momentEntryExpr 1 3)) (momentEntryExpr 2 2)) (momentEntryExpr 3 0))
    (RExpr.add (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 2) (momentEntryExpr 1 0)) (momentEntryExpr 2 1)) (momentEntryExpr 3 3))
    (RExpr.add (RExpr.neg (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 2) (momentEntryExpr 1 0)) (momentEntryExpr 2 3)) (momentEntryExpr 3 1)))
    (RExpr.add (RExpr.neg (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 2) (momentEntryExpr 1 1)) (momentEntryExpr 2 0)) (momentEntryExpr 3 3)))
    (RExpr.add (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 2) (momentEntryExpr 1 1)) (momentEntryExpr 2 3)) (momentEntryExpr 3 0))
    (RExpr.add (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 2) (momentEntryExpr 1 3)) (momentEntryExpr 2 0)) (momentEntryExpr 3 1))
    (RExpr.add (RExpr.neg (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 2) (momentEntryExpr 1 3)) (momentEntryExpr 2 1)) (momentEntryExpr 3 0)))
    (RExpr.add (RExpr.neg (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 3) (momentEntryExpr 1 0)) (momentEntryExpr 2 1)) (momentEntryExpr 3 2)))
    (RExpr.add (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 3) (momentEntryExpr 1 0)) (momentEntryExpr 2 2)) (momentEntryExpr 3 1))
    (RExpr.add (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 3) (momentEntryExpr 1 1)) (momentEntryExpr 2 0)) (momentEntryExpr 3 2))
    (RExpr.add (RExpr.neg (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 3) (momentEntryExpr 1 1)) (momentEntryExpr 2 2)) (momentEntryExpr 3 0)))
    (RExpr.add (RExpr.neg (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 3) (momentEntryExpr 1 2)) (momentEntryExpr 2 0)) (momentEntryExpr 3 1)))
    (RExpr.mul (RExpr.mul (RExpr.mul (momentEntryExpr 0 3) (momentEntryExpr 1 2)) (momentEntryExpr 2 1)) (momentEntryExpr 3 0))))))))))))))))))))))))

theorem momentDetExpr_eq (z : Vec 11) :
    momentDetExpr.eval z = (momentMatrix z).det := by
  simp only [momentDetExpr,RExpr.eval,momentEntryExpr_eq]
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,
    Matrix.submatrix_submatrix,Fin.succAbove] <;> ring

theorem moment_matrix_nonsingular (z : Vec 11)
    (hz : InBox (centeredBox rootCenterQ rootRadiusQ) z) :
    (momentMatrix z).det ≠ 0 := by
  have hcert : let b := momentDetExpr.enclose (centeredBox rootCenterQ rootRadiusQ)
    b.good=true ∧ (b.range.hi<0 ∨ 0<b.range.lo) := by decide +kernel
  have h := (RExpr.enclose_sound (centeredBox rootCenterQ rootRadiusQ) momentDetExpr hcert.1).1 z hz
  rw [momentDetExpr_eq] at h
  rcases hcert.2 with hneg|hpos
  · have hn : ((momentDetExpr.enclose (centeredBox rootCenterQ rootRadiusQ)).range.hi:ℝ)<0 := by exact_mod_cast hneg
    exact ne_of_lt (lt_of_le_of_lt h.2 hn)
  · have hp : 0<((momentDetExpr.enclose (centeredBox rootCenterQ rootRadiusQ)).range.lo:ℝ) := by exact_mod_cast hpos
    exact ne_of_gt (lt_of_lt_of_le hp h.1)

theorem algPoint_injective (z : Vec 11) (h : ContactConditions z) :
    Function.Injective (algPoint z h) := by
  intro i j hij
  have hs : algSpin i=algSpin j := congrArg (fun p : ModelPoint => p.val.2) hij
  fin_cases i <;> fin_cases j <;> simp [algSpin] at hs ⊢

theorem contact_iff_point (z : Vec 11) (h : ContactConditions z) (p : ModelPoint) :
    IsContact z p.val.2 p.val.1 ↔ ∃ i, p=algPoint z h i := by
  constructor
  · intro hp
    rcases hp with hp|hp|hp|hp
    · exact ⟨0,Subtype.ext (Prod.ext hp.2 hp.1)⟩
    · exact ⟨1,Subtype.ext (Prod.ext hp.2 hp.1)⟩
    · exact ⟨2,Subtype.ext (Prod.ext hp.2 hp.1)⟩
    · exact ⟨3,Subtype.ext (Prod.ext hp.2 hp.1)⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [IsContact,algPoint,algEnergy,algSpin]

theorem feasible_finite (μ : Measure ModelPoint) (h : Feasible μ) :
    IsFiniteMeasure μ := by
  have hi : Integrable (fun _ : ModelPoint => (1/10000:ℝ)) μ := by
    apply h.m0_int.mono' aestronglyMeasurable_const
    apply Filter.Eventually.of_forall
    intro p
    have hp : (1/100:ℝ) ≤ p.val.1 := p.property.1
    norm_num [Real.norm_eq_abs,m0]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ p.val.1+1/100 by linarith)]
  exact (integrable_const_iff_isFiniteMeasure (by norm_num : (1/10000:ℝ) ≠ 0)).mp hi

theorem supported_decomposition (z : Vec 11) (h : ContactConditions z)
    (μ : Measure ModelPoint) (ha : ∀ᵐ p ∂μ, IsContact z p.val.2 p.val.1) :
    μ = ∑ i : Fin 4, μ {algPoint z h i} • Measure.dirac (algPoint z h i) := by
  have hmem : ∀ᵐ p ∂μ, p ∈ ⋃ i : Fin 4, {algPoint z h i} := by
    filter_upwards [ha] with p hp
    obtain ⟨i,hi⟩ := (contact_iff_point z h p).mp hp
    exact Set.mem_iUnion.mpr ⟨i,by simpa using hi⟩
  have hdisj : Pairwise (fun i j : Fin 4 => Disjoint ({algPoint z h i}:Set ModelPoint) {algPoint z h j}) := by
    intro i j hij
    exact Set.disjoint_singleton.mpr (fun he => hij (algPoint_injective z h he))
  have he := Measure.restrict_eq_self_of_ae_mem hmem
  calc
    μ = μ.restrict (⋃ i : Fin 4, {algPoint z h i}) := he.symm
    _ = Measure.sum (fun i : Fin 4 => μ.restrict {algPoint z h i}) :=
      Measure.restrict_iUnion hdisj (fun _ => measurableSet_singleton _)
    _ = _ := by
      ext s hs
      rw [Measure.sum_apply _ hs,tsum_fintype]
      simp [Measure.restrict_singleton,Measure.finsetSum_apply,hs]

def supportedMass (z : Vec 11) (h : ContactConditions z) (μ : Measure ModelPoint) (i : Fin 4) : ℝ :=
  (μ {algPoint z h i}).toReal

theorem supported_integral (z : Vec 11) (h : ContactConditions z)
    (μ : Measure ModelPoint) (hm : Feasible μ)
    (ha : ∀ᵐ p ∂μ, IsContact z p.val.2 p.val.1) (f : ModelPoint → ℝ) :
    (∫ p, f p ∂μ) = ∑ i : Fin 4, supportedMass z h μ i * f (algPoint z h i) := by
  letI := feasible_finite μ hm
  conv_lhs => rw [supported_decomposition z h μ ha]
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure,integral_dirac]
    rfl
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure (measure_ne_top μ _)

theorem supported_weights_unique (z : Vec 11) (h : ContactConditions z)
    (hz : InBox (centeredBox rootCenterQ rootRadiusQ) z)
    (μ : Measure ModelPoint) (hm : Feasible μ)
    (ha : ∀ᵐ p ∂μ, IsContact z p.val.2 p.val.1) :
    supportedMass z h μ = algMass z := by
  have hinj : Function.Injective (momentMatrix z).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (moment_matrix_nonsingular z hz)))
  apply hinj
  funext i
  fin_cases i
  · have he := supported_integral z h μ hm ha m0
    rw [hm.m0_eq,←h.energy0] at he
    simpa [Matrix.mulVec,dotProduct,momentMatrix,algIntegral,m0,algPoint,mul_comm] using he.symm
  · have he := supported_integral z h μ hm ha m1
    rw [hm.m1_eq,←h.energy1] at he
    simpa [Matrix.mulVec,dotProduct,momentMatrix,algIntegral,m1,algPoint,mul_comm] using he.symm
  · have he := supported_integral z h μ hm ha m2
    rw [hm.m2_eq,←h.energy2] at he
    simpa [Matrix.mulVec,dotProduct,momentMatrix,algIntegral,m2,algPoint,mul_comm] using he.symm
  · have he := supported_integral z h μ hm ha gval
    rw [hm.g_eq,←h.slope] at he
    simpa [Matrix.mulVec,dotProduct,momentMatrix,algIntegral,gval,pointX,algPoint,algX,mul_comm] using he.symm

theorem alg_optimizer_unique (z : Vec 11) (h : ContactConditions z)
    (hz : InBox (centeredBox rootCenterQ rootRadiusQ) z)
    (hc : CertifiedContact z) (μ : Measure ModelPoint) (hm : Feasible μ)
    (ho : objective μ=optimum) : μ=algMeasure z h := by
  letI := feasible_finite μ hm
  have ha := optimal_contact_ae z h hc μ hm (ho.trans (alg_global_minimum z h hc).1)
  have hw := supported_weights_unique z h hz μ hm ha
  rw [supported_decomposition z h μ ha,algMeasure]
  apply Finset.sum_congr rfl
  intro i _
  have he : μ {algPoint z h i}=ENNReal.ofReal (algMass z i) := by
    rw [←congrFun hw i]
    exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  rw [he]

#print axioms momentEntryExpr_eq
#print axioms momentDetExpr_eq
#print axioms moment_matrix_nonsingular
#print axioms feasible_finite
#print axioms supported_decomposition
#print axioms supported_integral
#print axioms supported_weights_unique
#print axioms alg_optimizer_unique
end
end PC225
