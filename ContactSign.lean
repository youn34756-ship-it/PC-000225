import RootEquations
import ContactCertificate

namespace PC225
noncomputable section

def IsContact (z : Vec 11) (J : ℕ) (y : ℝ) : Prop :=
  (J=18 ∧ y=1/100) ∨ (J=76 ∧ y=1) ∨
  (J=0 ∧ y=z 9) ∨ (J=144 ∧ y=z 10)

theorem contact_spinP_zero (z : Vec 11) (h : ContactConditions z) (i : Fin 4) :
    ContactPoly.eval (spinP z (algSpin i)) (algEnergy z i) = 0 := by
  have hy : 0 < algEnergy z i := by linarith [(h.energy_range i).1]
  rw [spinP_identity _ _ _ hy.ne',cleared_eq _ _ _ hy]
  change (algEnergy z i)^22 * residual (algebraicWeights z) (algEnergy z i) (algX i) = 0
  rw [h.residual_zero i,mul_zero]

theorem zero_short_contact (z : Vec 11) (h : ContactConditions z) :
    ContactPoly.eval (evaluateCoeffs shortSpinZero z) (z 9) = 0 := by
  have hh := contact_spinP_zero z h 2
  change ContactPoly.eval (spinP z 0) (z 9) = 0 at hh
  rw [short_zero_identity] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (by linarith [h.inside9]))

theorem contact_factor_0 (z : Vec 11) (h : ContactConditions z) (y : ℝ) :
    ContactPoly.eval (spinP z 0) y =
      y^20 * (y-z 9)^2 * ContactPoly.eval (evaluateCoeffs (contactExprs 0) z) y := by
  rw [short_zero_identity,ContactPoly.factor_two _ y (z 9) (zero_short_contact z h) h.deriv0]
  have he : evaluateCoeffs (contactExprs 0) z =
      ContactPoly.quot (ContactPoly.quot (evaluateCoeffs shortSpinZero z) (z 9)) (z 9) := by
    simp [contactExprs,evaluateCoeffs,RExpr.eval_pQuot,RExpr.eval]
  rw [he]
  ring

theorem contact_factor_18 (z : Vec 11) (h : ContactConditions z) (y : ℝ) :
    ContactPoly.eval (spinP z 18) y =
      (y-1/100) * ContactPoly.eval (evaluateCoeffs (contactExprs 18) z) y := by
  have hz : ContactPoly.eval (spinP z 18) (1/100) = 0 := contact_spinP_zero z h 0
  rw [ContactPoly.factor_one _ y _ hz]
  have he : evaluateCoeffs (contactExprs 18) z =
      ContactPoly.quot (spinP z 18) (1/100) := by
    norm_num [contactExprs,evaluateCoeffs,spinP,RExpr.eval_pQuot,RExpr.eval]
  rw [he]

theorem contact_factor_76 (z : Vec 11) (h : ContactConditions z) (y : ℝ) :
    ContactPoly.eval (spinP z 76) y =
      (1-y) * ContactPoly.eval (evaluateCoeffs (contactExprs 76) z) y := by
  have hz : ContactPoly.eval (spinP z 76) 1 = 0 := contact_spinP_zero z h 1
  rw [ContactPoly.factor_one _ y _ hz]
  have he : evaluateCoeffs (contactExprs 76) z =
      (ContactPoly.quot (spinP z 76) 1).map Neg.neg := by
    change evaluateCoeffs ((RExpr.pQuot (spinExprs 76) (RExpr.lit 1)).map RExpr.neg) z = _
    rw [contact_neg_identity]
    unfold evaluateCoeffs spinP
    rw [RExpr.eval_pQuot]
    norm_num [RExpr.eval,evaluateCoeffs]
  rw [he,ContactPoly.eval_neg]
  ring

theorem contact_factor_144 (z : Vec 11) (h : ContactConditions z) (y : ℝ) :
    ContactPoly.eval (spinP z 144) y =
      (y-z 10)^2 * ContactPoly.eval (evaluateCoeffs (contactExprs 144) z) y := by
  have hz : ContactPoly.eval (spinP z 144) (z 10) = 0 := contact_spinP_zero z h 3
  rw [ContactPoly.factor_two _ y _ hz h.deriv144]
  have he : evaluateCoeffs (contactExprs 144) z =
      ContactPoly.quot (ContactPoly.quot (spinP z 144) (z 10)) (z 10) := by
    norm_num [contactExprs,evaluateCoeffs,spinP,RExpr.eval_pQuot,RExpr.eval]
  rw [he]

theorem product_sign_iff (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a*b ∧ (a*b=0 ↔ a=0) := by
  exact ⟨mul_nonneg ha hb.le, by rw [mul_eq_zero]; simp [hb.ne']⟩

theorem finite_cleared_characterization (z : Vec 11) (hc : ContactConditions z)
    (y : ℝ) (hl : 1/100 ≤ y) (hr : y ≤ 1) (J : ℕ)
    (hp : 0 < ContactPoly.eval (evaluateCoeffs (contactExprs J) z) y) :
    0 ≤ clearedResidual (algebraicWeights z) y ((J:ℝ)*((J:ℝ)+1)) ∧
      (clearedResidual (algebraicWeights z) y ((J:ℝ)*((J:ℝ)+1))=0 ↔ IsContact z J y) := by
  have hy : 0 < y := by linarith
  rw [←spinP_identity _ _ _ hy.ne']
  by_cases h0 : J=0
  · subst J
    rw [contact_factor_0 z hc]
    have hf := product_sign_iff (y^20*(y-z 9)^2) _ (mul_nonneg (pow_nonneg hy.le _) (sq_nonneg _)) hp
    refine ⟨hf.1,?_⟩
    rw [hf.2,mul_eq_zero]
    simp [IsContact,pow_ne_zero _ hy.ne',sub_eq_zero]
  by_cases h18 : J=18
  · subst J
    rw [contact_factor_18 z hc]
    have hf := product_sign_iff (y-1/100) _ (sub_nonneg.mpr hl) hp
    refine ⟨hf.1,?_⟩
    rw [hf.2]
    simp [IsContact,sub_eq_zero]
  by_cases h76 : J=76
  · subst J
    rw [contact_factor_76 z hc]
    have hf := product_sign_iff (1-y) _ (sub_nonneg.mpr hr) hp
    refine ⟨hf.1,?_⟩
    rw [hf.2]
    norm_num [IsContact]
    constructor <;> intro hh <;> linarith
  by_cases h144 : J=144
  · subst J
    rw [contact_factor_144 z hc]
    have hf := product_sign_iff ((y-z 10)^2) _ (sq_nonneg _) hp
    refine ⟨hf.1,?_⟩
    rw [hf.2]
    simp [IsContact,sub_eq_zero]
  · have he : contactExprs J = spinExprs J := by simp [contactExprs,h0,h18,h76,h144]
    rw [he] at hp
    exact ⟨hp.le,by simp [spinP,hp.ne',IsContact,h0,h18,h76,h144]⟩

-- These two hypotheses are instantiated by the generated certificate
-- blocks. They are not assumptions of the final theorem.
theorem residual_characterization (z : Vec 11) (hc : ContactConditions z)
    (hfin : ∀ j : Fin 128, ∀ y : ℝ, 1/100 ≤ y → y ≤ 1 →
      0 < ContactPoly.eval (evaluateCoeffs (contactExprs (2*j.val)) z) y)
    (htail : ∀ i : Fin 3, ∀ y : ℝ, 1/100 ≤ y → y ≤ 1 →
      0 < ContactPoly.eval (evaluateCoeffs (tailExprs i) z) y)
    (y : ℝ) (hl : 1/100 ≤ y) (hr : y ≤ 1) (J : ℕ) (he : Even J) :
    0 ≤ residual (algebraicWeights z) y ((J:ℝ)*((J:ℝ)+1)) ∧
      (residual (algebraicWeights z) y ((J:ℝ)*((J:ℝ)+1))=0 ↔ IsContact z J y) := by
  have hy : 0 < y := by linarith
  have hclear : 0 ≤ clearedResidual (algebraicWeights z) y ((J:ℝ)*((J:ℝ)+1)) ∧
      (clearedResidual (algebraicWeights z) y ((J:ℝ)*((J:ℝ)+1))=0 ↔ IsContact z J y) := by
    by_cases hj : 256 ≤ J
    · have hp := alg_tail_positive z y _ hy.ne' (high_spin_X J hj) hc.beta_pos.le
        (htail 0 y hl hr) (htail 1 y hl hr).le (htail 2 y hl hr).le
      have h0 : J≠0 := by omega
      have h18 : J≠18 := by omega
      have h76 : J≠76 := by omega
      have h144 : J≠144 := by omega
      exact ⟨hp.le,by simp [hp.ne',IsContact,h0,h18,h76,h144]⟩
    · obtain ⟨k,hk⟩ := he
      have hk' : k<128 := by omega
      have hJ : J=2*k := by omega
      have hp := hfin ⟨k,hk'⟩ y hl hr
      rw [←hJ] at hp
      exact finite_cleared_characterization z hc y hl hr J hp
  refine ⟨residual_nonneg _ _ _ hy hclear.1,?_⟩
  have heq := hclear.2
  rw [cleared_eq _ _ _ hy,mul_eq_zero] at heq
  simpa [pow_ne_zero _ hy.ne'] using heq

#print axioms contact_spinP_zero
#print axioms zero_short_contact
#print axioms contact_factor_0
#print axioms contact_factor_18
#print axioms contact_factor_76
#print axioms contact_factor_144
#print axioms finite_cleared_characterization
#print axioms residual_characterization
end
end PC225
