import SlopeCore

/-! Assembly of a rational Banach certificate from sound two-point
interval slopes and a checked rational inverse matrix. -/
namespace PC225
noncomputable section
open scoped BigOperators NNReal

def matVec {n : ℕ} (A : Fin n → Fin n → ℚ) (v : Vec n) : Vec n :=
  fun i => ∑ j, (A i j : ℝ)*v j

theorem matVec_zero {n : ℕ} (A : Fin n → Fin n → ℚ) :
    matVec A 0 = 0 := by
  funext i
  simp [matVec]

theorem matVec_left_inv {n : ℕ} (A B : Fin n → Fin n → ℚ)
    (h : ∀ i j, ∑ k, B i k * A k j = if i=j then 1 else 0)
    (v : Vec n) : matVec B (matVec A v) = v := by
  have hreal (i j : Fin n) :
      (∑ k, (B i k : ℝ)*(A k j : ℝ)) = if i=j then 1 else 0 := by
    have hq := h i j
    by_cases hij : i=j
    · simp only [hij,if_pos] at hq ⊢
      exact_mod_cast hq
    · simp only [hij,if_neg] at hq ⊢
      exact_mod_cast hq
  funext i
  calc
    matVec B (matVec A v) i =
      ∑ k, ∑ j, ((B i k : ℝ)*(A k j : ℝ))*v j := by
        unfold matVec
        simp_rw [Finset.mul_sum,mul_assoc]
    _ = ∑ j, (∑ k, (B i k : ℝ)*(A k j : ℝ))*v j := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
    _ = v i := by
        simp [hreal,ite_mul,eq_comm]

theorem matVec_zero_iff {n : ℕ} (A B : Fin n → Fin n → ℚ)
    (h : ∀ i j, ∑ k, B i k * A k j = if i=j then 1 else 0)
    (v : Vec n) : matVec A v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have hi := matVec_left_inv A B h v
    rw [hv,matVec_zero] at hi
    exact hi.symm
  · rintro rfl
    exact matVec_zero A

namespace RExpr
variable {n : ℕ}

def sumExpr : (m : ℕ) → (Fin m → RExpr n) → RExpr n
  | 0, _ => lit 0
  | m+1, f => add (f 0) (sumExpr m (fun i => f i.succ))

theorem eval_sumExpr (m : ℕ) (f : Fin m → RExpr n) (x : Vec n) :
    (sumExpr m f).eval x = ∑ i, (f i).eval x := by
  induction m with
  | zero => simp [sumExpr,eval]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [sumExpr,eval,ih]

def stepExpr (A : Fin n → Fin n → ℚ) (f : Fin n → RExpr n) (i : Fin n) :
    RExpr n :=
  add (var i) (neg (sumExpr n (fun j => mul (lit (A i j)) (f j))))

theorem eval_stepExpr (A : Fin n → Fin n → ℚ) (f : Fin n → RExpr n)
    (x : Vec n) (i : Fin n) :
    (stepExpr A f i).eval x = x i - matVec A (fun j => (f j).eval x) i := by
  simp [stepExpr,eval,eval_sumExpr,matVec,sub_eq_add_neg]

end RExpr

def centeredBox {n : ℕ} (c : Fin n → ℚ) (r : ℚ) (i : Fin n) : QInterval :=
  ⟨c i-r,c i+r⟩

def realCenter {n : ℕ} (c : Fin n → ℚ) : Vec n := fun i => (c i : ℝ)

theorem inBox_iff_closedBall {n : ℕ} (c : Fin n → ℚ) (r : ℚ) (hr : 0 ≤ r)
    (x : Vec n) :
    InBox (centeredBox c r) x ↔ x ∈ Metric.closedBall (realCenter c) (r:ℝ) := by
  have hr' : (0:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  rw [Metric.mem_closedBall,dist_pi_le_iff hr']
  unfold InBox centeredBox QInterval.Contains realCenter
  constructor
  · intro h i
    specialize h i
    push_cast at h
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [h.1,h.2]
  · intro h i
    specialize h i
    rw [Real.dist_eq,abs_le] at h
    push_cast
    exact ⟨by linarith [h.1],by linarith [h.2]⟩

def stepBounds {n : ℕ} (c : Fin n → ℚ) (r : ℚ)
    (A : Fin n → Fin n → ℚ) (f : Fin n → RExpr n) (i : Fin n) : SlopeBounds n :=
  (RExpr.stepExpr A f i).enclose (centeredBox c r)

def slopeRowNorm {n : ℕ} (a : SlopeBounds n) : ℚ :=
  ∑ j, (a.slope j).absBound

def correctionBound {n : ℕ} (c : Fin n → ℚ)
    (A : Fin n → Fin n → ℚ) (f : Fin n → RExpr n) (i : Fin n) : QInterval :=
  ((stepBounds c 0 A f i).range).add (QInterval.lit (-c i))

theorem root_certificate {n : ℕ} (f : Fin n → RExpr n)
    (A B : Fin n → Fin n → ℚ) (c : Fin n → ℚ) (r : ℚ)
    (hr : 0 ≤ r)
    (hInv : ∀ i j, ∑ k, B i k*A k j = if i=j then 1 else 0)
    (hGood : ∀ i, (stepBounds c r A f i).good = true)
    (hGoodCenter : ∀ i, (stepBounds c 0 A f i).good = true)
    (hSlope : ∀ i, slopeRowNorm (stepBounds c r A f i) ≤ 1/2)
    (hCorrection : ∀ i, (correctionBound c A f i).absBound ≤ r/2) :
    ∃! x, x ∈ Metric.closedBall (realCenter c) (r:ℝ) ∧
      (fun i => (f i).eval x) = 0 := by
  let F : Vec n → Vec n := fun x i => (f i).eval x
  let cr := realCenter c
  have hr' : (0:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  apply root_of_banach F (matVec A) cr (r:ℝ) (1/2:ℝ≥0)
    hr' (by norm_num) (matVec_zero_iff A B hInv)
  · have hpos : 0 ≤ (1-(↑(1/2:ℝ≥0):ℝ))*(r:ℝ) := by
      norm_num
      positivity
    apply (dist_pi_le_iff hpos).2
    intro i
    have hcen : InBox (centeredBox c 0) cr :=
      (inBox_iff_closedBall c 0 le_rfl cr).2 (by simp [cr])
    have hs := (RExpr.enclose_sound (centeredBox c 0)
      (RExpr.stepExpr A f i) (hGoodCenter i)).1 cr hcen
    have hcorr := QInterval.add_contains hs (QInterval.lit_contains (-c i))
    have habs := QInterval.abs_le_absBound hcorr
    have hq : ((correctionBound c A f i).absBound:ℝ) ≤ (r:ℝ)/2 := by
      exact_mod_cast hCorrection i
    have habs' : |(cr - matVec A (F cr)) i - cr i| ≤ (r:ℝ)/2 := by
      have hle := habs.trans hq
      simpa [RExpr.eval_stepExpr,F,cr,realCenter,sub_eq_add_neg,correctionBound,stepBounds] using hle
    have hEq : (cr - matVec A (F cr)) i - cr i = -matVec A (F cr) i := by
      simp only [Pi.sub_apply]
      ring
    rw [hEq,abs_neg] at habs'
    rw [Real.dist_eq,hEq,abs_neg]
    norm_num
    linarith
  · intro x hx y hy
    apply vector_lipschitz_of_coordinates _ (1/2:ℝ≥0) x y
    intro i
    have hx' := (inBox_iff_closedBall c r hr x).2 hx
    have hy' := (inBox_iff_closedBall c r hr y).2 hy
    have hs := RExpr.enclose_sound (centeredBox c r)
      (RExpr.stepExpr A f i) (hGood i)
    have h := SlopeBounds.sound_lipschitz hs x y hx' hy'
    have hrow : (∑ j, (((stepBounds c r A f i).slope j).absBound : ℝ)) ≤ (1/2:ℝ) := by
      have hq := hSlope i
      unfold slopeRowNorm at hq
      have hq' : ((∑ j, ((stepBounds c r A f i).slope j).absBound : ℚ) : ℝ) ≤ ((1/2 : ℚ) : ℝ) := Rat.cast_le.mpr hq
      push_cast at hq'
      exact hq'
    have hle := h.trans (mul_le_mul_of_nonneg_right hrow dist_nonneg)
    simpa [RExpr.eval_stepExpr,F,stepBounds] using hle

#print axioms matVec_zero
#print axioms matVec_left_inv
#print axioms matVec_zero_iff
#print axioms RExpr.eval_sumExpr
#print axioms RExpr.eval_stepExpr
#print axioms inBox_iff_closedBall
#print axioms root_certificate
end
end PC225
