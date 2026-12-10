import Mathlib

/-! PC-225: first-stage mathematical soundness lemmas.
The concrete algebraic root and polynomial certificates are not axioms:
their verification is a separate, unfinished formalization task. -/
namespace PC225
noncomputable section
open MeasureTheory
open scoped BigOperators

def slopeKernel (n : ℕ) (y X : ℝ) : ℝ :=
  let h : ℝ := 2 * (n : ℝ) + 1
  (1/200) * y^(2*n+1) * (h + 2*X - (h+1)*y)

def curvatureKernel (n : ℕ) (y X : ℝ) : ℝ :=
  let h : ℝ := 2 * (n : ℝ) + 1
  (1/20000) * y^(2*n) *
    (X*(X-2) + 2*h*X + h*(h-1)/2 -
      (h+1)*(h+2*X)*y + (h+1)*(h+2)*y^2/2)

def U (y X : ℝ) : ℝ := -8*slopeKernel 0 y X + 18*slopeKernel 1 y X
def G (y X : ℝ) : ℝ := -48*slopeKernel 0 y X + 72*slopeKernel 1 y X
def W (y X : ℝ) : ℝ :=
  112*curvatureKernel 0 y X - 648*curvatureKernel 1 y X + 640*curvatureKernel 2 y X
def K (y X : ℝ) : ℝ := 4/y^2 - 4*U y X + W y X/2

def ell (j : ℕ) (X : ℝ) : ℝ :=
  (∏ r ∈ Finset.range j, (X - (r : ℝ)*((r : ℝ)+1))) /
  (Nat.factorial j : ℝ)^2

def N18 (X : ℝ) : ℝ :=
  (Nat.factorial 18 : ℝ)^2 *
    ((∑ j ∈ Finset.range 19,
        (-1 : ℝ)^(18-j) * ((19 : ℝ)-(j : ℝ)) *
         ((22 : ℝ)-(j : ℝ))/2 * ell j X) -
      (X^2/2 - 22*X + 209))

def crossingKernel (y X : ℝ) : ℝ := N18 X / y^22

structure DualWeights where
  l0 : ℝ
  l1 : ℝ
  l2 : ℝ
  eta : ℝ
  beta : ℝ

def bound (w : DualWeights) : ℝ :=
  1/50 + w.l0/4 + w.l1/6 + w.l2/8 + 2*w.eta

def residual (w : DualWeights) (y X : ℝ) : ℝ :=
  K y X - w.l0*y^2 - w.l1*y^4 - w.l2*y^6 - w.eta*G y X +
    w.beta*crossingKernel y X

def clearedResidual (w : DualWeights) (y X : ℝ) : ℝ :=
  y^22 * (K y X - w.l0*y^2 - w.l1*y^4 - w.l2*y^6 - w.eta*G y X)
    + w.beta*N18 X

theorem cleared_eq (w : DualWeights) (y X : ℝ) (hy : 0 < y) :
    clearedResidual w y X = y^22 * residual w y X := by
  unfold clearedResidual residual crossingKernel
  field_simp [ne_of_gt hy]

theorem residual_nonneg (w : DualWeights) (y X : ℝ) (hy : 0 < y)
    (h : 0 ≤ clearedResidual w y X) : 0 ≤ residual w y X := by
  rw [cleared_eq w y X hy] at h
  exact nonneg_of_mul_nonneg_right h (pow_pos hy 22)

-- Abstract measure-theoretic weak duality. Integrability is exactly the
-- finite-moment requirement; no compactness or strong duality is presumed.
theorem moment_weak_duality {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (k g t m0 m1 m2 : Ω → ℝ) (w : DualWeights)
    (hk : Integrable k μ) (hg : Integrable g μ) (ht : Integrable t μ)
    (h0i : Integrable m0 μ) (h1i : Integrable m1 μ) (h2i : Integrable m2 μ)
    (h0 : (∫ x, m0 x ∂μ) = 1/4)
    (h1 : (∫ x, m1 x ∂μ) = 1/6)
    (h2 : (∫ x, m2 x ∂μ) = 1/8)
    (hG : (∫ x, g x ∂μ) = 2)
    (hT : (∫ x, t x ∂μ) ≤ 0)
    (hβ : 0 ≤ w.beta)
    (hR : ∀ᵐ x ∂μ, 0 ≤
      k x - w.l0*m0 x - w.l1*m1 x - w.l2*m2 x - w.eta*g x + w.beta*t x) :
    bound w ≤ 1/50 + ∫ x, k x ∂μ := by
  have a0 : Integrable (fun x => w.l0 * m0 x) μ := h0i.const_mul _
  have a1 : Integrable (fun x => w.l1 * m1 x) μ := h1i.const_mul _
  have a2 : Integrable (fun x => w.l2 * m2 x) μ := h2i.const_mul _
  have ag : Integrable (fun x => w.eta * g x) μ := hg.const_mul _
  have at' : Integrable (fun x => w.beta * t x) μ := ht.const_mul _
  have h := integral_nonneg_of_ae hR
  have heq := integral_add ((((hk.sub a0).sub a1).sub a2).sub ag) at'
  have eg := integral_sub (((hk.sub a0).sub a1).sub a2) ag
  have e2 := integral_sub ((hk.sub a0).sub a1) a2
  have e1 := integral_sub (hk.sub a0) a1
  have e0 := integral_sub hk a0
  simp only [Pi.sub_apply, Pi.add_apply] at heq eg e2 e1 e0
  rw [eg, e2, e1, e0] at heq
  simp only [integral_const_mul] at heq
  rw [heq] at h
  rw [h0, h1, h2, hG] at h
  have hb := mul_nonpos_of_nonneg_of_nonpos hβ hT
  unfold bound
  linarith

-- Attainment follows by exact complementary slackness. This lemma does
-- not assert existence of the four-atom root; that is a later obligation.
theorem moment_attainment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (k g t m0 m1 m2 : Ω → ℝ) (w : DualWeights)
    (hk : Integrable k μ) (hg : Integrable g μ) (ht : Integrable t μ)
    (h0i : Integrable m0 μ) (h1i : Integrable m1 μ) (h2i : Integrable m2 μ)
    (h0 : (∫ x, m0 x ∂μ) = 1/4)
    (h1 : (∫ x, m1 x ∂μ) = 1/6)
    (h2 : (∫ x, m2 x ∂μ) = 1/8)
    (hG : (∫ x, g x ∂μ) = 2)
    (hT : (∫ x, t x ∂μ) = 0)
    (hR : ∀ᵐ x ∂μ,
      k x - w.l0*m0 x - w.l1*m1 x - w.l2*m2 x - w.eta*g x + w.beta*t x = 0) :
    1/50 + ∫ x, k x ∂μ = bound w := by
  have a0 : Integrable (fun x => w.l0 * m0 x) μ := h0i.const_mul _
  have a1 : Integrable (fun x => w.l1 * m1 x) μ := h1i.const_mul _
  have a2 : Integrable (fun x => w.l2 * m2 x) μ := h2i.const_mul _
  have ag : Integrable (fun x => w.eta * g x) μ := hg.const_mul _
  have at' : Integrable (fun x => w.beta * t x) μ := ht.const_mul _
  have h : (∫ x, (k x - w.l0*m0 x - w.l1*m1 x - w.l2*m2 x -
      w.eta*g x + w.beta*t x) ∂μ) = 0 := by
    calc
      _ = ∫ _ : Ω, (0 : ℝ) ∂μ := integral_congr_ae hR
      _ = 0 := integral_zero _ _ 
  have heq := integral_add ((((hk.sub a0).sub a1).sub a2).sub ag) at'
  have eg := integral_sub (((hk.sub a0).sub a1).sub a2) ag
  have e2 := integral_sub ((hk.sub a0).sub a1) a2
  have e1 := integral_sub (hk.sub a0) a1
  have e0 := integral_sub hk a0
  simp only [Pi.sub_apply, Pi.add_apply] at heq eg e2 e1 e0
  rw [eg, e2, e1, e0] at heq
  simp only [integral_const_mul] at heq
  rw [heq] at h
  rw [h0, h1, h2, hG, hT] at h
  unfold bound
  linarith

def certifiedWeights : DualWeights := {
  l0 := 107486365130119884536743719059 / 2000000000000000000000000
  l1 := -605174980234220398297991191271 / 250000000000000000000000
  l2 := 22811436799658975744358263740017 / 10000000000000000000000000
  eta := 1227996743042750223253462402597 / 10000000000000000000000000000
  beta := 860347918214557764783737739017 /
    2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
}

theorem certified_beta_nonneg : 0 ≤ certifiedWeights.beta := by
  norm_num [certifiedWeights]

theorem certified_bound_exact :
    bound certifiedWeights =
    -(3138768355116085993473165202026793 : ℝ)/30000000000000000000000000000 := by
  norm_num [bound, certifiedWeights]

theorem certified_score_interval :
    (-104626 : ℝ) ≤ bound certifiedWeights ∧ bound certifiedWeights < -104625 := by
  rw [certified_bound_exact]
  norm_num

#print axioms cleared_eq
#print axioms residual_nonneg
#print axioms moment_weak_duality
#print axioms moment_attainment
#print axioms certified_beta_nonneg
#print axioms certified_bound_exact
#print axioms certified_score_interval
end
end PC225
