import Core

namespace PC225
noncomputable section
open scoped BigOperators

-- Expanded crossing polynomial, derived from the original Legendre sum.
def crossingPoly (X : ℝ) : ℝ :=
    (-17419996691274971327843480371200000 : ℝ)*(X)^1 +
    (7240158381760856632145939005440000 : ℝ)*(X)^2 +
    (-1165230504045729145778553225216000 : ℝ)*(X)^3 +
    (98744169606572630590424933990400 : ℝ)*(X)^4 +
    (-5057890443571830128531142082560 : ℝ)*(X)^5 +
    (169789394421425807905664434176 : ℝ)*(X)^6 +
    (-3936722868526781835855249408 : ℝ)*(X)^7 +
    (65313102602164528778093568 : ℝ)*(X)^8 +
    (-794030023624618300594176 : ℝ)*(X)^9 +
    (7181274224209138527744 : ℝ)*(X)^10 +
    (-48694964162269501440 : ℝ)*(X)^11 +
    (247775245086429056 : ℝ)*(X)^12 +
    (-939700137539328 : ℝ)*(X)^13 +
    (2612997458688 : ℝ)*(X)^14 +
    (-5165822912 : ℝ)*(X)^15 +
    (6866436 : ℝ)*(X)^16 +
    (-5496 : ℝ)*(X)^17 +
    (2 : ℝ)*(X)^18

theorem crossing_expansion (X : ℝ) : N18 X = crossingPoly X := by
  unfold N18 ell crossingPoly
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]
  <;> ring

def energyA (w : DualWeights) (y : ℝ) : ℝ :=
  4*y^20 + (193/1250 + 6*w.eta/25)*y^23
    + (-1801/5000 - 12*w.eta/25 - w.l0)*y^24
    + (-1107/1250 - 27*w.eta/25)*y^25
    + (719/500 + 36*w.eta/25 - w.l1)*y^26
    - 12/25*y^27 + (42/125-w.l2)*y^28

def energyB (w : DualWeights) (y : ℝ) : ℝ :=
  (193/625 + 12*w.eta/25)*y^23 - 81/1250*y^24
    + (-369/625-18*w.eta/25)*y^25 + 16/125*y^26 - 24/125*y^27

def energyC (y : ℝ) : ℝ :=
  7/2500*y^22 - 81/5000*y^24 + 2/125*y^26

theorem energy_expansion (w : DualWeights) (y X : ℝ) (hy : y ≠ 0) :
    clearedResidual w y X =
      energyA w y + energyB w y * X + energyC y * X^2 + w.beta * N18 X := by
  unfold clearedResidual energyA energyB energyC K U G W slopeKernel curvatureKernel
  norm_num
  field_simp [hy]
  <;> ring

-- A general degree-n Bernstein positivity lemma on the unit interval.
def bernsteinValue (n : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), c i * (Nat.choose n i : ℝ) * t^i * (1-t)^(n-i)

theorem bernstein_nonneg (n : ℕ) (c : ℕ → ℝ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : ∀ i < n+1, 0 ≤ c i) : 0 ≤ bernsteinValue n c t := by
  unfold bernsteinValue
  apply Finset.sum_nonneg
  intro i hi
  have hci := hc i (Finset.mem_range.mp hi)
  exact mul_nonneg (mul_nonneg (mul_nonneg hci (Nat.cast_nonneg _))
    (pow_nonneg ht0 _)) (pow_nonneg (sub_nonneg.mpr ht1) _)

-- The unbounded spin tail is treated by exact shifted coefficients.
def tailHigh (z : ℝ) : ℝ :=
    (2952387711604749805127295218199654893810358296684191966349702062215266304000 : ℝ)*(z)^3 +
    (168671505197127352539800085146738064279394415172954114042723982383513600 : ℝ)*(z)^4 +
    (7195098239892209817776349021942667179133964621996820237715541852160 : ℝ)*(z)^5 +
    (237501150957023291633260333363889701239864998707970876234694656 : ℝ)*(z)^6 +
    (6202770685383893471177000075242095901645671088283374338048 : ℝ)*(z)^7 +
    (129934696825453260964834880393394632648851382281479168 : ℝ)*(z)^8 +
    (2199476134439417726229061168372186511187771467776 : ℝ)*(z)^9 +
    (30157705920226024898106012326252281867513344 : ℝ)*(z)^10 +
    (334142759364358256774506929367900661760 : ℝ)*(z)^11 +
    (2969512871732872481388205687967616 : ℝ)*(z)^12 +
    (20879946720446265318058576128 : ℝ)*(z)^13 +
    (113607641310684271135488 : ℝ)*(z)^14 +
    (461543220878773312 : ℝ)*(z)^15 +
    (1318407491076 : ℝ)*(z)^16 +
    (2363016 : ℝ)*(z)^17 +
    (2 : ℝ)*(z)^18

theorem crossing_tail_expansion (X : ℝ) :
    crossingPoly X =
      (1023225874264009377528516570960591251794209669021067687145335300392583002794754048000000 : ℝ) +
      (280595915664509944608266013480447033690516832347901107129596635831911416070144000000 : ℝ)*(X-65792) +
      (36336032873655038233343521237785532424502117626429401712289143556928343900160000 : ℝ)*(X-65792)^2 + tailHigh (X-65792) := by
  unfold crossingPoly tailHigh
  ring

theorem tailHigh_nonneg (z : ℝ) (hz : 0 ≤ z) : 0 ≤ tailHigh z := by
  unfold tailHigh
  positivity

theorem spin_tail_nonneg (a b c β X : ℝ) (hβ : 0 ≤ β) (hX : 65792 ≤ X)
    (h0 : 0 ≤ a + b*65792 + c*65792^2 + β*(1023225874264009377528516570960591251794209669021067687145335300392583002794754048000000 : ℝ))
    (h1 : 0 ≤ b + 2*c*65792 + β*(280595915664509944608266013480447033690516832347901107129596635831911416070144000000 : ℝ))
    (h2 : 0 ≤ c + β*(36336032873655038233343521237785532424502117626429401712289143556928343900160000 : ℝ)) :
    0 ≤ a + b*X + c*X^2 + β*crossingPoly X := by
  rw [crossing_tail_expansion]
  have hz : 0 ≤ X-65792 := sub_nonneg.mpr hX
  have hh := tailHigh_nonneg (X-65792) hz
  calc
    0 ≤ (a+b*65792+c*65792^2+β*(1023225874264009377528516570960591251794209669021067687145335300392583002794754048000000 : ℝ))
        + (b+2*c*65792+β*(280595915664509944608266013480447033690516832347901107129596635831911416070144000000 : ℝ))*(X-65792)
        + (c+β*(36336032873655038233343521237785532424502117626429401712289143556928343900160000 : ℝ))*(X-65792)^2
        + β*tailHigh (X-65792) :=
      add_nonneg (add_nonneg (add_nonneg h0 (mul_nonneg h1 hz))
        (mul_nonneg h2 (sq_nonneg _))) (mul_nonneg hβ hh)
    _ = _ := by ring

theorem high_spin_X (J : ℕ) (hJ : 256 ≤ J) :
    (65792 : ℝ) ≤ (J : ℝ)*((J : ℝ)+1) := by
  have h : (256 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  calc
    (65792 : ℝ) = 256*257 := by norm_num
    _ ≤ (J : ℝ)*((J : ℝ)+1) := by
      exact mul_le_mul h (by linarith) (by norm_num) (by linarith)

#print axioms crossing_expansion
#print axioms energy_expansion
#print axioms bernstein_nonneg
#print axioms crossing_tail_expansion
#print axioms tailHigh_nonneg
#print axioms spin_tail_nonneg
#print axioms high_spin_X
end
end PC225
