import PrimalCore

namespace PC225
noncomputable section
open scoped BigOperators

def rawBernstein (c : Fin 29 → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin 29, c i * t^(i.val) * (1-t)^(28-i.val)

theorem rawBernstein_nonneg (c : Fin 29 → ℝ) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ rawBernstein c t := by
  unfold rawBernstein
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (mul_nonneg (hc i) (pow_nonneg h0 _))
    (pow_nonneg (sub_nonneg.mpr h1) _)

theorem rawBernstein_add (f g : Fin 29 → ℝ) (t : ℝ) :
    rawBernstein (fun i => f i + g i) t = rawBernstein f t + rawBernstein g t := by
  simp only [rawBernstein, add_mul, Finset.sum_add_distrib]

theorem rawBernstein_mul (f : Fin 29 → ℝ) (x t : ℝ) :
    rawBernstein (fun i => f i * x) t = rawBernstein f t * x := by
  unfold rawBernstein
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem rawBernstein_quad (a b c d : Fin 29 → ℤ) (X N t : ℝ) :
    rawBernstein (fun i => (a i : ℝ) + (b i : ℝ)*X +
      (c i : ℝ)*X^2 + (d i : ℝ)*N) t =
      rawBernstein (fun i => (a i : ℝ)) t +
      rawBernstein (fun i => (b i : ℝ)) t * X +
      rawBernstein (fun i => (c i : ℝ)) t * X^2 +
      rawBernstein (fun i => (d i : ℝ)) t * N := by
  simp only [rawBernstein_add, rawBernstein_mul]

def crossingInt (X : ℤ) : ℤ :=
  -17419996691274971327843480371200000*X^1 +
    7240158381760856632145939005440000*X^2 -
    1165230504045729145778553225216000*X^3 +
    98744169606572630590424933990400*X^4 -
    5057890443571830128531142082560*X^5 +
    169789394421425807905664434176*X^6 -
    3936722868526781835855249408*X^7 +
    65313102602164528778093568*X^8 -
    794030023624618300594176*X^9 +
    7181274224209138527744*X^10 -
    48694964162269501440*X^11 +
    247775245086429056*X^12 -
    939700137539328*X^13 +
    2612997458688*X^14 -
    5165822912*X^15 +
    6866436*X^16 -
    5496*X^17 + 2*X^18

theorem crossingInt_cast (X : ℤ) : (crossingInt X : ℝ) = crossingPoly (X : ℝ) := by
  unfold crossingInt crossingPoly
  push_cast
  ring

def finiteSpinX (j : Fin 128) : ℤ :=
  (2*(j.val : ℤ))*(2*(j.val : ℤ)+1)

def tailN0 : ℤ :=
  1023225874264009377528516570960591251794209669021067687145335300392583002794754048000000
def tailN1 : ℤ :=
  280595915664509944608266013480447033690516832347901107129596635831911416070144000000
def tailN2 : ℤ :=
  36336032873655038233343521237785532424502117626429401712289143556928343900160000

def finiteRowOK (a b c d : ℤ) : Prop :=
  ∀ j : Fin 128, 0 ≤ a + b*finiteSpinX j + c*(finiteSpinX j)^2 +
    d*crossingInt (finiteSpinX j)

def tailRowOK (a b c d : ℤ) : Prop :=
  0 ≤ d ∧
  0 ≤ a+b*65792+c*65792^2+d*tailN0 ∧
  0 ≤ b+2*c*65792+d*tailN1 ∧
  0 ≤ c+d*tailN2

instance (a b c d : ℤ) : Decidable (finiteRowOK a b c d) := by
  unfold finiteRowOK
  infer_instance

instance (a b c d : ℤ) : Decidable (tailRowOK a b c d) := by
  unfold tailRowOK
  infer_instance

theorem row_finite_real (a b c d : ℤ) (hf : finiteRowOK a b c d) (j : Fin 128) :
    0 ≤ (a : ℝ) + (b : ℝ)*(finiteSpinX j : ℝ) +
      (c : ℝ)*(finiteSpinX j : ℝ)^2 + (d : ℝ)*crossingPoly (finiteSpinX j : ℝ) := by
  rw [← crossingInt_cast]
  exact_mod_cast hf j

theorem row_tail_real (a b c d : ℤ) (ht : tailRowOK a b c d) (X : ℝ)
    (hX : 65792 ≤ X) :
    0 ≤ (a : ℝ) + (b : ℝ)*X + (c : ℝ)*X^2 + (d : ℝ)*crossingPoly X := by
  rcases ht with ⟨hd,h0,h1,h2⟩
  apply spin_tail_nonneg _ _ _ _ _ (by exact_mod_cast hd) hX
  · unfold tailN0 at h0
    exact_mod_cast h0
  · unfold tailN1 at h1
    exact_mod_cast h1
  · unfold tailN2 at h2
    exact_mod_cast h2

theorem row_all_spins (a b c d : ℤ) (hf : finiteRowOK a b c d)
    (ht : tailRowOK a b c d) (J : ℕ) (he : Even J) :
    let X := (J : ℝ)*((J : ℝ)+1)
    0 ≤ (a : ℝ)+(b : ℝ)*X+(c : ℝ)*X^2+(d : ℝ)*crossingPoly X := by
  dsimp
  by_cases hj : 256 ≤ J
  · exact row_tail_real a b c d ht _ (high_spin_X J hj)
  · obtain ⟨k,hk⟩ := he
    have hk' : k < 128 := by omega
    let i : Fin 128 := ⟨k,hk'⟩
    have hx : (finiteSpinX i : ℝ) = (J : ℝ)*((J : ℝ)+1) := by
      unfold finiteSpinX
      push_cast
      dsimp [i]
      rw [hk]
      push_cast
      ring
    simpa only [hx] using row_finite_real a b c d hf i

-- Each interval carries four arrays of integer coefficients with one
-- positive scale. The four identities are checked in Lean, not assumed
-- for the concrete certificate.
theorem segment_nonneg (a b c d : Fin 29 → ℤ)
    (D l r y : ℝ) (hD : 0 < D) (hlr : l < r) (hl : l ≤ y) (hr : y ≤ r)
    (hy : y ≠ 0)
    (hA : ∀ t : ℝ, D * energyA certifiedWeights (l+(r-l)*t) =
      rawBernstein (fun i => (a i : ℝ)) t)
    (hB : ∀ t : ℝ, D * energyB certifiedWeights (l+(r-l)*t) =
      rawBernstein (fun i => (b i : ℝ)) t)
    (hC : ∀ t : ℝ, D * energyC (l+(r-l)*t) =
      rawBernstein (fun i => (c i : ℝ)) t)
    (hBeta : ∀ t : ℝ, D * certifiedWeights.beta =
      rawBernstein (fun i => (d i : ℝ)) t)
    (hf : ∀ i, finiteRowOK (a i) (b i) (c i) (d i))
    (ht : ∀ i, tailRowOK (a i) (b i) (c i) (d i))
    (J : ℕ) (he : Even J) :
    0 ≤ clearedResidual certifiedWeights y ((J : ℝ)*((J : ℝ)+1)) := by
  let t := (y-l)/(r-l)
  let X := (J : ℝ)*((J : ℝ)+1)
  have hden : 0 < r-l := sub_pos.mpr hlr
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hden.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have hy' : l+(r-l)*t = y := by
    dsimp [t]
    field_simp [ne_of_gt hden]
    <;> ring
  have hrow : ∀ i : Fin 29, 0 ≤ (a i : ℝ)+(b i : ℝ)*X+
      (c i : ℝ)*X^2+(d i : ℝ)*crossingPoly X :=
    fun i => row_all_spins _ _ _ _ (hf i) (ht i) J he
  have hp := rawBernstein_nonneg _ t ht0 ht1 hrow
  rw [rawBernstein_quad, ← hA t, ← hB t, ← hC t, ← hBeta t, hy'] at hp
  change 0 ≤ clearedResidual certifiedWeights y X
  rw [energy_expansion _ _ _ hy, crossing_expansion]
  apply nonneg_of_mul_nonneg_right _ hD
  calc
    0 ≤ D*energyA certifiedWeights y + D*energyB certifiedWeights y*X +
      D*energyC y*X^2 + D*certifiedWeights.beta*crossingPoly X := hp
    _ = _ := by ring

#print axioms rawBernstein_nonneg
#print axioms rawBernstein_add
#print axioms rawBernstein_mul
#print axioms rawBernstein_quad
#print axioms crossingInt_cast
#print axioms row_finite_real
#print axioms row_tail_real
#print axioms row_all_spins
#print axioms segment_nonneg
end
end PC225
