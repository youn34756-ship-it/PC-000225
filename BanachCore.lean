import Mathlib

/-! Banach certificate soundness for the algebraic optimum. These general
lemmas reduce root existence to concrete rational bounds. The concrete
eleven-dimensional root certificate must be supplied separately. -/
namespace PC225
noncomputable section
open Set
open scoped NNReal

abbrev Vec (n : ℕ) := Fin n → ℝ

theorem root_of_banach {n : ℕ} (F A : Vec n → Vec n)
    (c : Vec n) (r : ℝ) (q : ℝ≥0)
    (hr : 0 ≤ r) (hq : q < 1)
    (hA : ∀ v, A v = 0 ↔ v = 0)
    (hc : dist (c - A (F c)) c ≤ (1-(q:ℝ))*r)
    (hL : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
      dist (x-A (F x)) (y-A (F y)) ≤ (q:ℝ)*dist x y) :
    ∃! x, x ∈ Metric.closedBall c r ∧ F x = 0 := by
  let T : Vec n → Vec n := fun x => x-A (F x)
  let B := Metric.closedBall c r
  have hcB : c ∈ B := Metric.mem_closedBall_self hr
  have hMaps : MapsTo T B B := by
    intro x hx
    change dist (T x) c ≤ r
    have hx' : dist x c ≤ r := hx
    calc
      dist (T x) c ≤ dist (T x) (T c) + dist (T c) c := dist_triangle _ _ _
      _ ≤ (q:ℝ)*dist x c + (1-(q:ℝ))*r :=
        add_le_add (hL x hx c hcB) hc
      _ ≤ (q:ℝ)*r + (1-(q:ℝ))*r :=
        add_le_add_right (mul_le_mul_of_nonneg_left hx' q.coe_nonneg) _
      _ = r := by ring
  have hC : ContractingWith q (hMaps.restrict T B B) := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    exact hL x.val x.property y.val y.property
  obtain ⟨x,hx,hfix,_,_⟩ :=
    ContractingWith.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) hMaps hC hcB
      (edist_ne_top _ _)
  have hzero (x : Vec n) (hx : T x = x) : F x = 0 := by
    apply (hA (F x)).mp
    have hx' : x - A (F x) = x := hx
    exact sub_eq_self.mp hx'
  have hfix' : T x = x := hfix
  refine ⟨x, ⟨hx, hzero x hfix'⟩, ?_⟩
  intro y hy
  have hyfix : T y = y := by
    change y-A (F y) = y
    rw [(hA (F y)).2 hy.2, sub_zero]
  have hd := hL y hy.1 x hx
  change dist (T y) (T x) ≤ (q:ℝ)*dist y x at hd
  rw [hyfix,hfix'] at hd
  have hq' : (q:ℝ) < 1 := by exact_mod_cast hq
  apply dist_eq_zero.mp
  by_contra hn
  have hp : 0 < dist y x := lt_of_le_of_ne dist_nonneg (Ne.symm hn)
  have hlt : (q:ℝ)*dist y x < dist y x := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hq' hp
  exact (not_lt_of_ge hd) hlt

-- A map with a uniform coordinate Lipschitz bound contracts in the
-- supremum metric used by finite real vectors.
theorem vector_lipschitz_of_coordinates {n : ℕ}
    (T : Vec n → Vec n) (q : ℝ≥0) (x y : Vec n)
    (h : ∀ i, |T x i-T y i| ≤ (q:ℝ)*dist x y) :
    dist (T x) (T y) ≤ (q:ℝ)*dist x y := by
  apply (dist_pi_le_iff (mul_nonneg q.coe_nonneg dist_nonneg)).2
  intro i
  simpa only [Real.dist_eq] using h i

#print axioms root_of_banach
#print axioms vector_lipschitz_of_coordinates
end
end PC225
