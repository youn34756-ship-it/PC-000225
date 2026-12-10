import Mathlib

/-! Directed rational interval arithmetic. Operations use a fixed
decimal grid, with soundness proved over the reals; no floating-point
arithmetic or external proof oracle is used. -/
namespace PC225
noncomputable section

structure QInterval where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace QInterval

def Contains (a : QInterval) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

def grid : ℚ := 10^85

theorem grid_pos : 0 < grid := by norm_num [grid]

def down (q : ℚ) : ℚ := (⌊q*grid⌋ : ℚ)/grid
def up (q : ℚ) : ℚ := (⌈q*grid⌉ : ℚ)/grid

theorem down_le (q : ℚ) : down q ≤ q := by
  unfold down
  exact (div_le_iff₀ grid_pos).2 (Int.floor_le _)

theorem le_up (q : ℚ) : q ≤ up q := by
  unfold up
  exact (le_div_iff₀ grid_pos).2 (Int.le_ceil _)

def hull (l h : ℚ) : QInterval := ⟨down l, up h⟩
def lit (q : ℚ) : QInterval := hull q q
def add (a b : QInterval) : QInterval := hull (a.lo+b.lo) (a.hi+b.hi)
def neg (a : QInterval) : QInterval := ⟨-a.hi,-a.lo⟩
def mulLo (a b : QInterval) : ℚ :=
  min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
def mulHi (a b : QInterval) : ℚ :=
  max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
def mul (a b : QInterval) : QInterval := hull (mulLo a b) (mulHi a b)
def inv (a : QInterval) : QInterval := hull (1/a.hi) (1/a.lo)
def absBound (a : QInterval) : ℚ := max |a.lo| |a.hi|

theorem hull_contains {l h : ℚ} {x : ℝ} (hl : (l:ℝ) ≤ x) (hh : x ≤ (h:ℝ)) :
    (hull l h).Contains x := by
  exact ⟨(show (down l:ℝ) ≤ (l:ℝ) by exact_mod_cast down_le l).trans hl,
    hh.trans (show (h:ℝ) ≤ (up h:ℝ) by exact_mod_cast le_up h)⟩

theorem lit_contains (q : ℚ) : (lit q).Contains (q:ℝ) :=
  hull_contains le_rfl le_rfl

theorem add_contains {a b : QInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.add b).Contains (x+y) := by
  apply hull_contains
  · push_cast
    exact add_le_add hx.1 hy.1
  · push_cast
    exact add_le_add hx.2 hy.2

theorem neg_contains {a : QInterval} {x : ℝ} (hx : a.Contains x) :
    a.neg.Contains (-x) := by
  unfold Contains neg
  push_cast
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

-- A linear function stays between any common lower and upper bounds
-- of its values at the two endpoints.
theorem linear_bounds {l u x k L U : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (hL0 : L ≤ l*k) (hL1 : L ≤ u*k)
    (hU0 : l*k ≤ U) (hU1 : u*k ≤ U) :
    L ≤ x*k ∧ x*k ≤ U := by
  by_cases hk : 0 ≤ k
  · exact ⟨hL0.trans (mul_le_mul_of_nonneg_right hl hk),
      (mul_le_mul_of_nonneg_right hu hk).trans hU1⟩
  · have hk' : k ≤ 0 := le_of_lt (lt_of_not_ge hk)
    exact ⟨hL1.trans (mul_le_mul_of_nonpos_right hu hk'),
      (mul_le_mul_of_nonpos_right hl hk').trans hU0⟩

theorem mul_contains {a b : QInterval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a.mul b).Contains (x*y) := by
  let L : ℝ := (mulLo a b : ℝ)
  let U : ℝ := (mulHi a b : ℝ)
  have hL00 : L ≤ (a.lo:ℝ)*(b.lo:ℝ) := by
    dsimp [L,mulLo]
    exact_mod_cast (min_le_left _ _).trans (min_le_left (a.lo*b.lo) (a.lo*b.hi))
  have hL01 : L ≤ (a.lo:ℝ)*(b.hi:ℝ) := by
    dsimp [L,mulLo]
    exact_mod_cast (min_le_left _ _).trans (min_le_right (a.lo*b.lo) (a.lo*b.hi))
  have hL10 : L ≤ (a.hi:ℝ)*(b.lo:ℝ) := by
    dsimp [L,mulLo]
    exact_mod_cast (min_le_right _ _).trans (min_le_left (a.hi*b.lo) (a.hi*b.hi))
  have hL11 : L ≤ (a.hi:ℝ)*(b.hi:ℝ) := by
    dsimp [L,mulLo]
    exact_mod_cast (min_le_right _ _).trans (min_le_right (a.hi*b.lo) (a.hi*b.hi))
  have hU00 : (a.lo:ℝ)*(b.lo:ℝ) ≤ U := by
    dsimp [U,mulHi]
    exact_mod_cast (le_max_left (a.lo*b.lo) (a.lo*b.hi)).trans (le_max_left _ _)
  have hU01 : (a.lo:ℝ)*(b.hi:ℝ) ≤ U := by
    dsimp [U,mulHi]
    exact_mod_cast (le_max_right (a.lo*b.lo) (a.lo*b.hi)).trans (le_max_left _ _)
  have hU10 : (a.hi:ℝ)*(b.lo:ℝ) ≤ U := by
    dsimp [U,mulHi]
    exact_mod_cast (le_max_left (a.hi*b.lo) (a.hi*b.hi)).trans (le_max_right _ _)
  have hU11 : (a.hi:ℝ)*(b.hi:ℝ) ≤ U := by
    dsimp [U,mulHi]
    exact_mod_cast (le_max_right (a.hi*b.lo) (a.hi*b.hi)).trans (le_max_right _ _)
  have hlo := linear_bounds hx.1 hx.2 hL00 hL10 hU00 hU10
  have hhi := linear_bounds hx.1 hx.2 hL01 hL11 hU01 hU11
  have h := linear_bounds hy.1 hy.2
    (by simpa only [mul_comm] using hlo.1)
    (by simpa only [mul_comm] using hhi.1)
    (by simpa only [mul_comm] using hlo.2)
    (by simpa only [mul_comm] using hhi.2)
  apply hull_contains
  · simpa only [mul_comm] using h.1
  · simpa only [mul_comm] using h.2

theorem inv_contains {a : QInterval} {x : ℝ}
    (ha : 0 < a.lo) (hx : a.Contains x) : a.inv.Contains x⁻¹ := by
  have h0 : (0:ℝ) < (a.lo:ℝ) := by exact_mod_cast ha
  have hx0 : 0 < x := h0.trans_le hx.1
  apply hull_contains
  · push_cast
    simpa only [one_div] using one_div_le_one_div_of_le hx0 hx.2
  · push_cast
    simpa only [one_div] using one_div_le_one_div_of_le h0 hx.1

theorem absBound_nonneg (a : QInterval) : 0 ≤ a.absBound :=
  (abs_nonneg a.lo).trans (le_max_left _ _)

theorem abs_le_absBound {a : QInterval} {x : ℝ} (h : a.Contains x) :
    |x| ≤ (a.absBound : ℝ) := by
  have hlo : |(a.lo:ℝ)| ≤ (a.absBound:ℝ) := by
    unfold absBound
    exact_mod_cast (le_max_left |a.lo| |a.hi|)
  have hhi : |(a.hi:ℝ)| ≤ (a.absBound:ℝ) := by
    unfold absBound
    exact_mod_cast (le_max_right |a.lo| |a.hi|)
  apply abs_le.mpr
  exact ⟨by linarith [neg_abs_le (a.lo:ℝ), h.1],
    by linarith [le_abs_self (a.hi:ℝ), h.2]⟩

end QInterval

#print axioms QInterval.down_le
#print axioms QInterval.le_up
#print axioms QInterval.hull_contains
#print axioms QInterval.lit_contains
#print axioms QInterval.add_contains
#print axioms QInterval.neg_contains
#print axioms QInterval.linear_bounds
#print axioms QInterval.mul_contains
#print axioms QInterval.inv_contains
#print axioms QInterval.absBound_nonneg
#print axioms QInterval.abs_le_absBound
end
end PC225
