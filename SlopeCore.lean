import BanachCore
import IntervalCore

/-! Two-point interval slopes for rational expressions. This gives a
rigorous difference bound without differentiability assumptions:
f(x)-f(y) = sum_j s_j(x,y) (x_j-y_j), with each s_j enclosed.
Only positive-denominator inversions are needed for this model. -/
namespace PC225
noncomputable section
open scoped BigOperators

def InBox {n : ℕ} (B : Fin n → QInterval) (x : Vec n) : Prop :=
  ∀ j, (B j).Contains (x j)

structure SlopeBounds (n : ℕ) where
  range : QInterval
  slope : Fin n → QInterval
  good : Bool

namespace SlopeBounds
variable {n : ℕ}

def Sound (a : SlopeBounds n) (B : Fin n → QInterval) (f : Vec n → ℝ) : Prop :=
  (∀ x, InBox B x → a.range.Contains (f x)) ∧
  (∀ x y, InBox B x → InBox B y →
    ∃ s : Fin n → ℝ, (∀ j, (a.slope j).Contains (s j)) ∧
      f x-f y = ∑ j, s j*(x j-y j))

def lit (q : ℚ) : SlopeBounds n :=
  ⟨QInterval.lit q, fun _ => QInterval.lit 0, true⟩
def var (B : Fin n → QInterval) (i : Fin n) : SlopeBounds n :=
  ⟨B i, fun j => QInterval.lit (if j=i then 1 else 0), true⟩
def add (a b : SlopeBounds n) : SlopeBounds n :=
  ⟨a.range.add b.range, fun j => (a.slope j).add (b.slope j), a.good && b.good⟩
def neg (a : SlopeBounds n) : SlopeBounds n :=
  ⟨a.range.neg, fun j => (a.slope j).neg, a.good⟩
def mul (a b : SlopeBounds n) : SlopeBounds n :=
  ⟨a.range.mul b.range,
    fun j => (a.range.mul (b.slope j)).add (b.range.mul (a.slope j)),
    a.good && b.good⟩
def inv (a : SlopeBounds n) : SlopeBounds n :=
  ⟨a.range.inv, fun j => ((a.range.inv.mul a.range.inv).mul (a.slope j)).neg,
    a.good && decide (0 < a.range.lo)⟩

theorem sound_lit (B : Fin n → QInterval) (q : ℚ) :
    (lit q : SlopeBounds n).Sound B (fun _ => (q:ℝ)) := by
  refine ⟨fun _ _ => QInterval.lit_contains q, ?_⟩
  intro x y _ _
  refine ⟨fun _ => 0, fun _ => ?_, by simp⟩
  simpa only [lit, Rat.cast_zero] using QInterval.lit_contains 0

theorem sound_var (B : Fin n → QInterval) (i : Fin n) :
    (var B i).Sound B (fun x => x i) := by
  refine ⟨fun x hx => hx i, ?_⟩
  intro x y _ _
  refine ⟨fun j => if j=i then 1 else 0, ?_, ?_⟩
  · intro j
    by_cases hj : j=i
    · simpa only [var, hj, if_pos, Rat.cast_one] using QInterval.lit_contains 1
    · simpa only [var, hj, if_neg, Rat.cast_zero] using QInterval.lit_contains 0
  · calc
      x i-y i = ∑ j : Fin n, if j=i then x j-y j else 0 := by simp
      _ = ∑ j : Fin n, (if j=i then 1 else 0)*(x j-y j) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j=i <;> simp [h]

theorem sound_add {a b : SlopeBounds n} {B : Fin n → QInterval}
    {f g : Vec n → ℝ} (ha : a.Sound B f) (hb : b.Sound B g) :
    (a.add b).Sound B (fun x => f x+g x) := by
  refine ⟨fun x hx => QInterval.add_contains (ha.1 x hx) (hb.1 x hx), ?_⟩
  intro x y hx hy
  obtain ⟨s,hs,he⟩ := ha.2 x y hx hy
  obtain ⟨t,ht,he'⟩ := hb.2 x y hx hy
  refine ⟨fun j => s j+t j, fun j => QInterval.add_contains (hs j) (ht j), ?_⟩
  calc
    f x+g x-(f y+g y) = (f x-f y)+(g x-g y) := by ring
    _ = _ := by
      rw [he,he',←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem sound_neg {a : SlopeBounds n} {B : Fin n → QInterval}
    {f : Vec n → ℝ} (ha : a.Sound B f) :
    a.neg.Sound B (fun x => -f x) := by
  refine ⟨fun x hx => QInterval.neg_contains (ha.1 x hx), ?_⟩
  intro x y hx hy
  obtain ⟨s,hs,he⟩ := ha.2 x y hx hy
  refine ⟨fun j => -s j, fun j => QInterval.neg_contains (hs j), ?_⟩
  calc
    -f x-(-f y) = -(f x-f y) := by ring
    _ = _ := by rw [he]; simp only [neg_mul, Finset.sum_neg_distrib]

theorem sound_mul {a b : SlopeBounds n} {B : Fin n → QInterval}
    {f g : Vec n → ℝ} (ha : a.Sound B f) (hb : b.Sound B g) :
    (a.mul b).Sound B (fun x => f x*g x) := by
  refine ⟨fun x hx => QInterval.mul_contains (ha.1 x hx) (hb.1 x hx), ?_⟩
  intro x y hx hy
  obtain ⟨s,hs,he⟩ := ha.2 x y hx hy
  obtain ⟨t,ht,he'⟩ := hb.2 x y hx hy
  refine ⟨fun j => f x*t j+g y*s j, fun j =>
    QInterval.add_contains (QInterval.mul_contains (ha.1 x hx) (ht j))
      (QInterval.mul_contains (hb.1 y hy) (hs j)), ?_⟩
  calc
    f x*g x-f y*g y = f x*(g x-g y)+g y*(f x-f y) := by ring
    _ = _ := by
      rw [he',he,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem sound_inv {a : SlopeBounds n} {B : Fin n → QInterval}
    {f : Vec n → ℝ} (ha : a.Sound B f) (hp : 0 < a.range.lo) :
    a.inv.Sound B (fun x => (f x)⁻¹) := by
  refine ⟨fun x hx => QInterval.inv_contains hp (ha.1 x hx), ?_⟩
  intro x y hx hy
  obtain ⟨s,hs,he⟩ := ha.2 x y hx hy
  have hp' : (0:ℝ) < (a.range.lo:ℝ) := by exact_mod_cast hp
  have hfx : f x ≠ 0 := ne_of_gt (hp'.trans_le (ha.1 x hx).1)
  have hfy : f y ≠ 0 := ne_of_gt (hp'.trans_le (ha.1 y hy).1)
  refine ⟨fun j => -((f x)⁻¹*(f y)⁻¹*s j), fun j =>
    QInterval.neg_contains (QInterval.mul_contains
      (QInterval.mul_contains (QInterval.inv_contains hp (ha.1 x hx))
        (QInterval.inv_contains hp (ha.1 y hy))) (hs j)), ?_⟩
  calc
    (f x)⁻¹-(f y)⁻¹ = -((f x)⁻¹*(f y)⁻¹*(f x-f y)) := by
      field_simp [hfx,hfy]
      <;> ring
    _ = _ := by
      rw [he,Finset.mul_sum,←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring

-- The slope bounds directly imply a Lipschitz estimate.
theorem sound_lipschitz {a : SlopeBounds n} {B : Fin n → QInterval}
    {f : Vec n → ℝ} (ha : a.Sound B f) (x y : Vec n)
    (hx : InBox B x) (hy : InBox B y) :
    |f x-f y| ≤ (∑ j, ((a.slope j).absBound:ℝ))*dist x y := by
  obtain ⟨s,hs,he⟩ := ha.2 x y hx hy
  rw [he,Finset.sum_mul]
  calc
    |∑ j, s j*(x j-y j)| ≤ ∑ j, |s j*(x j-y j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ((a.slope j).absBound:ℝ)*dist x y := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have hd : |x j-y j| ≤ dist x y := by
        simpa only [Real.dist_eq] using dist_le_pi_dist x y j
      have hpos : (0:ℝ) ≤ ((a.slope j).absBound:ℝ) := by
        exact_mod_cast QInterval.absBound_nonneg (a.slope j)
      exact mul_le_mul (QInterval.abs_le_absBound (hs j)) hd (abs_nonneg _) hpos

end SlopeBounds

inductive RExpr (n : ℕ) where
  | lit (q : ℚ)
  | var (i : Fin n)
  | add (a b : RExpr n)
  | neg (a : RExpr n)
  | mul (a b : RExpr n)
  | inv (a : RExpr n)

namespace RExpr
variable {n : ℕ}

def eval (e : RExpr n) (x : Vec n) : ℝ :=
  match e with
  | lit q => (q:ℝ)
  | var i => x i
  | add a b => a.eval x+b.eval x
  | neg a => -a.eval x
  | mul a b => a.eval x*b.eval x
  | inv a => (a.eval x)⁻¹

def enclose (B : Fin n → QInterval) : RExpr n → SlopeBounds n
  | lit q => SlopeBounds.lit q
  | var i => SlopeBounds.var B i
  | add a b => (enclose B a).add (enclose B b)
  | neg a => (enclose B a).neg
  | mul a b => (enclose B a).mul (enclose B b)
  | inv a => (enclose B a).inv

theorem enclose_sound (B : Fin n → QInterval) (e : RExpr n)
    (h : (e.enclose B).good = true) : (e.enclose B).Sound B e.eval := by
  induction e with
  | lit q => exact SlopeBounds.sound_lit B q
  | var i => exact SlopeBounds.sound_var B i
  | add a b ha hb =>
    simp only [enclose, SlopeBounds.add, Bool.and_eq_true] at h
    exact SlopeBounds.sound_add (ha h.1) (hb h.2)
  | neg a ha =>
    exact SlopeBounds.sound_neg (ha h)
  | mul a b ha hb =>
    simp only [enclose, SlopeBounds.mul, Bool.and_eq_true] at h
    exact SlopeBounds.sound_mul (ha h.1) (hb h.2)
  | inv a ha =>
    simp only [enclose, SlopeBounds.inv, Bool.and_eq_true, decide_eq_true_eq] at h
    exact SlopeBounds.sound_inv (ha h.1) h.2

def pow (e : RExpr n) : ℕ → RExpr n
  | 0 => lit 1
  | k+1 => mul e (pow e k)

theorem eval_pow (e : RExpr n) (k : ℕ) (x : Vec n) :
    (e.pow k).eval x = (e.eval x)^k := by
  induction k with
  | zero => norm_num [pow, eval]
  | succ k ih =>
    simp only [pow,eval,ih,pow_succ]
    ring

end RExpr

#print axioms SlopeBounds.sound_lit
#print axioms SlopeBounds.sound_var
#print axioms SlopeBounds.sound_add
#print axioms SlopeBounds.sound_neg
#print axioms SlopeBounds.sound_mul
#print axioms SlopeBounds.sound_inv
#print axioms SlopeBounds.sound_lipschitz
#print axioms RExpr.enclose_sound
#print axioms RExpr.eval_pow
end
end PC225
