import Mathlib

/-! Elementary polynomial identities for the algebraic contact certificate.
Coefficient lists are ascending in the power of the energy. Trailing
zeros are allowed, so synthetic division has a particularly simple
recursive implementation. -/
namespace PC225
noncomputable section
namespace ContactPoly

def eval {R : Type*} [Semiring R] : List R → R → R
  | [], _ => 0
  | a::as, x => a+x*eval as x

def derivEval {R : Type*} [Semiring R] : List R → R → R
  | [], _ => 0
  | _::as, x => eval as x+x*derivEval as x

def quot {R : Type*} [Semiring R] : List R → R → List R
  | [], _ => []
  | _::as, r => eval as r :: quot as r

theorem eval_quot_at {R : Type*} [CommRing R] (p : List R) (r : R) :
    eval (quot p r) r = derivEval p r := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [quot,eval,derivEval,ih]

theorem eval_factor {R : Type*} [CommRing R] (p : List R) (x r : R) :
    eval p x = eval p r + (x-r)*eval (quot p r) x := by
  induction p with
  | nil => simp [eval,quot]
  | cons a p ih =>
    simp only [eval,quot]
    rw [ih]
    ring

theorem factor_one (p : List ℝ) (x r : ℝ) (h : eval p r = 0) :
    eval p x = (x-r)*eval (quot p r) x := by
  rw [eval_factor p x r,h,zero_add]

theorem factor_two (p : List ℝ) (x r : ℝ)
    (h : eval p r = 0) (hd : derivEval p r = 0) :
    eval p x = (x-r)^2 * eval (quot (quot p r) r) x := by
  have hq : eval (quot p r) r = 0 := by rw [eval_quot_at,hd]
  rw [factor_one p x r h, factor_one (quot p r) x r hq]
  ring

theorem eval_neg (p : List ℝ) (x : ℝ) :
    eval (p.map Neg.neg) x = -eval p x := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => simp [eval,ih]; ring

theorem eval_le {p q : List ℝ} (h : List.Forall₂ (· ≤ ·) p q)
    (x : ℝ) (hx : 0 ≤ x) : eval p x ≤ eval q x := by
  induction h with
  | nil => rfl
  | cons hab _ ih => exact add_le_add hab (mul_le_mul_of_nonneg_left ih hx)

-- Homogeneous coefficients: a_i u^(n-i) v^i.
def hEval {R : Type*} [Semiring R] : List R → R → R → R
  | [], _, _ => 0
  | a::as, u,v => a*u^as.length + v*hEval as u v

def elevate {R : Type*} [Semiring R] (l r : R) (p : List R) : List R :=
  List.zipWith (· + ·) (p.map (l*·) ++ [0]) (0 :: p.map (r*·))

def binomRow {R : Type*} [Semiring R] : ℕ → List R
  | 0 => [1]
  | n+1 => elevate 1 1 (binomRow n)

def bern {R : Type*} [Semiring R] (l r : R) : List R → List R
  | [] => []
  | a::as =>
    List.zipWith (· + ·) ((binomRow as.length).map (a*·)) (elevate l r (bern l r as))

theorem elevate_length {R : Type*} [Semiring R] (l r : R) (p : List R) :
    (elevate l r p).length = p.length+1 := by simp [elevate]

theorem binom_length {R : Type*} [Semiring R] (n : ℕ) :
    (binomRow (R:=R) n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binomRow,elevate_length,ih]

theorem bern_length {R : Type*} [Semiring R] (l r : R) (p : List R) :
    (bern l r p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [bern, binom_length, elevate_length,ih]

theorem hEval_map_mul {R : Type*} [CommRing R] (a : R) (p : List R) (u v : R) :
    hEval (p.map (a*·)) u v = a*hEval p u v := by
  induction p with
  | nil => simp [hEval]
  | cons b p ih => simp only [List.map_cons,hEval,List.length_map,ih]; ring

theorem hEval_append_zero {R : Type*} [CommRing R] (p : List R) (u v : R) :
    hEval (p++[0]) u v = u*hEval p u v := by
  induction p with
  | nil => simp [hEval]
  | cons a p ih =>
    simp only [List.cons_append,hEval,List.length_append,List.length_singleton,pow_succ,ih]
    ring

theorem hEval_zip_add {R : Type*} [CommRing R] (p q : List R)
    (h : p.length = q.length) (u v : R) :
    hEval (List.zipWith (· + ·) p q) u v = hEval p u v+hEval q u v := by
  induction p generalizing q with
  | nil =>
    have hq : q=[] := List.length_eq_zero_iff.mp h.symm
    subst q
    simp [hEval]
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      have hl : p.length=q.length := by simpa using h
      simp only [List.zipWith_cons_cons,hEval,List.length_zipWith,hl,min_self,ih q hl]
      ring

theorem hEval_elevate {R : Type*} [CommRing R] (l r : R) (p : List R) (u v : R) :
    hEval (elevate l r p) u v = (l*u+r*v)*hEval p u v := by
  unfold elevate
  rw [hEval_zip_add _ _ (by simp)]
  rw [hEval_append_zero,hEval_map_mul]
  simp only [hEval,zero_mul,zero_add,hEval_map_mul]
  ring

theorem hEval_binom {R : Type*} [CommRing R] (n : ℕ) (u v : R) :
    hEval (binomRow n) u v = (u+v)^n := by
  induction n with
  | zero => simp [binomRow,hEval]
  | succ n ih => rw [binomRow,hEval_elevate,ih,pow_succ]; ring

theorem hEval_bern {R : Type*} [CommRing R] (p : List R) (l r u v : R)
    (h : u+v=1) :
    hEval (bern l r p) u v = eval p (l*u+r*v) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [bern,hEval_zip_add _ _ (by simp [binom_length,elevate_length,bern_length])]
    rw [hEval_map_mul,hEval_binom,hEval_elevate,ih,h,one_pow]
    simp [eval]

theorem hEval_nonneg (p : List ℝ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ a ∈ p, 0 ≤ a) : 0 ≤ hEval p u v := by
  induction p with
  | nil => simp [hEval]
  | cons a p ih =>
    exact add_nonneg (mul_nonneg (h a (by simp)) (pow_nonneg hu _))
      (mul_nonneg hv (ih (fun b hb => h b (by simp [hb]))))

theorem hEval_pos (p : List ℝ) (hp : p ≠ []) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u+v=1) (hpos : ∀ a ∈ p, 0 < a) : 0 < hEval p u v := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    by_cases h0 : 0 < u
    · exact add_pos_of_pos_of_nonneg (mul_pos (hpos a (by simp)) (pow_pos h0 _))
        (mul_nonneg hv (hEval_nonneg p u v hu hv (fun b hb => (hpos b (by simp [hb])).le)))
    · have hu0 : u=0 := le_antisymm (le_of_not_gt h0) hu
      have hv1 : v=1 := by linarith
      cases p with
      | nil => simpa [hEval] using hpos a (by simp)
      | cons b p =>
        have htail : 0 < hEval (b::p) u v :=
          ih (by simp) (fun x hx => hpos x (by simp [hx]))
        have hn : 0 ≤ a*u^(b::p).length :=
          mul_nonneg (hpos a (by simp)).le (pow_nonneg hu _)
        exact add_pos_of_nonneg_of_pos hn (mul_pos (by linarith) htail)

theorem bern_positive (p : List ℝ) (hp : p ≠ []) (l r x : ℝ)
    (hlr : l < r) (hl : l ≤ x) (hr : x ≤ r)
    (hc : ∀ a ∈ bern l r p, 0 < a) : 0 < eval p x := by
  let v := (x-l)/(r-l)
  let u := 1-v
  have hd : 0 < r-l := sub_pos.mpr hlr
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hvl : v ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  have hu : 0 ≤ u := sub_nonneg.mpr hvl
  have hs : u+v=1 := by dsimp [u]; ring
  have he : l*u+r*v=x := by dsimp [u,v]; field_simp [ne_of_gt hd]; ring
  have hn : bern l r p ≠ [] := by
    intro h
    have hh := bern_length l r p
    rw [h] at hh
    exact hp (List.length_eq_zero_iff.mp hh.symm)
  have hpos := hEval_pos _ hn u v hu hv hs hc
  rw [hEval_bern p l r u v hs,he] at hpos
  exact hpos

#print axioms eval_quot_at
#print axioms eval_factor
#print axioms factor_one
#print axioms factor_two
#print axioms eval_neg
#print axioms eval_le
#print axioms hEval_bern
#print axioms bern_positive
end ContactPoly
end
end PC225
