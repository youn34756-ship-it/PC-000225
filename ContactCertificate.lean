import AlgebraicModel

namespace PC225
noncomputable section
open scoped BigOperators
namespace ContactPoly

def realList (p : List ℚ) : List ℝ := List.map (fun a : ℚ => (a:ℝ)) p

theorem realList_zipAdd (p q : List ℚ) :
    realList (List.zipWith (· + ·) p q) =
      List.zipWith (· + ·) (realList p) (realList q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      change ((↑(a+b):ℝ) :: realList (List.zipWith (·+·) p q)) =
        (((a:ℝ)+(b:ℝ)) :: List.zipWith (·+·) (realList p) (realList q))
      rw [Rat.cast_add,ih q]

theorem realList_scale (a : ℚ) (p : List ℚ) :
    realList (p.map (a*·)) = (realList p).map ((a:ℝ)*·) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change ((↑(a*b):ℝ) :: realList (p.map (a*·))) =
      (((a:ℝ)*(b:ℝ)) :: (realList p).map ((a:ℝ)*·))
    rw [Rat.cast_mul,ih]

theorem realList_elevate (l r : ℚ) (p : List ℚ) :
    realList (elevate l r p) = elevate (l:ℝ) (r:ℝ) (realList p) := by
  unfold elevate
  rw [realList_zipAdd]
  have ha : realList (p.map (l*·)++[0]) = realList (p.map (l*·))++[0] := by
    simp [realList]
  have hb : realList (0::p.map (r*·)) = 0::realList (p.map (r*·)) := by
    simp [realList]
  rw [ha,hb,realList_scale,realList_scale]

theorem realList_binom (n : ℕ) :
    realList (binomRow (R:=ℚ) n) = binomRow (R:=ℝ) n := by
  induction n with
  | zero => simp [binomRow,realList]
  | succ n ih => rw [binomRow,realList_elevate,ih]; norm_num [binomRow]

theorem realList_bern (l r : ℚ) (p : List ℚ) :
    realList (bern l r p) = bern (l:ℝ) (r:ℝ) (realList p) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change realList (List.zipWith (·+·) ((binomRow p.length).map (a*·))
        (elevate l r (bern l r p))) = _
    rw [realList_zipAdd,realList_scale,realList_binom,realList_elevate,ih]
    simp [realList,bern]

def segmentOK (p : List ℚ) (l r : ℚ) : Bool :=
  decide (l<r) && (bern l r p).all (fun a => decide (0<a))

theorem segment_sound (p : List ℚ) (hp : p ≠ []) (l r : ℚ) (x : ℝ)
    (hl : (l:ℝ) ≤ x) (hr : x ≤ (r:ℝ)) (h : segmentOK p l r = true) :
    0 < eval (realList p) x := by
  simp only [segmentOK,Bool.and_eq_true,decide_eq_true_eq] at h
  apply bern_positive _ (by cases p with
      | nil => contradiction
      | cons a p => simp [realList]) (l:ℝ) (r:ℝ) x
    (by exact_mod_cast h.1) hl hr
  rw [←realList_bern]
  intro a ha
  change a ∈ List.map (fun q : ℚ => (q:ℝ)) (bern l r p) at ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
  have hq' : 0 < q := of_decide_eq_true ((List.all_eq_true.mp h.2) q hq)
  exact_mod_cast hq'

def partitionOK (p : List ℚ) (l r : ℚ) : List ℚ → Bool
  | [] => segmentOK p l r
  | c::cs => segmentOK p l c && partitionOK p c r cs

theorem partition_sound (p : List ℚ) (hp : p ≠ []) (l r : ℚ)
    (cuts : List ℚ) (x : ℝ) (hl : (l:ℝ) ≤ x) (hr : x ≤ (r:ℝ))
    (h : partitionOK p l r cuts = true) : 0 < eval (realList p) x := by
  induction cuts generalizing l with
  | nil => exact segment_sound p hp l r x hl hr h
  | cons c cs ih =>
    simp only [partitionOK,Bool.and_eq_true] at h
    by_cases hc : x ≤ (c:ℝ)
    · exact segment_sound p hp l c x hl hc h.1
    · exact ih c (le_of_lt (lt_of_not_ge hc)) h.2

end ContactPoly

def lowerCoeffs (B : Fin 11 → QInterval) (p : List (RExpr 11)) : List ℚ :=
  p.map (fun e => (e.enclose B).range.lo)

def exprsGood (B : Fin 11 → QInterval) (p : List (RExpr 11)) : Bool :=
  p.all (fun e => (e.enclose B).good)

theorem lowerCoeffs_le (B : Fin 11 → QInterval) (p : List (RExpr 11))
    (z : Vec 11) (hz : InBox B z) (h : exprsGood B p = true) :
    List.Forall₂ (· ≤ ·) (ContactPoly.realList (lowerCoeffs B p)) (evaluateCoeffs p z) := by
  induction p with
  | nil => exact List.Forall₂.nil
  | cons a p ih =>
    simp only [exprsGood,List.all_cons,Bool.and_eq_true] at h
    exact List.Forall₂.cons ((RExpr.enclose_sound B a h.1).1 z hz).1 (ih h.2)

def positiveCertificate (B : Fin 11 → QInterval) (p : List (RExpr 11))
    (cuts : List ℚ) : Bool :=
  exprsGood B p && decide (p ≠ []) &&
    ContactPoly.partitionOK (lowerCoeffs B p) (1/100) 1 cuts

theorem positiveCertificate_sound (B : Fin 11 → QInterval)
    (p : List (RExpr 11)) (cuts : List ℚ) (h : positiveCertificate B p cuts = true)
    (z : Vec 11) (hz : InBox B z) (y : ℝ) (hl : 1/100 ≤ y) (hr : y ≤ 1) :
    0 < ContactPoly.eval (evaluateCoeffs p z) y := by
  simp only [positiveCertificate,Bool.and_eq_true,decide_eq_true_eq] at h
  have hp : lowerCoeffs B p ≠ [] := by
    simpa [lowerCoeffs] using h.1.2
  have hl' : ((1/100:ℚ):ℝ) ≤ y := by norm_num; exact hl
  have hr' : y ≤ ((1:ℚ):ℝ) := by norm_num; exact hr
  have hs := ContactPoly.partition_sound _ hp (1/100) 1 cuts y hl' hr' h.2
  exact lt_of_lt_of_le hs (ContactPoly.eval_le (lowerCoeffs_le B p z hz h.1.1) y (by linarith))

-- Contact quotient expression lists. Synthetic divisions are justified
-- by exact root equations, not by interval containment of remainders.
def contactExprs (J : ℕ) : List (RExpr 11) :=
  if J=0 then
    RExpr.pQuot (RExpr.pQuot shortSpinZero (RExpr.var 9)) (RExpr.var 9)
  else if J=18 then RExpr.pQuot (spinExprs 18) (RExpr.lit (1/100))
  else if J=76 then (RExpr.pQuot (spinExprs 76) (RExpr.lit 1)).map RExpr.neg
  else if J=144 then
    RExpr.pQuot (RExpr.pQuot (spinExprs 144) (RExpr.var 10)) (RExpr.var 10)
  else spinExprs J

theorem contact_neg_identity (p : List (RExpr 11)) (z : Vec 11) :
    evaluateCoeffs (p.map RExpr.neg) z = (evaluateCoeffs p z).map Neg.neg := by
  simp [evaluateCoeffs,List.map_map,RExpr.eval,Function.comp_def]

#print axioms ContactPoly.realList_bern
#print axioms ContactPoly.partition_sound
#print axioms lowerCoeffs_le
#print axioms positiveCertificate_sound
#print axioms contact_neg_identity
end
end PC225
