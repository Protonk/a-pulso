import APulso.TallyClock

/-! Allow a flat part in the bound on the work score. A new record as
the minimum duration drops locates a short interval which nearly
pays the bound. We use logarithms of the time scales for this test. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open TerminalRows TerminalJoin Real Set Filter
open scoped Topology
noncomputable section

/-- Below duration d we only assert the bound L √d. -/
def ClockFloor (u : ℝ → State) (r T d L : ℝ) : Prop :=
  ∀ x y, r ≤ x → x < y → y < T → score u x y ≤ L * max (√d) (√(y-x))

variable {u g : ℝ → State} {s r T M n m : ℝ}

/-- The normalization leaves one unit of room after taking logarithms. -/
structure ScoreBound (u : ℝ → State) (r T M : ℝ) : Prop where
  one : 1 ≤ M
  bound : ∀ x y, r ≤ x → x < y → y < T → score u x y ≤ M * exp (-1)

theorem score_normalization (run : Run u g s T) (hr : r ∈ Ico s T) :
    ∃ M, ScoreBound u r T M := by
  obtain ⟨C,cp,all⟩ := attained_score_bound run
  refine ⟨1+C*exp 1,le_add_of_nonneg_right (by positivity),fun x y rx xy yt => ?_⟩
  apply (all _ _ (hr.1.trans rx) xy yt).trans
  rw [add_mul,mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]
  exact le_add_of_nonneg_left (by positivity)

private def levels (u : ℝ → State) (r T M n : ℝ) :=
  insert (1:ℝ) {z | ∃ x y : ℝ, r ≤ x ∧ x < y ∧ y < T ∧
    score u x y = z * (M * max (exp (-n/2)) (√(y-x)))}

def scoreCeiling (u : ℝ → State) (r T M n : ℝ) := sSup (levels u r T M n)

def logScore (u : ℝ → State) (r T M n : ℝ) :=
  n/2 - log (scoreCeiling u r T M n)

theorem root_exp (n : ℝ) : √(exp (-n)) = exp (-n/2) :=
  (Real.sqrt_eq_rpow ..).trans (by rw [← exp_mul]; congr 1; ring)

namespace ScoreBound

variable (h : ScoreBound u r T M)
include h

private theorem bounds (hn : 2 ≤ n) :
    ∀ z ∈ levels u r T M n, z ≤ exp (n/2-1) := by
  intro z hz
  rcases hz with rfl|⟨x,y,rx,xy,yt,eq⟩
  · exact Real.one_le_exp_iff.mpr (by linarith only [hn])
  have mp := zero_lt_one.trans_le h.one
  have pos : 0 < M * max (exp (-n/2)) (√(y-x)) := mul_pos mp (lt_max_of_lt_left (exp_pos _))
  apply le_of_mul_le_mul_right _ pos
  rw [← eq]
  apply (h.bound x y rx xy yt).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ mp.le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_left ..) (exp_pos _).le)
  rw [← exp_add]
  congr 1
  ring

theorem base (hn : 2 ≤ n) : 1 ≤ scoreCeiling u r T M n :=
  le_csSup (show BddAbove (levels u r T M n) from ⟨_,h.bounds hn⟩) (mem_insert ..)

theorem range (hn : 2 ≤ n) : 1 ≤ logScore u r T M n ∧ logScore u r T M n ≤ n/2 := by
  have upper : scoreCeiling u r T M n ≤ exp (n/2-1) :=
    csSup_le ⟨1,mem_insert ..⟩ (h.bounds hn)
  have price := log_le_log (zero_lt_one.trans_le (h.base hn)) upper
  rw [Real.log_exp] at price
  unfold logScore
  exact ⟨by linarith only [price],sub_le_self _ (log_nonneg (h.base hn))⟩

theorem cap (hn : 2 ≤ n) :
    ClockFloor u r T (exp (-n)) (M * scoreCeiling u r T M n) := by
  intro x y rx xy yt
  have mp := zero_lt_one.trans_le h.one
  let d := max (exp (-n/2)) (√(y-x))
  have pos : 0 < M*d := mul_pos mp (lt_max_of_lt_left (exp_pos _))
  have mem : score u x y / (M*d) ∈ levels u r T M n :=
    Or.inr ⟨x,y,rx,xy,yt,(div_mul_cancel₀ _ pos.ne').symm⟩
  rw [root_exp, mul_comm M, mul_assoc]
  exact (div_le_iff₀ pos).mp (le_csSup ⟨_,h.bounds hn⟩ mem)

private theorem least (_hn : 2 ≤ n) {K : ℝ} (ko : 1 ≤ K)
    (cap : ClockFloor u r T (exp (-n)) (M*K)) : scoreCeiling u r T M n ≤ K := by
  refine csSup_le ⟨1,mem_insert ..⟩ ?_
  intro z hz
  rcases hz with rfl|⟨x,y,rx,xy,yt,eq⟩
  · exact ko
  have le := cap x y rx xy yt
  rw [eq,root_exp,mul_comm M K,mul_assoc K] at le
  exact le_of_mul_le_mul_right le (mul_pos (zero_lt_one.trans_le h.one)
    (lt_max_of_lt_left (exp_pos _)))

theorem slope (hm : 2 ≤ m) (mn : m ≤ n) :
    logScore u r T M m ≤ logScore u r T M n ∧
      logScore u r T M n - logScore u r T M m ≤ (n-m)/2 := by
  have hn := hm.trans mn
  have mp := zero_lt_one.trans_le h.one
  have mon : scoreCeiling u r T M m ≤ scoreCeiling u r T M n := by
    refine h.least hm (h.base hn) ?_
    intro x y rx xy yt
    apply (h.cap hn x y rx xy yt).trans
    exact mul_le_mul_of_nonneg_left (max_le_max (sqrt_le_sqrt (exp_le_exp.mpr (neg_le_neg mn))) le_rfl)
      (mul_pos mp (zero_lt_one.trans_le (h.base hn))).le
  have raised : scoreCeiling u r T M n ≤ scoreCeiling u r T M m * exp ((n-m)/2) := by
    have lo := Real.one_le_exp_iff.mpr (show 0 ≤ (n-m)/2 by linarith)
    refine h.least hn (one_le_mul_of_one_le_of_one_le (h.base hm) lo) ?_
    intro x y rx xy yt
    apply (h.cap hm x y rx xy yt).trans
    rw [root_exp,root_exp,← mul_assoc M, mul_assoc (M*_)]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_)
      (mul_pos mp (zero_lt_one.trans_le (h.base hm))).le
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_left ..) (exp_pos _).le)
      rw [← exp_add]
      congr 1
      ring
    · exact (le_max_right ..).trans (le_mul_of_one_le_left
        (le_max_of_le_right (sqrt_nonneg _)) lo)
  have inc := log_le_log (zero_lt_one.trans_le (h.base hm)) mon
  have bound := log_le_log (zero_lt_one.trans_le (h.base hn)) raised
  rw [Real.log_mul (zero_lt_one.trans_le (h.base hm)).ne' (exp_pos _).ne',Real.log_exp] at bound
  unfold logScore
  constructor <;> linarith only [inc,bound]

/-- At a first increase of the quotient, a long interval would have
paid exactly the same amount with the previous floor. -/
theorem short (hn : 3 ≤ n)
    (record : ∀ m ∈ Ico 2 n, m/2 - logScore u r T M m < n/2 - logScore u r T M n) :
    ∃ x y, r ≤ x ∧ x < y ∧ y < T ∧ y-x ≤ exp 1 * exp (-n) ∧
      M/2 * exp (-logScore u r T M n) ≤ score u x y := by
  have hm : 2 ≤ n-1 := by linarith only [hn]
  have hn' : 2 ≤ n := by linarith only [hn]
  have inc := record (n-1) ⟨hm,by linarith⟩
  simp only [logScore,sub_sub_cancel] at inc
  have lt : scoreCeiling u r T M (n-1) < scoreCeiling u r T M n :=
    lt_of_not_ge fun rev => inc.not_ge (log_le_log (zero_lt_one.trans_le (h.base hn')) rev)
  have mp := zero_lt_one.trans_le h.one
  have cp := zero_lt_one.trans_le (h.base hn')
  have close := max_lt lt (half_lt_self cp)
  obtain ⟨z,hz,big⟩ := exists_lt_of_lt_csSup
    (show (levels u r T M n).Nonempty from ⟨1,mem_insert ..⟩) close
  obtain ⟨rise,fraction⟩ := max_lt_iff.mp big
  rcases hz with rfl|⟨x,y,rx,xy,yt,eq⟩
  · exact False.elim (rise.not_ge (h.base hm))
  refine ⟨x,y,rx,xy,yt,?_,?_⟩
  · by_contra! long
    rw [← exp_add, show 1 + -n = -(n-1) by ring] at long
    have old := h.cap hm x y rx xy yt
    have width := sqrt_le_sqrt long.le
    rw [root_exp] at width
    have smaller : exp (-n/2) ≤ √(y-x) :=
      (exp_le_exp.mpr (by linarith : -n/2 ≤ -(n-1)/2)).trans width
    rw [eq,root_exp,max_eq_right smaller,max_eq_right width,mul_comm M (scoreCeiling ..),
      mul_assoc (scoreCeiling ..)] at old
    exact rise.not_ge (le_of_mul_le_mul_right old (mul_pos mp (sqrt_pos.mpr (sub_pos.mpr xy))))
  · have zp := (half_pos cp).trans fraction
    rw [eq,logScore,neg_sub,sub_eq_add_neg,exp_add,exp_log cp,← neg_div]
    calc
      _ = scoreCeiling u r T M n / 2 * (M * exp (-n/2)) := by ring
      _ ≤ z * (M * max (exp (-n/2)) (√(y-x))) :=
        mul_le_mul fraction.le (mul_le_mul_of_nonneg_left (le_max_left ..) mp.le)
          (by positivity) zp.le

theorem bounded (bnd : BddAbove ((fun m => m/2 - logScore u r T M m) '' Ici 2)) :
    ∃ C ≥ (1:ℝ), ∀ x y, r ≤ x → x < y → y < T → score u x y ≤ C * √(y-x) := by
  obtain ⟨R,hR⟩ := bnd
  refine ⟨max 1 (M * exp R),le_max_left ..,fun x y rx xy yt => ?_⟩
  let n := max 2 (-log (y-x))
  have lo : 2 ≤ n := le_max_left ..
  have small : exp (-n) ≤ y-x := by
    rw [← exp_log (sub_pos.mpr xy)]
    apply exp_le_exp.mpr
    have hi : -log (y-x) ≤ n := le_max_right ..
    linarith
  have upper := hR (mem_image_of_mem (fun m => m/2 - logScore u r T M m) (show n ∈ Ici 2 from lo))
  simp only [logScore,sub_sub_cancel] at upper
  have le := h.cap lo x y rx xy yt
  rw [max_eq_right (sqrt_le_sqrt small)] at le
  exact le.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    ((log_le_iff_le_exp (zero_lt_one.trans_le (h.base lo))).mp upper)
      (zero_le_one.trans h.one)).trans (le_max_right ..)) (sqrt_nonneg _))

end ScoreBound
end
end APulso.CutFlow
