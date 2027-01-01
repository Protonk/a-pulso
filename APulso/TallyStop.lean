import APulso.TallyWorkScales
import APulso.TallyContact

/-! On a miss all four duration bounds are available on the very run
supplying a short interval with a fixed minimum score. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open TerminalRows TerminalJoin Real Set Filter
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s r T C : ℝ}

def PayingScales (u : ℝ → State) (r T C κ : ℝ) : Prop :=
  ∀ K : ℝ, ∃ h P Q U V D, K ≤ P ∧ WorkScales u r T C h P Q U V D ∧
    ∃ x y, r ≤ x ∧ x < y ∧ y < T ∧ y-x ≤ exp 1 * h ∧ κ*Q ≤ score u x y

private theorem bounded_scales (run : Run u g s T) (hr : r ∈ Ico s T)
    (miss : ¬ Joins u g s T) (co : 1 ≤ C)
    (clock : ∀ x y, r ≤ x → x < y → y < T → score u x y ≤ C * √(y-x)) :
    ∃ κ > 0, PayingScales u r T C κ := by
  have root : 1 < √(2:ℝ) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have pp := peakThreshold_pos
  refine ⟨4 * peakThreshold * (√2-1),by positivity,?_⟩
  intro K
  let R := max 3 K
  obtain ⟨x,good,rx,xt⟩ := ((missed_score_bound run miss).and_eventually
    (Ioo_mem_nhdsLT (max_lt hr.2 (sub_lt_self T (exp_pos (-2*R)))))).exists
  obtain ⟨rx,near⟩ := max_lt_iff.mp rx
  let y := (T+x)/2
  have xy : x < y := by unfold y; linarith only [xt]
  have yt : y < T := by unfold y; linarith only [xt]
  have hp := sub_pos.mpr xy
  let n := -log (y-x)
  let p := n/2
  have size : R ≤ p := by
    have upper := log_le_log hp (show y-x ≤ exp (-2*R) by linarith only [near,yt])
    rw [log_exp] at upper
    unfold p n
    linarith only [upper]
  have lo : 2 ≤ p := (show (2:ℝ) ≤ 3 by norm_num).trans ((le_max_left ..).trans size)
  have cap (m : ℝ) (_hm : 2 ≤ m) :
      ClockFloor u r T (exp (-m)) (C * exp (m/2 - m/2)) := by
    rw [sub_self,exp_zero,mul_one]
    intro a b ra ab bt
    exact (clock a b ra ab bt).trans (mul_le_mul_of_nonneg_left (le_max_right ..)
      (zero_le_one.trans co))
  have scales := work_scales_of_logs (f := fun m => m/2) (n := n) co
    (fun _ h => by linarith) (fun _ _ => le_rfl)
    (fun _ _ _ _ _ => by dsimp; linarith) cap lo
    (by unfold p; linarith) (by dsimp [p]; ring) (by unfold p at lo ⊢; linarith only [lo])
  have dur : exp (-n) = y-x := by unfold n; rw [neg_neg,exp_log hp]
  refine ⟨_,_,_,_,_,_,?_,scales,x,y,rx.le,xy,yt,?_,?_⟩
  · exact ((le_max_right ..).trans size).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp p))
  · rw [dur]
    exact le_mul_of_one_le_left hp.le (one_le_exp_iff.mpr zero_le_one)
  · apply le_trans _ (good y xy yt).le
    rw [show T-x = 2*(y-x) by unfold y; ring, Real.sqrt_mul (by norm_num),
      show T-y = y-x by unfold y; ring, show -(n/2) = -n/2 by ring,← root_exp, dur]
    exact le_of_eq (by ring)

/-- One choice of constants before any waiting time or history.
The frequency P can exceed every prescribed cutoff. -/
theorem missed_work_scales (run : Run u g s T) (hr : r ∈ Ico s T)
    (miss : ¬ Joins u g s T) :
    ∃ C κ : ℝ, 1 ≤ C ∧ 0 < κ ∧ PayingScales u r T C κ := by
  obtain ⟨M,h⟩ := score_normalization run hr
  let f := logScore u r T M
  by_cases bnd : BddAbove ((fun m => m/2 - f m) '' Ici 2)
  · obtain ⟨C,one,clk⟩ := h.bounded bnd
    obtain ⟨κ,pos,steps⟩ := bounded_scales run hr miss one clk
    exact ⟨C,κ,one,pos,steps⟩
  have mp := zero_lt_one.trans_le h.one
  refine ⟨M,M/2,h.one,half_pos mp,fun K => ?_⟩
  have pos (m : ℝ) (hm : 2 ≤ m) : 0 < f m := zero_lt_one.trans_le (h.range hm).1
  have mono : MonotoneOn f (Ici 2) := fun _ hm _ _ mn => (h.slope hm mn).1
  have slope : MonotoneOn (fun m => m/2-f m) (Ici 2) := by
    intro m hm n _ mn
    dsimp only [f]
    linarith only [(h.slope hm mn).2]
  have half (m : ℝ) (hm : 2 ≤ m) : f m ≤ m/2 := (h.range hm).2
  obtain ⟨n,p,late,hp,np,pn,price,bill,choice⟩ :=
    tally_contact (by norm_num : (0:ℝ) < 2) pos mono slope half (max 3 (5*K))
  obtain ⟨hn,large⟩ := max_le_iff.mp late
  exact ⟨_,_,_,_,_,_,(show K ≤ p+1 by linarith only [np,large]).trans (add_one_le_exp p),
    work_scales_of_logs h.one (fun m hm => (pos m hm).le) half slope h.exp_cap hp pn price bill,
    h.short hn (choice.resolve_right bnd)⟩

end
end APulso.CutFlow
