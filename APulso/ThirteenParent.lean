import APulso.TallyStop
import APulso.TallyFloorEnergy

/-! Open the parent interval at a date of low dissipation. Of the two
intervals from that opening to the ends of the short witness, at least
one retains half the score. -/

namespace APulso.CutFlow
open Toromi.Sobolev Toromi.SuccessorProcedure
open TerminalRows TerminalJoin Real Set MeasureTheory
noncomputable section

variable {u g : ℝ → State} {s r T h P Q U V D C B κ w x y t : ℝ}

/-- The same four scales work with a larger ceiling constant. -/
theorem WorkScales.mono (sc : WorkScales u r T C h P Q U V D) (cb : C ≤ B) :
    WorkScales u r T B h P Q U V D := by
  have raise {d L : ℝ} (floor : ClockFloor u r T d (C*L)) (nn : 0 ≤ L) :
      ClockFloor u r T d (B*L) := by
    intro a b ra ab bt
    exact (floor a b ra ab bt).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cb nn) (le_max_of_le_left (sqrt_nonneg _)))
  have qn := (sqrt_nonneg _).trans sc.scale
  exact { sc with
    short := raise sc.short (by positivity)
    cutoff := raise sc.cutoff (zero_le_one.trans sc.band)
    history := raise sc.history (zero_le_one.trans sc.reserve)
    earlier := raise sc.earlier (by positivity) }

/-- On an attained interval a minimum of the slope pays at most
the average dissipation. -/
theorem exists_slope_le_average (run : Run u g s T) (sx : s ≤ x) (xy : x < y) (yt : y < T) :
    ∃ t ∈ Icc x y, (y-x) * Brocot.slopeSize (u t) ≤
      ∫ z in x..y, Brocot.slopeSize (u z) := by
  have arc := run.arc y ⟨sx.trans xy.le,yt⟩
  have cont := arc.slope_cont.mono (Icc_subset_Icc_left sx)
  obtain ⟨a,ha,low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr xy.le) cont
  have pay := intervalIntegral.integral_mono_on xy.le
    (intervalIntegrable_const (μ := volume) (c := Brocot.slopeSize (u a)))
    (cont.intervalIntegrable_of_Icc xy.le) (fun _ hz => low hz)
  rw [intervalIntegral.integral_const,smul_eq_mul] at pay
  exact ⟨a,ha,pay⟩

/-- Compare the two net works from a common earlier opening. -/
theorem score_le_from_earlier (run : Run u g s T) (st : s ≤ t)
    (tx : t < x) (xy : x < y) (yt : y < T) :
    score u x y ≤ score u t x + score u t y := by
  have short := attained_prefix run ⟨st.trans_lt (tx.trans xy),yt⟩
  have cost := extra_le_first short ⟨st,tx.trans xy⟩ ⟨tx,xy⟩
  rw [extra,attained_totalAbs run st tx (xy.trans yt)] at cost
  linarith only [cost]

/-- On a closed prefix a linear bound for absolute work would force
the paying frequency to stay bounded. Keep two durations in front of
the short witness for the choice of opening. -/
private theorem PayingScales.after (pay : PayingScales u r T C κ) (run : Run u g s T)
    (hr : r ∈ Ico s T) (kp : 0 < κ) (wt : w < T) (R : ℝ) :
    ∃ h P Q U V D, R ≤ P ∧ WorkScales u r T C h P Q U V D ∧
      ∃ x y, max r w < x-2*h ∧ x < y ∧ y < T ∧ y-x ≤ 3*h ∧ κ*Q ≤ score u x y := by
  obtain ⟨z,mz,zt⟩ := exists_between (max_lt hr.2 wt)
  have sz := hr.1.trans_lt ((le_max_left ..).trans_lt mz)
  obtain ⟨A,an,cap⟩ := totalAbs_linear_of_joins (attained_prefix run ⟨sz,zt⟩)
    ⟨u,fun _ _ => rfl,run.arc z ⟨sz.le,zt⟩⟩
  obtain ⟨h,P,Q,U,V,D,large,sc,x,y,rx,xy,yt,dur,paid⟩ :=
    pay (max R (max (6/(z-max r w)) ((2*A+1)/κ)))
  obtain ⟨rp,large⟩ := max_le_iff.mp large
  obtain ⟨near,high⟩ := max_le_iff.mp large
  have hp := sc.time
  have span := dur.trans (mul_le_mul_of_nonneg_right exp_one_lt_three.le hp.le)
  refine ⟨h,P,Q,U,V,D,rp,sc,x,y,?_,xy,yt,span,paid⟩
  have small : h*P ≤ Q := by
    apply le_trans _ sc.scale
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt hp.le,show (h*P)^2 = h*(h*P^2) by ring]
    exact mul_le_of_le_one_right hp.le sc.lengths
  have short : 6*h ≤ z-max r w := calc
    _ ≤ (z-max r w)*P*h :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀' (sub_pos.mpr mz)).mp near) hp.le
    _ = (z-max r w)*(h*P) := by ring
    _ ≤ _ := mul_le_of_le_one_right (sub_nonneg.mpr mz.le) (small.trans sc.bound)
  by_contra! early
  have yz : y < z := by linarith only [early,short,span,hp]
  have sx := hr.1.trans rx
  have bound := cap x ⟨sx,xy.trans yz⟩ y ⟨xy.le,yz.le⟩
  rw [attained_totalAbs run sx xy yt] at bound
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀' kp).mp high) hp.le,
    mul_le_mul_of_nonneg_left small kp.le,paid,bound,mul_le_mul_of_nonneg_left span an,
    mul_nonneg an hp.le,hp]

/-- After any waiting time choose an interval with a low opening slope
and a fixed score fraction, keeping the four scales of the short
witness. Its duration is comparable to h. -/
theorem missed_parent (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ C κ : ℝ, 1 ≤ C ∧ 0 < κ ∧ ∀ w < T, ∀ R : ℝ, ∃ h P Q U V D t b,
      R ≤ P ∧ WorkScales u r T C h P Q U V D ∧ w < t ∧ r ≤ t ∧ t < b ∧ b < T ∧
      h ≤ b-t ∧ b-t ≤ 6*h ∧ Brocot.slopeSize (u t) ≤ C*(Q/h) ∧ κ*Q ≤ score u t b := by
  obtain ⟨A,κ,ao,kp,pay⟩ := missed_work_scales run hr miss
  obtain ⟨B,bo,energy⟩ := floor_energy run hr
  refine ⟨B*A,κ/2,one_le_mul_of_one_le_of_one_le bo ao,half_pos kp,fun w wt R => ?_⟩
  obtain ⟨h,P,Q,U,V,D,rp,sc,x,y,late,xy,yt,span,paid⟩ := pay.after run hr kp wt R
  obtain ⟨rx,wx⟩ := max_lt_iff.mp late
  have hp := sc.time
  have window : x-2*h < x-h := by linarith only [hp]
  have top := (sub_lt_self x hp).trans (xy.trans yt)
  have len : x-h-(x-2*h) = h := by ring
  obtain ⟨t,ht,low⟩ := exists_slope_le_average run (hr.1.trans rx.le) window top
  have rt := rx.le.trans ht.1
  have tx := ht.2.trans_lt (sub_lt_self x hp)
  have root := sqrt_pos_of_pos hp
  have lo := (one_le_div root).mpr sc.scale
  have ef := (energy _ _ (one_le_mul_of_one_le_of_one_le ao lo) sc.short).reweight ao lo
  have slope := low.trans (ef.diss _ _ rx.le window top len.ge)
  rw [len,mul_assoc (B*A),div_mul_cancel₀ _ root.ne'] at slope
  have pick : ∃ b ∈ Icc x y, κ/2*Q ≤ score u t b := by
    have cost := score_le_from_earlier run (hr.1.trans rt) tx xy yt
    by_cases yes : κ/2*Q ≤ score u t x
    · exact ⟨x,left_mem_Icc.mpr xy.le,yes⟩
    exact ⟨y,right_mem_Icc.mpr xy.le,by linarith only [cost,paid,yes]⟩
  obtain ⟨b,hb,score⟩ := pick
  refine ⟨h,P,Q,U,V,D,t,b,rp,sc.mono (le_mul_of_one_le_left (zero_le_one.trans ao) bo),
    wx.trans_le ht.1,rt,tx.trans_le hb.1,hb.2.trans_lt yt,?_,?_,?_,score⟩
  · linarith only [hb.1,ht.2]
  · linarith only [hb.2,ht.1,span,hp]
  rw [← mul_div_assoc]
  exact (le_div_iff₀' hp).mpr slope

end
end APulso.CutFlow
