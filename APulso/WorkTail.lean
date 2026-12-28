import APulso.LastLevel
import APulso.WorkIntervals

/-! Locate a supply of work on a final interval where the row stays large. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.Lifetime Set
noncomputable section

variable {a : State} {b s : ℝ}

/-- Integrating the row equation with the full decay rate measures the
part of the final squared amplitude supplied during the interval. -/
theorem work_integral (hb : 0 ≤ b) (bs : b ≤ s) (live : s ∈ (flowPrefix a).attained)
    (k : Lattice) :
    let u := PeriodicIVP.flow.value a
    let l := length k ^ 2
    2 * (∫ t in b..s, Real.exp (2*l*(t-s)) * rowWork (u t) k) =
      ‖(u s).val k‖ ^ 2 - Real.exp (2*l*(b-s)) * ‖(u b).val k‖ ^ 2 := by
  intro u l
  let W (t : ℝ) := Real.exp (2*l*(t-s))
  have cw : Continuous W := by unfold W; fun_prop
  have e := ((coefficient_cont live k).norm.pow 2).mono (Icc_subset_Icc_left hb)
  have c : IntervalIntegrable (fun t => W t * rowWork (u t) k) MeasureTheory.volume b s :=
    (cw.continuousOn.mul ((work_continuousOn live k).mono
      (Icc_subset_Icc_left hb))).intervalIntegrable_of_Icc bs
  rw [← intervalIntegral.integral_const_mul]
  have law (t : ℝ) (ht : t ∈ Ioo b s) :
      HasDerivWithinAt (fun z => W z * ‖(u z).val k‖ ^ 2)
        (2 * (W t * rowWork (u t) k)) (Ioi t) t := by
    have dw : HasDerivAt W (W t * (2*l)) t := by
      simpa [W] using (((hasDerivAt_id' t).sub_const s).const_mul (2*l)).exp
    have de := gain_rate a k (hb.trans ht.1.le) (fun n hn => ht.2.trans (live.2 n hn))
    apply (dw.hasDerivWithinAt.mul (de.mono Ioi_subset_Ici_self)).congr_deriv
    unfold gain l
    ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le bs
    (cw.continuousOn.mul e) law (c.const_mul 2)
  simpa only [Pi.mul_apply,Pi.pow_apply,show W s = 1 by simp [W],one_mul] using eq

private theorem rise_on_positive_tail {f d : ℝ → ℝ} (bs : b ≤ s)
    (c : ContinuousOn f (Icc b s))
    (der : ∀ t ∈ Ico b s, HasDerivWithinAt f (d t) (Ici t) t)
    (rise : f b < f s) (top : 0 < f s) :
    ∃ t ∈ Ico b s, 0 < d t ∧ ∀ z ∈ Icc t s, 0 < f z := by
  obtain ⟨l,lo,hi⟩ := exists_between (max_lt rise top)
  obtain ⟨r,hr,hit,tail⟩ := last_level bs c (le_max_left _ _ |>.trans lo.le) hi.le
  by_contra! no
  have fall := SlowMode.decrease (d := d) hr.2 (c.mono (Icc_subset_Icc_left hr.1))
    (fun t ht => der t ⟨hr.1.trans ht.1,ht.2⟩) (by
      intro t ht
      by_contra! pos
      obtain ⟨z,hz,bad⟩ := no t ⟨hr.1.trans ht.1,ht.2⟩ pos
      exact ((max_lt_iff.mp lo).2.trans_le (tail z ⟨ht.1.trans hz.1,hz.2⟩)).not_ge bad)
  exact hi.not_ge (fall.trans hit.le)

/-- From the witness through the visit the squared amplitude stays above
half its final value. -/
theorem work_on_tail (hb : 0 ≤ b) (bs : b ≤ s) (live : s ∈ (flowPrefix a).attained)
    (k : Lattice)
    (gap : let u := PeriodicIVP.flow.value a
           Real.exp (-(length k ^ 2 * (s-b))) * ‖(u b).val k‖ ^ 2 < ‖(u s).val k‖ ^ 2 / 2) :
    let u := PeriodicIVP.flow.value a
    ∃ t ∈ Ico b s,
      (∀ z ∈ Icc t s, ‖(u s).val k‖ ^ 2 / 2 < ‖(u z).val k‖ ^ 2) ∧
      length k ^ 2 * (‖(u t).val k‖ ^ 2 / 2 + ‖(u s).val k‖ ^ 2 / 4) < rowWork (u t) k := by
  intro u
  let E (t : ℝ) := ‖(u t).val k‖ ^ 2
  let l := length k ^ 2
  let W (t : ℝ) := Real.exp ((t-s)*l)
  let f (t : ℝ) := W t * (E t - E s / 2)
  let d (t : ℝ) := W t * (l * (E t - E s / 2) + 2 * gain (u t) k)
  have cw : Continuous W := by unfold W; fun_prop
  have ce : ContinuousOn E (Icc b s) :=
    ((coefficient_cont live k).norm.pow 2).mono (Icc_subset_Icc_left hb)
  have df (t : ℝ) (ht : t ∈ Ico b s) : HasDerivWithinAt f (d t) (Ici t) t := by
    have dw : HasDerivAt W (W t * l) t := by
      simpa [W] using (((hasDerivAt_id' t).sub_const s).mul_const l).exp
    have de := gain_rate a k (hb.trans ht.1) (fun n hn => ht.2.trans (live.2 n hn))
    apply (dw.hasDerivWithinAt.mul (de.sub_const (E s / 2))).congr_deriv
    unfold d
    ring
  have earlier : W b * E b < E s / 2 := by
    unfold W l
    rw [show (b-s) * length k ^ 2 = -(length k ^ 2 * (s-b)) by ring]
    exact gap
  have positive (t : ℝ) : 0 < W t := Real.exp_pos _
  have high : 0 < E s / 2 := lt_of_le_of_lt
    (mul_nonneg (positive b).le (sq_nonneg _)) earlier
  have endValue : f s = E s / 2 := by simp [f,W]; ring
  have increase : f b < f s := by
    rw [endValue]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (sub_le_self _ high.le) (positive b).le) earlier
  obtain ⟨t,ht,up,tail⟩ := rise_on_positive_tail (f := f) bs
    (cw.continuousOn.mul (ce.sub continuousOn_const)) df increase (endValue.symm ▸ high)
  refine ⟨t,ht,fun z hz => sub_pos.mp (pos_of_mul_pos_right (tail z hz) (positive z).le),?_⟩
  have work := pos_of_mul_pos_right up (positive t).le
  unfold E l gain at work
  linarith only [work]

end
end APulso.Brocot
