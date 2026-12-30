import APulso.CutOverlap
import APulso.CutSplit
import APulso.CutJoin

/-! A split at a common date controls the sum of the absolute net row
works on the remaining interval. The comparison loses a linear term
whose constant depends on the earlier start. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T r t a b : ℝ}

/-- An upper bound at a rate smaller than the square root of time remaining. -/
def Small (T : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, f t ≤ ε * Real.sqrt (T-t)

/-- Integrate each signed outward work before taking its absolute value. -/
def totalAbs (u : ℝ → State) (T t : ℝ) : ℝ :=
  ∑' p, |∫ q in t..T, out (u q) {p}|

theorem totalAbs_eq (h : Run u g s T) (ht : t ∈ Ico s T) :
    totalAbs u T t = TerminalMass.gap u g s T + 2 * score u t T := by
  have sum := (losses_unweighted h ht).hasSum.add (gains h ht).hasSum
  rw [total_loss h ht, ← score, add_assoc, ← two_mul] at sum
  refine HasSum.tsum_eq (sum.congr_fun ?_)
  intro p
  unfold loss gain
  cases le_total (∫ q in t..T, out (u q) {p}) 0 with
  | inl e => rw [abs_of_nonpos e, max_eq_left (neg_nonneg.mpr e), max_eq_right e, zero_add]
  | inr e => rw [abs_of_nonneg e, max_eq_right (neg_nonpos.mpr e), max_eq_left e, add_zero]

private theorem extra_sum (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T) :
    HasSum (fun p => receivedThenSent u r t T p + sentThenReceived u r t T p)
      (extra u r t T) := by
  rw [extra_eq h hr ht]
  exact (received_sum h hr ht).add (reverse_summable h hr ht).hasSum

theorem extra_nonneg (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T) :
    0 ≤ extra u r t T := by
  rw [← (extra_sum h hr ht).tsum_eq]
  exact tsum_nonneg fun _ => add_nonneg (le_min (gain_nn ..) (loss_nn ..))
    (le_min (loss_nn ..) (gain_nn ..))

theorem extra_le_totalAbs (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T) :
    extra u r t T ≤ totalAbs u T t := by
  have st : t ∈ Ico s T := ⟨hr.1.trans ht.1,ht.2⟩
  rw [extra_eq h hr ht, totalAbs_eq h st]
  have nonneg : 0 ≤ ∑' p, min (loss u r T p) (loss u t T p) :=
    tsum_nonneg fun _ => le_min (loss_nn ..) (loss_nn ..)
  have upper : (∑' p, sentThenReceived u r t T p) ≤ score u t T :=
    (reverse_summable h hr ht).tsum_le_tsum (fun _ => min_le_right ..) (gains h st)
  linarith only [nonneg,upper]

/-- One fixed earlier start suffices. Only its loss overlap costs a
term proportional to the remaining duration. -/
theorem totalAbs_le_extra (h : Run u g s T) (hr : r ∈ Ico s T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico r T,
      totalAbs u T t ≤ 2 * (extra u r t T + C * (T-t)) := by
  obtain ⟨C,nn,bound⟩ := overlap_bound h hr
  refine ⟨C,nn,fun t ht => ?_⟩
  rw [extra_eq h hr ht, totalAbs_eq h ⟨hr.1.trans ht.1, ht.2⟩]
  have rev : 0 ≤ ∑' p, sentThenReceived u r t T p :=
    tsum_nonneg fun _ => le_min (loss_nn ..) (gain_nn ..)
  linarith only [rev,h.gap_nonneg,bound t (Ico_subset_Icc_self ht)]

theorem small_linear (T C : ℝ) : Small T (fun t => C * (T-t)) := by
  intro ε pos
  have cont : Continuous (fun t => C * Real.sqrt (T-t)) := by fun_prop
  have lim : Tendsto (fun t => C * Real.sqrt (T-t)) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self, Real.sqrt_zero, mul_zero] using
      (cont.continuousWithinAt (x := T) (s := Iio T)).tendsto
  filter_upwards [lim.eventually (gt_mem_nhds pos), self_mem_nhdsWithin] with t ht lt
  have nn := sub_nonneg.mpr (le_of_lt (show t < T from lt))
  have step := mul_le_mul_of_nonneg_right (le_of_lt ht) (Real.sqrt_nonneg (T-t))
  rwa [mul_assoc, Real.mul_self_sqrt nn] at step

theorem small_totalAbs (h : Run u g s T) (hr : r ∈ Ico s T)
    (small : Small T (fun t => extra u r t T)) : Small T (totalAbs u T) := by
  obtain ⟨C,_,bound⟩ := totalAbs_le_extra h hr
  intro ε pos
  filter_upwards [Ico_mem_nhdsLT hr.2, small (ε/4) (by positivity),
    small_linear T C (ε/4) (by positivity)] with t ht low lin
  linarith only [bound t ht,low,lin]

theorem small_iff_totalAbs (h : Run u g s T) (hr : r ∈ Ico s T) :
    Small T (fun t => extra u r t T) ↔ Small T (totalAbs u T) := by
  refine ⟨small_totalAbs h hr,fun sm ε pos => ?_⟩
  filter_upwards [Ico_mem_nhdsLT hr.2,sm ε pos] with t ht low
  exact (extra_le_totalAbs h hr ht).trans low

/-- The absolute work at one state can be bounded with just one
frequency on the output. -/
private theorem absolute_work_le (x : State) (F : Finset Lattice) :
    (∑ p ∈ F, ‖out x {p}‖) ≤ 2 * energy x * plusOne x.val := by
  have w := (summable_masses x.property.1.1
    (lower_order x.property.1.1 (by decide : 3 ≤ 5) x.property.2)).2.2
  have part : (∑ p ∈ F, profile 1 x.val p) ≤ plusOne x.val :=
    w.sum_le_tsum F (fun _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left part (mul_nonneg zero_le_two (energy_nn _)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [out, Finset.sum_singleton, norm_neg, LineWork.work, norm_mul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), profile, pow_one]
  apply (mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (Trip.nonlinear x p) (norm_nonneg _))) zero_le_two).trans_eq
  ring

private theorem absolute_summable (h : Run u g s T) (join : Joins u g s T)
    (ha : a ∈ Ico s T) (hb : b ∈ Icc a T) :
    Summable (fun p => ∫ q in a..b, ‖out (u q) {p}‖) := by
  refine Summable.of_nonneg_of_le (fun p =>
    intervalIntegral.integral_nonneg hb.1 fun _ _ => norm_nonneg _)
    (fun p => ?_) (absolute_of_joins h ha join)
  by_cases hp : p = 0
  · simp [hp,out,LineWork.work,(u _).property.1.1]
  apply le_trans (intervalIntegral.integral_mono_interval le_rfl hb.1 hb.2
    (Eventually.of_forall fun _ => norm_nonneg _) (integrable h ha {p}).norm)
  exact le_mul_of_one_le_left (intervalIntegral.integral_nonneg ha.2.le
    (fun _ _ => norm_nonneg _)) (one_le_pow₀ (frequency_gap hp))

/-- On a joined arc one linear bound works on all subintervals,
including intervals ending at T. Take the absolute value inside
the integral, as in (139). -/
theorem absolute_linear_of_joins (h : Run u g s T) (join : Joins u g s T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Ico s T, ∀ b ∈ Icc a T,
      (∑' p, ∫ q in a..b, ‖out (u q) {p}‖) ≤ C * (b-a) := by
  obtain ⟨v,agree,arc⟩ := join
  have c := (path_masses arc.regular (fun q _ => (v q).property.1.1)
    (fun _ _ _ => rfl)).2.2
  have price := ((RelayLate.energy_cont arc).const_mul 2).mul c
  obtain ⟨C,upper⟩ := isCompact_Icc.bddAbove_image price
  refine ⟨max C 0,le_max_right _ _,fun a ha b hb => ?_⟩
  refine Real.tsum_le_of_sum_le (fun p =>
    intervalIntegral.integral_nonneg hb.1 fun _ _ => norm_nonneg _) (fun F => ?_)
  let f (p : Lattice) (q : ℝ) := ‖out (u q) {p}‖
  have each (p) (_ : p ∈ F) : IntervalIntegrable (f p) volume a b :=
    (integrable h ha {p}).norm.mono_set (by
      rw [uIcc_of_le hb.1, uIcc_of_le ha.2.le]
      exact Icc_subset_Icc_right hb.2)
  have all : IntervalIntegrable (fun q => ∑ p ∈ F, f p q) volume a b := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each
  have bound := intervalIntegral.integral_mono_on_of_le_Ioo hb.1 all
    (intervalIntegrable_const (c := max C 0)) (fun q hq => by
      have sq : q ∈ Ico s T := ⟨ha.1.trans hq.1.le,hq.2.trans_le hb.2⟩
      refine (absolute_work_le (u q) F).trans ?_
      rw [← agree sq]
      exact (upper (mem_image_of_mem _ (Ico_subset_Icc_self sq))).trans (le_max_left _ _))
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at bound
  exact (intervalIntegral.integral_finsetSum each).symm.le.trans bound

theorem totalAbs_linear_of_joins (h : Run u g s T) (join : Joins u g s T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Ico s T, ∀ b ∈ Icc a T, totalAbs u b a ≤ C * (b-a) := by
  obtain ⟨C,nn,cap⟩ := absolute_linear_of_joins h join
  refine ⟨C,nn,fun a ha b hb => ?_⟩
  have each (p : Lattice) : |∫ q in a..b, out (u q) {p}| ≤ ∫ q in a..b, ‖out (u q) {p}‖ := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_integral_norm hb.1
  have major := absolute_summable h join ha hb
  have sm := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) each major
  exact (sm.tsum_le_tsum each major).trans (cap a ha b hb)

theorem small_totalAbs_of_joins (h : Run u g s T) (join : Joins u g s T) :
    Small T (totalAbs u T) := by
  obtain ⟨C,_,bound⟩ := totalAbs_linear_of_joins h join
  intro ε pos
  filter_upwards [Ico_mem_nhdsLT h.lt, small_linear T C ε pos] with t ht lin
  exact (bound t ht T (right_mem_Icc.mpr ht.2.le)).trans lin

theorem small_of_joins (h : Run u g s T) (hr : r ∈ Ico s T) (join : Joins u g s T) :
    Small T (fun t => extra u r t T) :=
  (small_iff_totalAbs h hr).mpr (small_totalAbs_of_joins h join)

/-- The same two opposite-sign contributions are each bounded by
the corresponding reading on the earlier side of the split. -/
theorem extra_le_first (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ioo r T) :
    extra u r t T ≤ totalAbs u t r := by
  have short : Run u g s t :=
    ⟨hr.1.trans_lt ht.1, h.force.mono (Icc_subset_Icc_right ht.2.le),
      fun a ha => h.arc a ⟨ha.1,ha.2.trans ht.2⟩⟩
  refine hasSum_le (fun p => ?_) (extra_sum h hr ⟨ht.1.le,ht.2⟩)
    (rows short ⟨hr.1,ht.1⟩).summable.abs.hasSum
  refine (add_le_add (min_le_left ..) (min_le_left ..)).trans_eq ?_
  unfold gain loss
  cases le_total (∫ q in r..t, out (u q) {p}) 0 with
  | inl e => rw [abs_of_nonpos e, max_eq_left (neg_nonneg.mpr e), max_eq_right e, add_zero]
  | inr e => rw [abs_of_nonneg e, max_eq_right (neg_nonpos.mpr e), max_eq_left e, zero_add]

/-- If the start can be chosen afresh at each split, even a strict
earlier interval can make the extra score smaller than any tolerance. -/
theorem extra_moving_start (h : Run u g s T) (ht : t ∈ Ioo s T) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ r in 𝓝[<] t, r ∈ Ioo s t ∧ extra u r t T < δ := by
  have short : Run u g s t :=
    ⟨ht.1,h.force.mono (Icc_subset_Icc_right ht.2.le),
      fun a ha => h.arc a ⟨ha.1,ha.2.trans ht.2⟩⟩
  have join : Joins u g s t := ⟨u,fun _ _ => rfl,h.arc t ⟨ht.1.le,ht.2⟩⟩
  obtain ⟨C,_,bound⟩ := totalAbs_linear_of_joins short join
  have cont : Continuous (fun r => C * (t-r)) := by fun_prop
  have lim : Tendsto (fun r => C * (t-r)) (𝓝[<] t) (𝓝 0) := by
    simpa only [sub_self,mul_zero] using
      (cont.continuousWithinAt (x := t) (s := Iio t)).tendsto
  filter_upwards [Ioo_mem_nhdsLT ht.1,lim.eventually (gt_mem_nhds pos)] with r hr small
  refine ⟨hr,?_⟩
  exact lt_of_le_of_lt (extra_le_first h ⟨hr.1.le,hr.2.trans ht.2⟩ ⟨hr.2,ht.2⟩)
    (lt_of_le_of_lt (bound r ⟨hr.1.le,hr.2⟩ t (right_mem_Icc.mpr hr.2.le)) small)

end
end APulso.CutFlow
