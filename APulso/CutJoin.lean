import APulso.CutGain
import APulso.TerminalJoin
import APulso.RelayArrival

/-! A test for joining an attained motion. Each row is integrated
over a single fixed interval up to T. Take the incoming part after
that time integration, then charge one frequency weight. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime TerminalRows TerminalJoin RelayRoots
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s r t T : ℝ}

/-- The logarithmic estimate on each attained prefix gives one
bound on the third-order norm, even with an arbitrary time origin. -/
theorem joins_of_Z (h : Run u g s T) (hr : r ∈ Ico s T) {B : ℝ}
    (cap : ∀ t ∈ Ico r T, (∫ q in r..t, Z (u q)) ≤ B) : Joins u g s T := by
  obtain ⟨K,upper⟩ := isCompact_Icc.bddAbove_image h.force3.norm
  have bound (q) (hq : q ∈ Icc s T) : ‖hilbert3 (g q)‖ ≤ K :=
    upper (mem_image_of_mem _ hq)
  have nn := (norm_nonneg _).trans (bound s (left_mem_Icc.mpr h.lt.le))
  let A := ‖hilbert3 (u r)‖ + K * (T-r)
  have arc (t) (ht : t ∈ Ico r T) : Arc u (fun q => (g q).val) r t :=
    (h.arc t ⟨hr.1.trans ht.1,ht.2⟩).restrict hr.1 le_rfl
  have paid (t) (ht : t ∈ Ico r T) : arcWeight u r t ^ 32 * ‖hilbert3 (u t)‖ ≤ A := by
    have sub := Icc_subset_Icc hr.1 ht.2.le
    exact ((arc _ ht).h3_paid ht.1 (h.force.mono sub) (fun q hq => bound q (sub hq))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le _) nn))
  let C := 1 + Real.log (2 + A ^ 2) + 3328 * (T-r)
  have cn : 0 ≤ C := by
    have l := Real.log_nonneg (show 1 ≤ 2 + A ^ 2 by linarith only [sq_nonneg A])
    exact add_nonneg (add_nonneg zero_le_one l)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hr.2.le))
  let m := Real.exp (-(C * Real.exp (3328 * B)))
  have pos : 0 < m := Real.exp_pos _
  have disc (t) (ht : t ∈ Ico r T) : m ≤ arcWeight u r t := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    refine (RelayArrival.action_bound (arc t ht) ht.1 (fun q hq =>
      paid q ⟨hq.1,hq.2.trans_lt ht.2⟩)).trans ?_
    exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_right ht.2.le r) (by norm_num)))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (cap t ht) (by norm_num)))
      (Real.exp_pos _).le cn
  apply (TerminalJoin.criterion h.lt h.force h.arc).mpr
  refine ⟨A / m^32, fun b hb => ?_⟩
  obtain ⟨t,lt,hi⟩ := exists_between (max_lt hr.2 hb)
  obtain ⟨rt,bt⟩ := max_lt_iff.mp lt
  refine ⟨t,⟨hr.1.trans rt.le,hi⟩,bt,?_⟩
  rw [le_div_iff₀ (pow_pos pos _), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le (disc t ⟨rt.le,hi⟩) 32)
    (norm_nonneg _)).trans (paid t ⟨rt.le,hi⟩)

private theorem limit_Z (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T) :
    Tendsto (fun F : Finset Lattice => ∫ q in r..t,
      ∑ p ∈ F, length p ^ 3 * ‖(u q).val p‖ ^ 2) atTop (𝓝 (∫ q in r..t, Z (u q))) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun q => Z (u q))
  · have sub : uIcc r t ⊆ uIcc r T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hr.2.le]
      exact Icc_subset_Icc_right ht.2.le
    exact Eventually.of_forall fun F =>
      ((linear_integrable h hr F).mono_set sub).aestronglyMeasurable_restrict_uIoc
  · refine Eventually.of_forall fun F => ae_of_all _ fun q _ => ?_
    have nn (p : Lattice) : 0 ≤ length p ^ 3 * ‖(u q).val p‖ ^ 2 :=
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun p _ => nn p)]
    exact ((Z_sum (u q)).summable.sum_le_tsum F (fun p _ => nn p)).trans_eq (Z_sum (u q)).tsum_eq
  · have arc := (h.arc t ⟨hr.1.trans ht.1,ht.2⟩).restrict hr.1 le_rfl
    exact (RelayOpen.Z_cont arc).intervalIntegrable_of_Icc ht.1
  · exact ae_of_all _ fun q _ => Z_sum (u q)

/-- The gain at the fixed terminal date bounds every shorter prefix,
even if the net gain of an individual row changes sign in time. -/
theorem prefix_Z (h : Run u g s T) (hr : r ∈ Ico s T)
    (sm : Summable (fun p => length p * gain u r T p)) (ht : t ∈ Ico r T) :
    (∫ q in r..t, Z (u q)) ≤ Brocot.slopeSize (u r) + (∫ q in r..T, energy (g q)) +
      ∑' p, length p * gain u r T p := by
  refine le_of_tendsto (limit_Z h hr ht) (Eventually.of_forall fun F => ?_)
  have mono := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2.le
    (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)) (linear_integrable h hr F)
  have nn : 0 ≤ ∑ p ∈ F, length p * ‖trace u T p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
  exact mono.trans ((le_add_of_nonneg_left nn).trans ((linear h hr F).trans
    (add_le_add le_rfl (sm.sum_le_tsum F (fun _ _ => mul_nonneg (norm_nonneg _) (gain_nn ..))))))

/-- A finite first moment of the net incoming work on any one
remaining interval suffices to join at T. -/
theorem joins_of_gain (h : Run u g s T) (hr : r ∈ Ico s T)
    (sm : Summable (fun p => length p * gain u r T p)) : Joins u g s T :=
  joins_of_Z h hr (fun _ ht => prefix_Z h hr sm ht)

private def product (x : State) : Hilbert :=
  MildState.product (Brocot.mild x) (Brocot.mild x)

private theorem fifth (x : State) (F : Finset Lattice) :
    (∑ p ∈ F, length p ^ 5 * ‖out x {p}‖) ≤ ‖hilbert3 x‖^2 + ‖product x‖^2 := by
  have bound (a : Hilbert) : (∑ p ∈ F, ‖a p‖^2) ≤ ‖a‖^2 :=
    ((TerminalMass.squares a).summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq
      (TerminalMass.squares a).tsum_eq
  refine le_trans ?_ (add_le_add (bound _) (bound _))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have eq := MildState.product_modes (Brocot.mild x) (Brocot.mild x) p
  rw [Brocot.raw_mild] at eq
  have nn : 0 ≤ length p := norm_nonneg _
  have a := norm_inner_le_norm (𝕜 := ℝ) (x.val p) (bilinear x.val x.val p)
  rw [out, Finset.sum_singleton, norm_neg, LineWork.work, norm_mul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a zero_le_two)
    (pow_nonneg nn 5)).trans ?_
  change _ ≤ ‖length p ^ 3 • x.val p‖^2 + ‖product x p‖^2
  rw [product, eq, PeriodicStability.weighted, norm_smul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg nn 3), Real.norm_of_nonneg (pow_nonneg nn 2)]
  linarith only [sq_nonneg (length p^3 * ‖x.val p‖ - length p^2 * ‖bilinear x.val x.val p‖)]

/-- A joined motion even pays for the absolute work before time
integration, with three weights on the row and two on its drive. -/
theorem absolute_of_joins (h : Run u g s T) (hr : r ∈ Ico s T) (join : Joins u g s T) :
    Summable (fun p => length p ^ 5 * ∫ q in r..T, ‖out (u q) {p}‖) := by
  obtain ⟨v,agree,arc⟩ := join
  have cm : ContinuousOn (fun q => Brocot.mild (v q)) (Icc s T) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr arc.regular
  have cp : ContinuousOn (fun q => product (v q)) (Icc s T) :=
    MildState.space.subtypeL.continuous.comp_continuousOn
      (MildState.bounded_product.continuous.comp_continuousOn (cm.prodMk cm))
  have cap : IntervalIntegrable
      (fun q => ‖hilbert3 (v q)‖^2 + ‖product (v q)‖^2) volume r T :=
    (((arc.regular.norm.pow 2).add (cp.norm.pow 2)).mono
      (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2.le
  refine summable_of_sum_le (fun p => mul_nonneg (pow_nonneg (norm_nonneg _) _)
    (intervalIntegral.integral_nonneg hr.2.le (fun _ _ => norm_nonneg _)))
    (c := ∫ q in r..T, ‖hilbert3 (v q)‖^2 + ‖product (v q)‖^2) (fun F => ?_)
  let f (p : Lattice) (q : ℝ) := length p ^ 5 * ‖out (u q) {p}‖
  have each (p) (_ : p ∈ F) : IntervalIntegrable (f p) volume r T :=
    (integrable h hr {p}).norm.const_mul _
  have all : IntervalIntegrable (fun q => ∑ p ∈ F, f p q) volume r T := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each
  have le := intervalIntegral.integral_mono_on_of_le_Ioo hr.2.le all cap (fun q hq => by
    rw [agree (show q ∈ Ico s T from ⟨hr.1.trans hq.1.le,hq.2⟩)]
    exact fifth (u q) F)
  rw [intervalIntegral.integral_finsetSum each] at le
  simpa only [f, intervalIntegral.integral_const_mul] using le

/-- All weights between the first and fifth powers give the same test. -/
theorem criterion_weight (h : Run u g s T) (hr : r ∈ Ico s T) {w : Lattice → ℝ}
    (lo : ∀ p, length p ≤ w p) (hi : ∀ p, w p ≤ length p^5) :
    Joins u g s T ↔ Summable (fun p => w p * gain u r T p) := by
  constructor
  · intro join
    refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg ((norm_nonneg _).trans (lo p)) (gain_nn ..))
      (fun p => ?_) (absolute_of_joins h hr join)
    apply mul_le_mul (hi p) _ (gain_nn ..) (pow_nonneg (norm_nonneg _) _)
    refine le_trans ?_ (intervalIntegral.norm_integral_le_integral_norm hr.2.le)
    rw [Real.norm_eq_abs]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  intro sm
  exact joins_of_gain h hr (Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (gain_nn ..))
    (fun p => mul_le_mul_of_nonneg_right (lo p) (gain_nn ..)) sm)

/-- The positive part is taken after integrating the signed work.
The test is equivalent to joining, for each fixed attained start. -/
theorem criterion (h : Run u g s T) (hr : r ∈ Ico s T) :
    Joins u g s T ↔ Summable (fun p => length p * gain u r T p) := by
  refine criterion_weight h hr (fun _ => le_rfl) (fun p => ?_)
  by_cases hp : p = 0
  · simp [hp, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  exact le_self_pow₀ (frequency_gap hp) (by decide)

end
end APulso.CutFlow
