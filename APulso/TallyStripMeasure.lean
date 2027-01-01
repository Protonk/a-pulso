import APulso.TallyStrip

/-! The two signs use the same earlier tests. Restrict to an open
energy strip only on the attained interior of the interval. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

variable {u g : ℝ → State} {s T r : ℝ}

theorem receiving_nn (u g : ℝ → State) (r t : ℝ) (p : Lattice) :
    0 ≤ receiving u g r t p := by
  unfold receiving
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem receiving_le (u g : ℝ → State) (r t : ℝ) (p : Lattice) :
    receiving u g r t p ≤ ‖out (u t) {p}‖ := by
  unfold receiving
  split
  · rw [out, Finset.sum_singleton, norm_neg, Real.norm_eq_abs]
    exact max_le ((min_le_left ..).trans (le_abs_self _)) (abs_nonneg _)
  · exact norm_nonneg _

theorem receiving_measurable (run : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice) :
    AEStronglyMeasurable (fun q => receiving u g r q p) (volume.restrict (Ioc r T)) :=
  tested_rate_measurable run hr p (fun z => max (min z.1 z.2) 0) (by fun_prop)

theorem receiving_sq_integrable (run : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice) :
    IntervalIntegrable (fun q => (receiving u g r q p)^2) volume r T := by
  let M := RelayLate.reserve (u s) g s T
  refine sq_integrable_of_bound hr.2.le (receiving_measurable run hr p) (fun _ => receiving_nn ..)
    (continuousOn_const (c := 2 * (Real.sqrt M * (length p * M)))) ?_
  intro q hq
  have sq : q ∈ Ico s T := ⟨hr.1.trans hq.1.le,hq.2⟩
  refine (receiving_le ..).trans ?_
  rw [out,Finset.sum_singleton,norm_neg,LineWork.work,norm_mul,Real.norm_of_nonneg zero_le_two]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans
    (mul_le_mul (run.row sq p) ((Trip.nonlinear _ _).trans
      (mul_le_mul_of_nonneg_left (run.energy_le sq) (norm_nonneg _)))
      (norm_nonneg _) (Real.sqrt_nonneg _))) zero_le_two

private theorem work_integrable (run : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice)
    {f : ℝ → ℝ} (meas : AEStronglyMeasurable f (volume.restrict (Ioc r T)))
    (nn : ∀ q, 0 ≤ f q) (le : ∀ q, f q ≤ ‖out (u q) {p}‖) :
    IntervalIntegrable f volume r T := by
  apply (integrable run hr {p}).mono_fun
  · rwa [uIoc_of_le hr.2.le]
  exact Eventually.of_forall fun q => (Real.norm_of_nonneg (nn q)).le.trans (le q)

theorem receiving_integrable (run : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice) :
    IntervalIntegrable (fun q => receiving u g r q p) volume r T :=
  work_integrable run hr p (receiving_measurable run hr p)
    (fun _ => receiving_nn ..) (fun _ => receiving_le ..)

private theorem in_strip (run : Run u g s T) (hr : r ∈ Ico s T) (p : Lattice)
    (x y : ℝ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume r T) :
    IntervalIntegrable (fun q =>
      if x < ‖(u q).val p‖^2 ∧ ‖(u q).val p‖^2 < y then f q else 0) volume r T := by
  have c : ContinuousOn (fun q => ‖(u q).val p‖^2) (Ioo r T) :=
    (((run.lipschitz p).continuousOn.mono
      (show Ioo r T ⊆ Ico s T from fun _ h => ⟨hr.1.trans h.1.le,h.2⟩)).norm.pow 2)
  have op := c.isOpen_inter_preimage isOpen_Ioo (isOpen_Ioo (a := x) (b := y))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.2.le] at hf ⊢
  refine (hf.indicator op.measurableSet).congr_fun ?_ measurableSet_Ioo
  intro q hq
  simp only [Set.indicator,Set.mem_inter_iff,hq,true_and,Set.mem_preimage,Set.mem_Ioo]

theorem lowerStrip_nn (u g : ℝ → State) (r t σ : ℝ) (p : Lattice) (q : ℝ) :
    0 ≤ lowerStrip u g r t σ p q := by
  unfold lowerStrip
  exact ite_nonneg (receiving_nn ..) le_rfl

theorem lowerStrip_le (u g : ℝ → State) (r t σ : ℝ) (p : Lattice) (q : ℝ) :
    lowerStrip u g r t σ p q ≤ receiving u g r q p := by
  unfold lowerStrip
  split
  · exact le_rfl
  · exact receiving_nn ..

theorem lowerStrip_integrable (run : Run u g s T) (hr : r ∈ Ico s T) (t σ : ℝ) (p : Lattice) :
    IntervalIntegrable (lowerStrip u g r t σ p) volume r T :=
  in_strip run hr p (σ*‖(u t).val p‖^2/4) (σ*‖(u t).val p‖^2/2)
    (receiving_integrable run hr p)

theorem lowerStrip_sq_integrable (run : Run u g s T) (hr : r ∈ Ico s T) (t σ : ℝ) (p : Lattice) :
    IntervalIntegrable (fun q => (lowerStrip u g r t σ p q)^2) volume r T := by
  simpa only [lowerStrip,ite_pow,zero_pow,ne_eq,OfNat.ofNat_ne_zero, not_false_eq_true] using
    in_strip run hr p (σ*‖(u t).val p‖^2/4) (σ*‖(u t).val p‖^2/2)
      (receiving_sq_integrable run hr p)

theorem upperStrip_nn (u g : ℝ → State) (r t σ : ℝ) (p : Lattice) (q : ℝ) :
    0 ≤ upperStrip u g r t σ p q := by
  unfold upperStrip
  exact ite_nonneg (matched_nn ..) le_rfl

theorem upperStrip_le (u g : ℝ → State) (r t σ : ℝ) (p : Lattice) (q : ℝ) :
    upperStrip u g r t σ p q ≤ matched u g r q p := by
  unfold upperStrip
  split
  · exact le_rfl
  · exact matched_nn ..

theorem upperStrip_integrable (run : Run u g s T) (hr : r ∈ Ico s T) (t σ : ℝ) (p : Lattice) :
    IntervalIntegrable (upperStrip u g r t σ p) volume r T :=
  in_strip run hr p (σ*‖(u t).val p‖^2) (‖(u t).val p‖^2)
    (work_integrable run hr p (matched_measurable run hr p)
      (fun _ => matched_nn ..) (fun _ => matched_le ..))

theorem upperStrip_sq_integrable (run : Run u g s T) (hr : r ∈ Ico s T) (t σ : ℝ) (p : Lattice) :
    IntervalIntegrable (fun q => (upperStrip u g r t σ p q)^2) volume r T := by
  simpa only [upperStrip,ite_pow,zero_pow,ne_eq,OfNat.ofNat_ne_zero, not_false_eq_true,Finset.sum_singleton] using
    in_strip run hr p (σ*‖(u t).val p‖^2) (‖(u t).val p‖^2)
      (matched_sum_sq_integrable_end run hr {p})

end
end APulso.CutFlow
